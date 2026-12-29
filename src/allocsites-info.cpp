#include <fstream>
#include <sstream>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <cctype>
#include <cstdlib>
#include <memory>
#include <boost/algorithm/string.hpp>
#include <boost/optional.hpp>
#include <boost/regex.hpp>
// #include <regex> // broken in GNU libstdc++!
#include <boost/filesystem.hpp>
#include <srk31/algorithm.hpp>
#include <srk31/ordinal.hpp>
#include <fileno.hpp>
#include <dwarfidl/create.hpp>

#include "subprograms-util.hpp"
#include "allocsites-info.hpp"

using std::cin;
using std::cout;
using std::cerr;
using std::map;
using std::multimap;
using std::ios;
using std::ifstream;
using std::unique_ptr;
using std::ostringstream;
using std::istringstream;

using boost::optional;

// regex usings
using boost::regex;
using boost::regex_match;
using boost::smatch;
using boost::regex_constants::egrep;
using boost::match_default;
using boost::format_all;

using namespace dwarf;
using dwarf::lib::Dwarf_Unsigned;
using dwarf::core::compile_unit_die;
using dwarf::core::iterator_df;
using dwarf::core::iterator_bf;
using dwarf::core::iterator_sibs;
using dwarf::core::type_die;
using dwarf::core::root_die;
using dwarf::core::iterator_base;

namespace allocs
{
namespace tool
{
/* FIXME: need a generic approach to adding these abstract types.
 * Probably we don't want to create them in the DWARF at all, just
 * to be able to assume that they exist. Look at what the clients
 * of these functions actually need them for.
 *
 * If we do need to create them in the DWARF, then we should generate
 * -roottypes.c directly from that DWARF, so that any summary codes
 * etc that apply to these types are actually appearing in symnames
 * that really exist. */
iterator_df<type_die>
get_or_create_uninterpreted_byte_type(root_die& r)
{
	auto cu = r.get_or_create_synthetic_cu();
	auto found = cu->named_child("__uninterpreted_byte");
	if (found) return found.as_a<type_die>();
	
	auto created = r.make_new(cu, DW_TAG_base_type);
	auto& attrs = dynamic_cast<core::in_memory_abstract_die&>(created.dereference())
		.attrs();
	encap::attribute_value v_name(string("__uninterpreted_byte")); // must have a name
	attrs.insert(make_pair(DW_AT_name, v_name));
	encap::attribute_value v_encoding((Dwarf_Unsigned)0);
	attrs.insert(make_pair(DW_AT_encoding, v_encoding));
	encap::attribute_value v_byte_size((Dwarf_Unsigned)1);
	attrs.insert(make_pair(DW_AT_byte_size, v_byte_size));
	return created;
}
iterator_df<type_die>
get_or_create_generic_pointer_type(root_die& r)
{
	auto cu = r.get_or_create_synthetic_cu();
	auto found = cu->named_child("__EXISTS1___PTR__1");
	if (found) return found.as_a<type_die>();
	
	auto created = r.make_new(cu, DW_TAG_pointer_type);
	auto& attrs = dynamic_cast<core::in_memory_abstract_die&>(created.dereference())
		.attrs();
	encap::attribute_value v_name(string("__EXISTS1___PTR__1")); // must have a name
	attrs.insert(make_pair(DW_AT_name, v_name));
	return created;
}
iterator_df<type_die>
get_or_create_array_of_uninterpreted_byte_type(root_die& r)
{
	auto cu = r.get_or_create_synthetic_cu();
	auto found = cu->named_child("__ARR___uninterpreted_byte");
	if (found) return found.as_a<type_die>();
	
	auto created = r.make_new(cu, DW_TAG_array_type);
	auto& attrs = dynamic_cast<core::in_memory_abstract_die&>(created.dereference())
		.attrs();
	encap::attribute_value v_name(string("__ARR___uninterpreted_byte")); // must have a name
	attrs.insert(make_pair(DW_AT_name, v_name));
	iterator_df<type_die> element_type = get_or_create_uninterpreted_byte_type(r);
	attrs.insert(make_pair(DW_AT_type, encap::attribute_value(
		encap::attribute_value::weak_ref(r, element_type.offset_here(), true,
					created.offset_here(), DW_AT_type))));
	// auto copy = created; // FIXME: add const& overload of print_tree()
	// r.print_tree(std::move(created), std::cerr);
	return created;
}
iterator_df<type_die>
create_arr0_type_for_element_type(root_die& r, iterator_df<type_die> element_t)
{
	auto cu = r.get_or_create_synthetic_cu();
	auto created = r.make_new(cu, DW_TAG_array_type);
	auto& attrs = dynamic_cast<core::in_memory_abstract_die&>(created.dereference())
		.attrs();
	attrs.insert(make_pair(DW_AT_type, encap::attribute_value(
		encap::attribute_value::weak_ref(r, element_t.offset_here(), true,
					created.offset_here(), DW_AT_type))));
	return created;
}
iterator_df<type_die> allocsite::find_alloc_type_in_dwarf(root_die& r,
	subprogram_vaddr_interval_map_t const& subprograms_by_vaddr)
{
	/* Search the DWARF call site information.
	 * First find the subprogram that contains the call. Its file vaddr is
	 * the return address, which may be past the end of the subprogram. */
	auto found = subprograms_by_vaddr.find(this->file_addr - 1);
	if (found != subprograms_by_vaddr.end())
	{
		auto subp_set = found->second;
		if (subp_set.size() == 0) return iterator_base::END;
		else if (subp_set.size() > 1)
		{
			std::cerr << "Strange: address " << std::hex << this->file_addr << std::dec
				<< " has multiple subprograms at it. Skipping." << std::endl;
			return iterator_base::END;
		}
		auto i_subp = subp_set.begin()->second;
		/* Iterate breadth-first looking for DIEs describing all sites
		 * (DW_TAG_call_site, DW_TAG_GNU_call_site, DW_TAG_inlined_subroutine) */
		iterator_bf_skipping_types start_bf(i_subp);
		unsigned start_depth = i_subp.depth();
		for (iterator_bf_skipping_types i_bf = start_bf;
			i_bf != core::iterator_base::END;
			/* After the first inc, we should always be at *at least* 1 + start_depth. */
			i_bf.increment(start_depth + 1))
		{
#ifndef DW_TAG_call_site
#define DW_TAG_call_site 0x48
#endif
			if (i_bf.tag_here() == DW_TAG_call_site
			    || i_bf.tag_here() == DW_TAG_GNU_call_site
			/*||  i_bf.tag_here() == DW_TAG_inlined_subroutine*/)
				// skip inlined for now, because there is no unique entry address
				// and moreover, our tools (objdumpallocs) don't find these sites
				// (inlined allocation functions are a pretty niche case anyway)
			{
#ifndef DW_AT_call_return_pc
#define DW_AT_call_return_pc 0x7d
#endif
				auto attrs = i_bf.copy_attrs();
				auto found = attrs.find(i_bf.tag_here() == DW_TAG_GNU_call_site
					? DW_AT_low_pc : DW_AT_call_return_pc);
				if (found != attrs.end())
				{
					Dwarf_Addr return_pc = found->second.get_address().addr;
					if (return_pc == this->file_addr)
					{
#ifndef DW_AT_LLVM_alloc_type
#define DW_AT_LLVM_alloc_type 0x3e0e
#endif
						found = attrs.find(DW_AT_LLVM_alloc_type);
#ifdef DW_AT_alloc_type
						if (found == attrs.end())
						{
							found = attrs.find(DW_AT_alloc_type); // second chance
						}
#endif
						if (found != attrs.end())
						{
							/* Found it! */
							return found->second.get_refiter_is_type();
						}
					}
				}
			}
		}
	}
	return iterator_base::END;
}
// with LTO, not the CU of the function that contains the call
static iterator_df<compile_unit_die>
find_cu_of_call(root_die& r, subprogram_vaddr_interval_map_t const& subprograms_by_vaddr,
	Dwarf_Addr return_addr, const string& sourcefile, unsigned line, const string& callee)
{
	auto found = subprograms_by_vaddr.find(return_addr - 1);
	if (found == subprograms_by_vaddr.end() || found->second.size() != 1) return iterator_base::END;
	iterator_base i_subp = found->second.begin()->second;
	vector<iterator_base> functions(1, i_subp);
	unsigned start_depth = i_subp.depth();
	for (iterator_bf_skipping_types i_bf = i_subp; i_bf != iterator_base::END; i_bf.increment(start_depth + 1))
	{
		if (i_bf.tag_here() != DW_TAG_inlined_subroutine) continue;
		auto intervals = i_bf.as_a<core::with_static_location_die>()->file_relative_intervals(r, nullptr, nullptr);
		if (intervals.find(return_addr - 1) != intervals.end()) functions.push_back(i_bf);
	}
	auto normal = [](const string& p) { return boost::filesystem::path(p).lexically_normal(); };
	auto file = normal(sourcefile);
	// the call is one that was inlined (see merge-allocs.sh), or in the innermost function
	set<iterator_df<compile_unit_die> > cus;
	iterator_df<compile_unit_die> cu;
	opt<string> name, caller;
	bool maybe_innermost = false;
	for (auto i_f = functions.begin(); i_f != functions.end(); ++i_f)
	{
		iterator_base f = *i_f;
		for (unsigned n = 0; f.has_attr(DW_AT_abstract_origin); ++n)
		{
			if (n == 16) return iterator_base::END; // damaged
			f = f.attr(DW_AT_abstract_origin).get_refiter();
		}
		if (cu)
		{
			auto link_cu = i_f->enclosing_cu();
			auto attrs = i_f->copy_attrs();
			auto call_file = attrs.find(DW_AT_call_file), call_line = attrs.find(DW_AT_call_line);
			Dwarf_Unsigned n = call_file != attrs.end() ? call_file->second.get_unsigned() : -1;
			unsigned count = link_cu->source_file_count();
			bool is_known = call_line != attrs.end()
				&& (link_cu->get_version_stamp() < 5 ? n > 0 && n <= count : n < count);
			string path = is_known ? link_cu->source_file_name(n) : "";
			if (path.substr(0, 1) != "/" && link_cu->get_comp_dir()) path = *link_cu->get_comp_dir() + '/' + path;
			bool is_there = is_known && call_line->second.get_unsigned() == line && normal(path) == file;
			bool is_callee = f.name_here() && *f.name_here() == callee;
			if (is_there || is_callee || !is_known) cus.insert(cu);
			if (is_there != is_callee || !is_known) maybe_innermost = true;
			if (is_there && is_callee) caller = name;
		}
		name = f.name_here();
		cu = f.enclosing_cu();
	}
	// a header's function can be both
	if (cus.empty() || maybe_innermost || (caller && caller == name)) cus.insert(cu);
	return cus.size() == 1 ? *cus.begin() : iterator_df<compile_unit_die>();
}
iterator_df<type_die> allocsite::find_named_type(root_die& r, const multimap<string, iterator_df<type_die> >& types_by_codeless_name,
	subprogram_vaddr_interval_map_t const& subprograms_by_vaddr)
{
	if (this->found_type) return this->found_type;
	/* we shouldn't be called unless we have a 'clean_typename'. */
	assert(this->clean_typename);
	iterator_df<type_die> found_type;
	// void comes out in the allocsites
	if (*this->clean_typename == "__uniqtype____uninterpreted_byte"
		|| *this->clean_typename == "__uniqtype__void")
	{
		found_type = get_or_create_uninterpreted_byte_type(r); // i.e. void
	}
	else if (*this->clean_typename == "__uniqtype____EXISTS1___PTR__1")
	{
		found_type = get_or_create_generic_pointer_type(r);
	}
	else
	{
		// other CUs may have a different type of this name
		auto cu = find_cu_of_call(r, subprograms_by_vaddr, this->file_addr, this->sourcefile,
			this->line, this->callee);
		auto found_types = types_by_codeless_name.equal_range(*this->clean_typename);
		for (auto i_found = found_types.first; cu && i_found != found_types.second; ++i_found)
		{
			auto t = i_found->second;
			if (t.enclosing_cu() != cu) continue;
			auto s = t.as_a<core::with_data_members_die>();
			if (s && s->get_declaration() && *s->get_declaration()) continue;
			if (found_type && codeful_name(t) != codeful_name(found_type))
			{
				found_type = iterator_base::END;
				break;
			}
			found_type = t;
		}
	}
	if (!found_type)
	{
		cerr << "Warning: no type, or several, named " << *clean_typename
			<< " in the CU of allocsite: " << objname
			<< " @ vaddr " << std::hex << file_addr << std::dec << endl;
		return iterator_base::END;
	}
	/* NOTE: we can still get incomplete types used as sizeof, if the
	 * user did "offsetof" on a field in them. That is how we will get
	 * them here. FIXME: if the user uses offsetof even on a *complete*
	 * type, we should skip the ARR0 here. E.g. if we have the variable-
	 * -length array be [1] not [0], we would ues offsetof to allocate
	 * space for extra training elements. We already have "might be
	 * array", output by dumpallocs.ml, which required that the type is
	 * complete. So assert that if it might be an array, it's complete. */
	bool is_incomplete = !found_type->calculate_byte_size();
	if (this->might_be_array && is_incomplete)
	{
		std::cerr << "WARNING: dumpallocs thought an allocation of " << *clean_typename
			<< " might be an array, but it's incomplete" << std::endl;
		this->might_be_array = false;
	}
	this->found_type = found_type;
	return found_type;
}

vector<iterator_df<type_die> >
ensure_needed_types_and_assign_to_allocsites(root_die& r, vector<allocsite>& as)
{
	// for fast lookup, index by codeless name
	multimap<string, iterator_df<type_die> > types_by_codeless_name;
	get_types_by_codeless_uniqtype_name(types_by_codeless_name,
		r.begin(), r.end());
	// also want a fast lookup of subprogram by vaddr
	subprogram_vaddr_interval_map_t subprograms_by_vaddr;
	map<subprogram_key, iterator_df<subprogram_die> > subprograms_by_key;
	gather_defined_subprograms(r, subprograms_by_vaddr, subprograms_by_key);

	vector<iterator_df<type_die> > types_we_created;
	for (auto i_a = as.begin(); i_a != as.end(); ++i_a)
	{
		if (i_a->is_synthetic)
		{
			cerr << "Found synthetic typename " << *i_a->clean_typename;
			/* Add under the last CU in the file, to avoid (for now) offset woes. */
			auto cus_seq = r.begin().children().subseq_of<compile_unit_die>();
			auto last_cu = cus_seq.first;
			for (auto i_cu = cus_seq.first; 
				i_cu != cus_seq.second; 
				++i_cu, (i_cu != cus_seq.second && ((last_cu = i_cu), true)));
			/* create_dies() may create multiple types, not just the one we asked for.
			 * HACK: rather than modify dwarfidl to tell us what we need, use a
			 * snapshot/difference algorithm for now. The number of synthetics is
			 * always small, so this isn't costing us a lot. */
			auto snapshot_types = [&last_cu]() {
				set<iterator_df<type_die>> types_existing;
				iterator_bf<> i = last_cu;
				iterator_bf<> i_end = last_cu; i_end.increment_skipping_subtree();
				for (; i != i_end; ++i)
				{
					if (i.is_a<type_die>()) types_existing.insert(i);
				}
				return types_existing;
			};
			auto before_snapshot = snapshot_types();
			// if we got here, "clean_typename" is actually a dwarfidl expression
			auto created = dwarfidl::create_dies(last_cu, *i_a->clean_typename);
			if (!created)
			{
				std::cerr << "No type found for allocation site at address 0x" << std::hex
					<< i_a->file_addr << std::dec << " in " << i_a->objname
					<< "(in " << i_a->sourcefile << ")" << std::endl;
				continue;
			}
			assert(created.is_a<type_die>());
			auto after_snapshot = snapshot_types();
			// difference the snapshots
			set<iterator_df<type_die> > all_created;
			std::set_difference(after_snapshot.begin(), after_snapshot.end(),
				before_snapshot.begin(), before_snapshot.end(),
				std::inserter(all_created, all_created.end()));
			assert(all_created.size() > 0);
			// update the allocsite record with the type we just created
			i_a->found_type = created.as_a<type_die>();
			// rewrite clean typename to the codeless symname, i.e. what dumpallocs would generate
			*i_a->clean_typename = mangle_typename(make_pair("", codeful_name(created).second));
			auto add_type = [&types_we_created, &types_by_codeless_name](iterator_df<type_die> t) {
				auto name_pair = codeful_name(t);
				types_we_created.push_back(t);
				auto codeless_name = mangle_typename(make_pair("", name_pair.second));
				types_by_codeless_name.insert(make_pair(
					codeless_name, t));
			};
			for (auto i_t = all_created.begin(); i_t != all_created.end(); ++i_t)
			{
				// an array's subrange isn't a type of its own; cf. make_exhaustive_master_relation
				if (!i_t->is_a<core::subrange_type_die>()) add_type(*i_t);
			}
		}
		else
		{
			iterator_df<type_die> found_type = iterator_base::END;
			if (i_a->clean_typename) found_type = i_a->find_named_type(r, types_by_codeless_name, subprograms_by_vaddr);
			if (!found_type) found_type = i_a->find_alloc_type_in_dwarf(r, subprograms_by_vaddr);
			/* We may still have no type for the allocation site.
			 * At this stage, we should skip it if so. */
			if (!found_type)
			{
				std::cerr << "No type found for allocation site at address 0x" << std::hex
					<< i_a->file_addr << std::dec << " in " << i_a->objname
					<< "(in " << i_a->sourcefile << ")" << std::endl;
				continue;
			}
			if (DECLARE_AS_ARRAY0(*i_a))
			{
				auto codeless_arr0_name = mangle_typename(make_pair("",
					string("__ARR_") + codeful_name(found_type).second));
				auto found_arr0 = types_by_codeless_name.find(codeless_arr0_name);
				if (found_arr0 != types_by_codeless_name.end())
				{
					i_a->found_type = found_arr0->second;
				}
				else // create it
				{
					auto created = create_arr0_type_for_element_type(r, found_type);
					i_a->found_type = created.as_a<type_die>();
					assert(0 == strncmp(codeful_name(i_a->found_type).second.c_str(),
						"__ARR_", 6));
					types_we_created.push_back(i_a->found_type);
				}
			}
			else i_a->found_type = found_type;
		}
	}
	return types_we_created;
}

vector<allocsite>
read_allocsites(std::istream& in)
{
	string str;
	string objname;
	string symname;
	unsigned file_addr;
	string sourcefile; 
	unsigned line;
	unsigned end_line;
	string callee;
	opt<string> alloc_typename;
	bool might_be_array = true; // default to "yes, might be"
	/*  ^^ might_be_array will not be touched by read_allocs_line unless it find a typename  */

	vector<allocsite> allocsites_to_add;
	
	opt<string> seen_objname;
	
	while (std::getline(in, str)
		&& 0 == read_allocs_line(str, objname, symname, file_addr, sourcefile, line,
			end_line, callee, alloc_typename, might_be_array))
	{
		opt<string> maybe_clean_typename;
		bool is_synthetic = false;
		if (alloc_typename)
		{
			string nonconst_typename = *alloc_typename;
			string trimmed_nonconst_typename = nonconst_typename; boost::trim(trimmed_nonconst_typename);
			maybe_clean_typename = trimmed_nonconst_typename;
			is_synthetic = (trimmed_nonconst_typename.substr(0, sizeof "__uniqtype_" - 1) != "__uniqtype_");
		}
		else
		{
			// pass the maybe as none... we can find another way to look up the type later
		}
		
		allocsites_to_add.push_back((allocsite){
			maybe_clean_typename, sourcefile, objname, file_addr,
			is_synthetic, might_be_array, line, callee
		});
	} // end while read line
	cerr << "Found " << allocsites_to_add.size() << " allocation sites" << endl;
	return allocsites_to_add;
}
optional<vector<allocsite> > read_allocsites_for_binary(const string& s)
{
	/* Is there an allocsites file for the input object? */
	char *real_path = realpath(s.c_str(), NULL);
	assert(real_path);
	
	string full_path = string(getenv("META_BASE")?:"/usr/lib/meta") + "/" + real_path + ".allocs";
	std::ifstream in(full_path);
	auto result = in ? read_allocsites(in) : opt<vector<allocsite> >();
	free(real_path);
	return result;
}

int read_allocs_line(
	const string& str,
	string& objname,
	string& symname,
	unsigned& file_addr,
	string& cuname,
	unsigned& line,
	unsigned& end_line,
	string& alloc_targetfun,
	opt<string>& alloc_typename,
	bool& might_be_array
)
{
	istringstream s(str);

	string file_addrstr;
	string linestr;
	string endlinestr;
	string alloc_typenamestr;
	string might_be_array_str;

	#define report_error(fieldname, buf) \
	do { cerr << "Error reading field '" #fieldname "' from line: " << (buf) << endl; \
		 return 1; \
	   } while (0)
	#define check_error(stream, fieldname, buf) \
	do { \
		if ((stream).bad()) report_error(fieldname, (buf)); \
	   } while (0)		
	std::getline(s, objname, '\t'); check_error(s, objname, str);
	std::getline(s, symname, '\t'); check_error(s, symname, str);
	std::getline(s, file_addrstr, '\t'); check_error(s, offset, str);
	if (file_addrstr.substr(0, 2) != "0x") 
	{
		cerr << "str is " << str << "\nfile_addrstr is " << file_addrstr << endl;
		report_error(file_addr, file_addrstr);
	}
	istringstream offsetstream(file_addrstr.substr(2)); offsetstream >> std::hex >> file_addr; check_error(offsetstream, file_addr, file_addrstr);

	std::getline(s, cuname, '\t'); check_error(s, cuname, str);
	std::getline(s, linestr, '\t'); check_error(s, line, str);
	istringstream linestream(linestr); linestream >> line; check_error(linestream, line, linestr);
	std::getline(s, endlinestr, '\t'); check_error(s, endline, str);
	istringstream endlinestream(endlinestr); endlinestream >> end_line; check_error(endlinestream, end_line, endlinestr);
	std::getline(s, alloc_targetfun, '\t'); check_error(s, alloc_targetfun, str);
	/* From here on, we might not have the info. */
	std::getline(s, alloc_typenamestr, '\t');
	if (!s.bad() && alloc_typenamestr.length() > 0)
	{
		/* We got a typename, so continue with the rest */
		alloc_typename = alloc_typenamestr;
		std::getline(s, might_be_array_str, '\t'); check_error(s, might_be_array, str);
		istringstream might_be_array_stream(might_be_array_str); might_be_array_stream >> might_be_array; check_error(might_be_array_stream, might_be_aray, might_be_array_str);
	}
	else
	{
		alloc_typename = opt<string>();
		might_be_array = true;
	}

	return 0;
}

} // end namespace tool
} // end namespace allocs
