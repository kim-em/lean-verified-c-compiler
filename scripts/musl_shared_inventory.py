#!/usr/bin/env python3
"""The shared musl build's inventory (docs/design/MUSL-SHARED.md, section 2
and MUSL-SH-2), and the pre-handoff binding check (ledger 195, T (a); the
PIE ruling).

Reads a built musl tree (musl's own `configure && make` with `-fPIC` objects
in `obj/`, `lib/libc.so`, and the link map if one was written) and its
`dynamic.list`, with binutils' `readelf` in the C locale, and prints a JSON
report:

* the link's objects (`.lo` files, the loader's among them): the inputs the
  link map's `LOAD` records name when a map is given (`objects_from` is
  "map"), else every `.lo` file under `obj/` ("directory"), and the
  `libgcc.a` members the map shows selected;
* `libc.so`'s image: its entry symbol, program headers with their fields,
  dynamic entries with their values, the relocations of its dynamic tables
  (`DT_RELA` and `DT_JMPREL`) by type and the names of the symbolic ones,
  and its dynamic symbols (defined, weak, objects);
* the dynamic list against the exports: listed names, exported objects that
  are not listed;
* the loader's boundary: the undefined references of `dynlink.lo` and
  `dlstart.lo`;
* the pre-handoff closure: every section of the link's objects reachable by
  relocations from the loader's objects, and the symbols defined in the
  reached code (`functions`, as `object:symbol`). It is a conservative
  superset of what the loader runs before it transfers to the program: it
  follows every relocation, the runtime paths' included, and the walk
  continues through a listed name's own definition. A relocation naming a
  listed name in the closure is a reference whose slot the dynamic list
  keeps preemptible. When the name is not a defined object of the link
  (`STT_OBJECT`), the check counts it as a function slot and fails: the
  binding of such a slot changes when an image ahead of `libc.so` defines
  the function, between the loader's first relocation of `libc.so` and its
  last. A reference to a listed object is reported (`data_slots`), and the
  set of their names (`data_symbols`). The binding of such a slot can
  change only when an image other than `libc.so` defines the object (an
  earlier one in lookup order, whether the executable or a startup
  dependency), which the joint link's admission refuses
  (docs/design/MUSL-SHARED.md, section 7, step 2).

Exit status: 0 when the closure has no function slot, 1 when it has one,
2 on a usage or input error.

usage: musl_shared_inventory.py BUILD_DIR DYNAMIC_LIST [--map LINK_MAP] [--libc LIBC_SO | --no-libc]
"""

import json
import os
import re
import subprocess
import sys

LOADER = ("ldso/dynlink.lo", "ldso/dlstart.lo")
ENV = dict(os.environ, LC_ALL="C", LANG="C", LANGUAGE="")


class InputError(Exception):
    pass


def readelf(args, path):
    r = subprocess.run(["readelf", "-W"] + args + [path], capture_output=True, text=True, env=ENV)
    if r.returncode != 0 or r.stderr.strip():
        raise InputError(f"readelf {' '.join(args)} {path}: {r.stderr.strip() or 'exit ' + str(r.returncode)}")
    return r.stdout


def symbols(path, dyn=False):
    """(num, value, size, type, bind, vis, ndx, name) of the symbol table."""
    out, seen_table = [], False
    text = readelf(["--dyn-syms" if dyn else "-s"], path)
    for line in text.splitlines():
        if re.match(r"Symbol table '", line):
            seen_table = True
        m = re.match(r"\s*(\d+):\s+([0-9a-f]+)\s+(\d+|0x[0-9a-f]+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s*(\S*)", line)
        if m:
            num, val, size, typ, bind, vis, ndx, name = m.groups()
            out.append(dict(num=int(num), value=int(val, 16), size=int(size, 0), type=typ, bind=bind,
                            vis=vis, ndx=ndx, name=name.split("@")[0]))
    if text.strip() and not seen_table or dyn and not out:
        raise InputError(f"{path}: readelf printed no symbol table")
    return out


def sections(path):
    """Section index -> (name, flags)."""
    out = {}
    for line in readelf(["-S"], path).splitlines():
        m = re.match(r"\s*\[\s*(\d+)\]\s+(\S+)\s+\S+\s+[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+\s+[0-9a-f]+\s+([A-Za-z]*)\s",
                     line)
        if m:
            out[m.group(1)] = (m.group(2), m.group(3))
    if not out:
        raise InputError(f"{path}: readelf printed no section header")
    return out


RELOC_HEAD = re.compile(r"(?:Relocation section '(?P<sec>[^']*)'|'(?P<dyn>RELA|PLT)' relocation section) at offset")
RELOC_ROW = re.compile(r"\s*([0-9a-f]+)\s+[0-9a-f]+\s+(R_X86_64_\S+)(?:\s+[0-9a-f]+\s+(\S+))?")


def relocations(path, dynamic=False):
    """(table, offset, type, symbol name or None) of each relocation: of every
    relocation section of an object, or (`dynamic`) of an image's dynamic
    tables, `DT_RELA` and `DT_JMPREL`, whatever else the image retains."""
    out, cur, heads = [], None, 0
    text = readelf(["-D", "-r"] if dynamic else ["-r"], path)
    for line in text.splitlines():
        m = RELOC_HEAD.match(line)
        if m:
            cur, heads = m.group("sec") or m.group("dyn"), heads + 1
            continue
        m = RELOC_ROW.match(line)
        if m and cur is not None:
            off, t, n = m.groups()
            out.append((cur, int(off, 16), t, n.split("@")[0] if n else None))
    if heads == 0 and "no relocations" not in text.lower():
        raise InputError(f"{path}: readelf -r printed neither a relocation table nor 'no relocations'")
    return out


def reloc_target_section(table):
    """The section a relocation table of an object applies to."""
    return table[len(".rela"):] if table.startswith(".rela") else table[len(".rel"):]


def census(build):
    obj = os.path.join(build, "obj")
    if not os.path.isdir(obj):
        raise InputError(f"no object directory {obj}")
    found = []

    def fail(e):
        raise InputError(f"reading {e.filename}: {e.strerror}")
    for d, _, fs in os.walk(obj, onerror=fail):
        for f in fs:
            if f.endswith(".lo"):
                found.append(os.path.relpath(os.path.join(d, f), obj))
    return sorted(found)


def map_objects(map_path):
    """The `.lo` inputs of the link, from the map's `LOAD` records, relative
    to `obj/`."""
    out = []
    with open(map_path) as f:
        for line in f:
            m = re.match(r"LOAD\s+(\S+\.lo)\s*$", line)
            if m:
                p = m.group(1)
                i = p.find("obj/")
                out.append(p[i + 4:] if i >= 0 else p)
    if not out:
        raise InputError(f"{map_path}: no LOAD record of a .lo input")
    return sorted(set(out))


def strip_comments(text):
    """A GNU ld script without its `/* */` comments (which may span lines)
    and `#` line comments."""
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    if "/*" in text:
        raise InputError("an unterminated /* comment in the dynamic list")
    return "\n".join(line.split("#")[0] for line in text.splitlines())


def listed_names(path):
    with open(path) as f:
        text = strip_comments(f.read())
    return set(re.findall(r"[A-Za-z_][A-Za-z0-9_]*", text))


def libgcc_members(map_path):
    """The `libgcc.a` members the map's archive table records, whether the
    reason is on the member's line or wrapped onto the next."""
    members, in_table = [], False
    with open(map_path) as f:
        for line in f:
            if line.startswith("Archive member included"):
                in_table = True
                continue
            if in_table and line.strip() and not line[0].isspace():
                m = re.match(r"(\S*libgcc[^\s(]*\.a)\(([^)]+)\)", line)
                if m:
                    members.append(m.group(2))
                elif not re.match(r"\S+\.a\(", line):
                    in_table = False
    return sorted(set(members))


def image_report(libc):
    hdr = readelf(["-h"], libc)
    need = {"Class": "ELF64", "Type": "DYN", "Machine": "X86-64"}
    for k, v in need.items():
        m = re.search(rf"^\s*{k}:\s+(.*)$", hdr, re.M)
        if not m or v not in m.group(1):
            raise InputError(f"{libc}: not an x86-64 ELF64 shared object ({k}: {m.group(1) if m else 'missing'})")
    m = re.search(r"Entry point address:\s+0x([0-9a-f]+)", hdr)
    if not m:
        raise InputError(f"{libc}: readelf printed no entry point")
    entry = int(m.group(1), 16)
    dyn = symbols(libc, dyn=True)
    defined = [s for s in dyn if s["ndx"] != "UND" and s["name"]]
    rel = relocations(libc, dynamic=True)
    kinds = {}
    for _, _, t, _ in rel:
        kinds[t] = kinds.get(t, 0) + 1
    symbolic = sorted({n for _, _, t, n in rel if n and t != "R_X86_64_RELATIVE"})
    entry_syms = sorted({s["name"] for s in defined if s["value"] == entry})
    phdrs = [dict(type=t, offset=int(o, 16), vaddr=int(v, 16), filesz=int(fs, 16), memsz=int(ms, 16),
                  flags=fl.replace(" ", ""), align=int(al, 16))
             for t, o, v, fs, ms, fl, al in re.findall(
                 r"^\s+([A-Z_]+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)\s+0x[0-9a-f]+\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)"
                 r"\s+([RWE ]+?)\s+0x([0-9a-f]+)$", readelf(["-l"], libc), re.M)]
    dents = [dict(tag=t, value=v.strip())
             for t, v in re.findall(r"^\s*0x[0-9a-f]+\s+\((\S+)\)\s+(.*)$", readelf(["-d"], libc), re.M)]
    if not phdrs or not any(p["type"] == "DYNAMIC" for p in phdrs) or not dents:
        raise InputError(f"{libc}: no program headers or no dynamic section")
    return dict(entry=entry_syms, phdrs=phdrs, dynamic=dents, dynamic_count=len(dents), relocs=kinds,
                symbolic_names=symbolic,
                dynsym=dict(defined=len({s["name"] for s in defined}),
                            weak=len({s["name"] for s in defined if s["bind"] == "WEAK"}),
                            objects=sorted({s["name"] for s in defined if s["type"] == "OBJECT"})))


def closure(build, los, listed):
    """The sections reachable from the loader's objects, the symbols defined
    in their code, and the relocations in them that name listed names
    (function slots, data slots)."""
    obj = os.path.join(build, "obj")
    defs = {}      # global name -> (lo, section): the strong definition if any, else the first
    objects_ = set()  # global names some object defines as STT_OBJECT
    nodes = {}     # (lo, section) -> [(offset, reloc type, target)]
    locals_ = {}   # (lo, name) -> section
    code = {}      # (lo, section) -> defined symbol names, for executable sections
    for lo in los:
        path = os.path.join(obj, lo)
        secs = sections(path)
        for s in symbols(path):
            if s["ndx"] in ("UND", "ABS", "COM") or not s["name"] or s["type"] in ("SECTION", "FILE"):
                continue
            sec = secs.get(s["ndx"])
            if sec is None:
                continue
            name, flags = sec
            if "X" in flags:
                code.setdefault((lo, name), set()).add(s["name"])
            if s["bind"] == "LOCAL":
                locals_[(lo, s["name"])] = name
                continue
            if s["type"] == "OBJECT":
                objects_.add(s["name"])
            if s["name"] not in defs or s["bind"] == "GLOBAL":
                defs[s["name"]] = (lo, name)
        for table, off, t, n in relocations(path):
            nodes.setdefault((lo, reloc_target_section(table)), []).append((off, t, n))
    roots = sorted({(lo, sec) for (lo, sec) in list(nodes) + list(code) if lo in LOADER})
    seen, todo, fslots, dslots = set(roots), list(roots), set(), set()
    while todo:
        lo, sec = todo.pop()
        for off, t, n in nodes.get((lo, sec), []):
            if n is None:
                continue
            if n in listed:
                (dslots if n in objects_ else fslots).add((n, lo, sec, off, t))
            if n.startswith("."):
                tgt = (lo, n)                       # a section symbol: this object's own section
            elif (lo, n) in locals_:
                tgt = (lo, locals_[(lo, n)])
            elif n in defs:
                tgt = defs[n]
            else:
                continue                            # no object of the link defines it: the linker's or none
            if tgt not in seen:
                seen.add(tgt)
                todo.append(tgt)
    fns = sorted(f"{lo}:{s}" for (lo, sec) in seen for s in code.get((lo, sec), ()))
    fmt = lambda xs: [dict(name=n, object=lo, section=sec, offset=off, reloc=t) for (n, lo, sec, off, t) in sorted(xs)]
    return dict(functions=fns, function_count=len(fns), function_slots=fmt(fslots), data_slots=fmt(dslots),
                data_symbols=sorted({x[0] for x in dslots}))


def parse_args(argv):
    args, opts = [], {}
    it = iter(argv)
    for a in it:
        if a in ("--map", "--libc"):
            v = next(it, None)
            if v is None or v.startswith("--"):
                return None
            opts[a] = v
        elif a == "--no-libc":
            opts[a] = True
        elif a.startswith("--"):
            return None
        else:
            args.append(a)
    if len(args) != 2 or ("--libc" in opts and "--no-libc" in opts):
        return None
    return args, opts


def main(argv):
    parsed = parse_args(argv)
    if parsed is None:
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    (build, dlist), opts = parsed
    try:
        for p in [dlist] + [opts[k] for k in ("--map", "--libc") if k in opts]:
            if not os.path.isfile(p):
                raise InputError(f"no file {p}")
        if "--map" in opts:
            los, src = map_objects(opts["--map"]), "map"
            absent = [lo for lo in los if not os.path.isfile(os.path.join(build, "obj", lo))]
            if absent:
                raise InputError(f"the map's input {absent[0]} is not under {os.path.join(build, 'obj')}")
        else:
            los, src = census(build), "directory"
        listed = listed_names(dlist)
        missing = [lo for lo in LOADER if lo not in los]
        if missing:
            raise InputError("no loader object " + ", ".join(missing) + " under " + os.path.join(build, "obj"))
        rep = dict(objects=len(los), objects_from=src, object_paths=los,
                   loader_objects=[lo for lo in los if lo in LOADER], listed=sorted(listed))
        boundary = {}
        for lo in LOADER:
            boundary[lo] = sorted({s["name"] for s in symbols(os.path.join(build, "obj", lo))
                                   if s["ndx"] == "UND" and s["name"]})
        rep["loader_undefined"] = boundary
        if "--map" in opts:
            rep["libgcc_members"] = libgcc_members(opts["--map"])
        if "--no-libc" not in opts:
            libc = opts.get("--libc", os.path.join(build, "lib", "libc.so"))
            if not os.path.isfile(libc):
                raise InputError(f"no image {libc} (--no-libc for an inventory of the objects only)")
            img = image_report(libc)
            img["exported_objects_unlisted"] = [n for n in img["dynsym"]["objects"] if n not in listed]
            rep["libc_so"] = img
        rep["pre_handoff"] = closure(build, los, listed)
    except (InputError, OSError) as e:
        print(f"musl-shared-inventory: {e}", file=sys.stderr)
        return 2
    json.dump(rep, sys.stdout, indent=1, sort_keys=True)
    print()
    slots = rep["pre_handoff"]["function_slots"]
    for s in slots:
        print(f"musl-shared-inventory: the pre-handoff closure references the listed function {s['name']} "
              f"({s['object']}, {s['section']}+{s['offset']:#x}, {s['reloc']})", file=sys.stderr)
    return 1 if slots else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
