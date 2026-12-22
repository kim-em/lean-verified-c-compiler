#!/usr/bin/env python3
"""The shared musl build's inventory (docs/design/MUSL-SHARED.md, section 2
and MUSL-SH-2), and the pre-handoff binding check (ledger 195, T (a); the
PIE ruling).

Reads a built musl tree (musl's own `configure && make` with `-fPIC` objects
in `obj/`, `lib/libc.so`, and the link map if one was written) and its
`dynamic.list`, with binutils' `readelf`, and prints a JSON report:

* the link's objects (`.lo` files, the loader's among them) and the `libgcc.a`
  members the map shows selected;
* `libc.so`'s image: its entry symbol, program headers, dynamic entries,
  dynamic relocations by type and the names of the symbolic ones, and its
  dynamic symbols (defined, weak, objects);
* the dynamic list against the exports: listed names, exported objects that
  are not listed;
* the loader's boundary: the undefined references of `dynlink.lo` and
  `dlstart.lo`;
* the pre-handoff closure: every function of libc's objects reachable by
  relocations from the loader's objects (a superset of what the loader
  calls before it transfers to the program), and the references in it to
  a name the dynamic list keeps preemptible. A reference to a listed
  function is a slot whose binding changes when an image ahead of
  `libc.so` defines the function, between the loader's first relocation
  of `libc.so` and its last: the check fails on one. A reference to a
  listed object is reported (`data_slots`): its binding is the same
  before and after unless the executable defines the object, which the
  executable's own check refuses.

Exit status: 0 when the closure has no function slot, 1 when it has one,
2 on a usage or input error.

usage: musl_shared_inventory.py BUILD_DIR DYNAMIC_LIST [--map LINK_MAP] [--libc LIBC_SO]
"""

import json
import os
import re
import subprocess
import sys

LOADER = ("ldso/dynlink.lo", "ldso/dlstart.lo")


def readelf(args, path):
    r = subprocess.run(["readelf", "-W"] + args + [path], capture_output=True, text=True)
    if r.returncode != 0:
        raise InputError(f"readelf {' '.join(args)} {path}: {r.stderr.strip()}")
    return r.stdout


class InputError(Exception):
    pass


def symbols(path, dyn=False):
    """(num, value, size, type, bind, vis, ndx, name) of the symbol table."""
    out = []
    for line in readelf(["--dyn-syms" if dyn else "-s"], path).splitlines():
        m = re.match(r"\s*(\d+):\s+([0-9a-f]+)\s+(\d+|0x[0-9a-f]+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s*(\S*)", line)
        if m:
            num, val, size, typ, bind, vis, ndx, name = m.groups()
            out.append(dict(num=int(num), value=int(val, 16), size=int(size, 0), type=typ, bind=bind,
                            vis=vis, ndx=ndx, name=name.split("@")[0]))
    return out


def sections(path):
    """Section index -> name."""
    out = {}
    for line in readelf(["-S"], path).splitlines():
        m = re.match(r"\s*\[\s*(\d+)\]\s+(\S+)", line)
        if m:
            out[m.group(1)] = m.group(2)
    return out


def relocations(path):
    """(section the relocations apply to, type, symbol name) of each relocation."""
    out, cur = [], None
    for line in readelf(["-r"], path).splitlines():
        m = re.match(r"Relocation section '\.rela(\S*)'", line)
        if m:
            cur = m.group(1)
            continue
        m = re.match(r"\s*[0-9a-f]+\s+[0-9a-f]+\s+(R_X86_64_\S+)\s+[0-9a-f]+\s+(\S+)", line)
        if m and cur is not None:
            out.append((cur, m.group(1), m.group(2).split("@")[0]))
        elif cur is not None:
            m = re.match(r"\s*[0-9a-f]+\s+[0-9a-f]+\s+(R_X86_64_\S+)\s*", line)
            if m:
                out.append((cur, m.group(1), None))
    return out


def objects(build):
    obj = os.path.join(build, "obj")
    found = []
    for d, _, fs in os.walk(obj):
        for f in fs:
            if f.endswith(".lo"):
                found.append(os.path.relpath(os.path.join(d, f), obj))
    return sorted(found)


def listed_names(path):
    names = set()
    with open(path) as f:
        for line in f:
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", line.split("#")[0]):
                names.add(tok)
    return names


def libgcc_members(map_path):
    members = []
    with open(map_path) as f:
        for line in f:
            m = re.match(r"\S*libgcc[^(]*\.a\((\S+)\)\s*$", line.strip())
            if m:
                members.append(m.group(1))
    return sorted(set(members))


def image_report(libc):
    dyn = symbols(libc, dyn=True)
    defined = [s for s in dyn if s["ndx"] != "UND" and s["name"]]
    rel = relocations(libc)
    kinds = {}
    for _, t, _ in rel:
        kinds[t] = kinds.get(t, 0) + 1
    symbolic = sorted({n for _, t, n in rel if n and t != "R_X86_64_RELATIVE"})
    hdr = readelf(["-h"], libc)
    entry = int(re.search(r"Entry point address:\s+0x([0-9a-f]+)", hdr).group(1), 16)
    entry_syms = sorted({s["name"] for s in defined if s["value"] == entry})
    phdrs = re.findall(r"^\s+([A-Z_]+)\s+0x", readelf(["-l"], libc), re.M)
    dents = re.findall(r"^\s*0x[0-9a-f]+\s+\((\S+)\)", readelf(["-d"], libc), re.M)
    return dict(entry=entry_syms, phdrs=phdrs, dynamic=dents, dynamic_count=len(dents), relocs=kinds,
                symbolic_names=symbolic,
                dynsym=dict(defined=len({s["name"] for s in defined}),
                            weak=len({s["name"] for s in defined if s["bind"] == "WEAK"}),
                            objects=sorted({s["name"] for s in defined if s["type"] == "OBJECT"})))


def closure(build, los, listed):
    """The functions reachable from the loader's objects, and the references
    in them to listed names (function slots, data slots)."""
    obj = os.path.join(build, "obj")
    defs = {}      # global name -> (lo, section), FUNC or OBJECT with its type
    nodes = {}     # (lo, section) -> [(reloc type, target)]
    locals_ = {}   # (lo, name) -> section, for static functions
    for lo in los:
        path = os.path.join(obj, lo)
        secs = sections(path)
        for s in symbols(path):
            if s["ndx"] in ("UND", "ABS", "COM") or not s["name"]:
                continue
            sec = secs.get(s["ndx"])
            if sec is None or s["type"] not in ("FUNC", "OBJECT"):
                continue
            if s["bind"] == "LOCAL":
                locals_[(lo, s["name"])] = sec
            elif s["name"] not in defs or s["bind"] == "GLOBAL":
                defs[s["name"]] = (lo, sec, s["type"])
        for sec, t, n in relocations(path):
            nodes.setdefault((lo, sec), []).append((t, n))
    functions = {n for n, (_, _, t) in defs.items() if t == "FUNC"}
    roots = [(lo, sec) for (lo, sec) in nodes if lo in LOADER]
    seen, todo, fslots, dslots = set(roots), list(roots), set(), set()
    while todo:
        lo, sec = todo.pop()
        for t, n in nodes.get((lo, sec), []):
            if n is None:
                continue
            if n in listed:
                (fslots if n in functions else dslots).add((n, lo, sec, t))
                continue
            if n.startswith("."):
                tgt = (lo, n)                       # a section symbol: this object's own section
            elif (lo, n) in locals_:
                tgt = (lo, locals_[(lo, n)])
            elif n in defs:
                tgt = defs[n][:2]
            else:
                continue                            # undefined everywhere: assembly or the linker's
            if tgt not in seen:
                seen.add(tgt)
                todo.append(tgt)
    fns = sorted({sec[len(".text."):] for (lo, sec) in seen if lo not in LOADER and sec.startswith(".text.")})
    fmt = lambda xs: [dict(name=n, object=lo, section=sec, reloc=t) for (n, lo, sec, t) in sorted(xs)]
    return dict(functions=fns, function_slots=fmt(fslots), data_slots=fmt(dslots))


def main(argv):
    args, opts = [], {}
    it = iter(argv)
    for a in it:
        if a in ("--map", "--libc"):
            opts[a] = next(it, None)
        else:
            args.append(a)
    if len(args) != 2 or None in opts.values():
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    build, dlist = args
    try:
        los = objects(build)
        listed = listed_names(dlist)
        missing = [lo for lo in LOADER if lo not in los]
        if missing:
            raise InputError("no loader object " + ", ".join(missing) + " under " + os.path.join(build, "obj"))
        rep = dict(objects=len(los), loader_objects=[lo for lo in los if lo in LOADER], listed=sorted(listed))
        boundary = {}
        for lo in LOADER:
            boundary[lo] = sorted({s["name"] for s in symbols(os.path.join(build, "obj", lo))
                                   if s["ndx"] == "UND" and s["name"]})
        rep["loader_undefined"] = boundary
        if "--map" in opts:
            rep["libgcc_members"] = libgcc_members(opts["--map"])
        libc = opts.get("--libc", os.path.join(build, "lib", "libc.so"))
        if os.path.exists(libc):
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
        print(f"musl-shared-inventory: the pre-handoff closure calls the preemptible {s['name']} "
              f"({s['object']}, {s['section']}, {s['reloc']})", file=sys.stderr)
    return 1 if slots else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
