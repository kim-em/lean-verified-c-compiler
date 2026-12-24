#!/usr/bin/env python3
"""The shared musl build's inventory (docs/design/MUSL-SHARED.md, section 2
and MUSL-SH-2), and the pre-handoff binding check (ledger 195, T (a); the
PIE ruling).

Reads a built musl tree (musl's own `configure && make` with `-fPIC` objects
in `obj/`, `lib/libc.so`, and the link map if one was written) and its
`dynamic.list`, with binutils' `readelf` in the C locale, and prints a JSON
report:

* the link's objects (`.lo` files, the loader's among them): the inputs the
  link map's `LOAD` records name, in link order, when a map is given
  (`objects_from` is "map"), else every `.lo` file under `obj/`
  ("directory"); and the `libgcc.a` members the map's archive records show
  selected. A map must be GNU ld's, written in the C locale;
* `libc.so`'s image: its entry address and the symbols at it (from the
  rows `readelf -s` prints, `.symtab`'s and, for a stripped image,
  `.dynsym`'s), program headers with their
  fields, dynamic entries with their values, the relocations of its
  dynamic tables (`DT_RELA` and `DT_JMPREL`) by type and the names of the
  symbolic ones, and its dynamic symbols (defined, weak, objects);
* the dynamic list against the exports: listed names, exported objects that
  are not listed. The list must be musl's explicit form, `{ name; ... };`,
  with `/* */` and `#` comments;
* the loader's boundary: the undefined references of `dynlink.lo` and
  `dlstart.lo`;
* the pre-handoff closure: every section of the link's objects reachable by
  relocations from the loader's objects, and the symbols defined in the
  reached code (`functions`, as `object:symbol`). It is a conservative
  superset of what the loader's `.lo` code runs before it transfers to the
  program: it follows every relocation, the runtime paths' included, through
  a local or section symbol to its own section, and through any other symbol
  to every `.lo` definition of the name (strong and weak), a listed name's
  included. The selected `libgcc.a` members are listed, not walked.

The check is conservative too. A relocation in the closure through a
non-local, non-section symbol that names a listed name is a *candidate*
slot (one through a local symbol follows its section and is no candidate): whether the link makes it a preemptible
dynamic relocation is the image's. The check fails on a candidate whose
name the link's objects do not define only as objects (`STT_OBJECT`,
common symbols included): when it is a real slot of a function, its
binding changes between the loader's symbolic relocation of `libc.so` in
stage 2 and its final symbolic relocation in stage 3 (stage 1 does only the
relative ones) if the stage-3 winner under T-L1's lookup is an earlier
image's definition. A candidate whose name is
an object's is reported (`data_slots`), with the set of their names
(`data_symbols`). Such a slot's binding can change only when an image other
than `libc.so` has a definition of the object that T-L1's lookup accepts
(not a canonical undefined symbol with a nonzero value). By the coordinator's ruling (2026-12-22)
the future joint link refuses such a program; this script only emits the
names it needs (docs/design/MUSL-SHARED.md, section 7, step 2).

`loader_data_objects` is a conservative inventory of the cross-object data
names the loader references directly: every name that a relocation in a
loader object's sections names through a non-local symbol, that no loader
object defines (a common request included), and that the link's other
objects define only as objects (common symbols included), listed or
hidden. It measures references, not writes (a name only read is listed; a
store through a returned pointer, such as `errno` through
`__errno_location`, names no object). The future joint theorem's
environment may write these in its admitted runs, only before the handoff
and subject to the memory model's checks (ledger 195, T a; the
coordinator's ruling of 2026-12-22, (b)).

With the image, `loader_data_objects_hidden` lists the loader data
objects that `libc.so` does not export (no defined dynamic symbol, other
than a hidden or internal one, lies in the object's definition, as the
image's full symbol table gives it), and `loader_data_objects_exported`
the rest, each with the dynamic symbols that export it (`exported_as`,
its aliases such as `environ` included). Only a hidden one can be private:
an exported object is the environment's to reach by its dynamic symbol
(`dlsym`). A candidate the image's symbol table does not define as an
object (a stripped image) is an input error.

`loader_data_refs` lists every input the link selects outside the loader
(the map's `.lo` objects, or without `--map` those under `obj/`, and the
archive members the map's records show selected, such as `libgcc.a`'s
`_muldc3.o`, read with `ar p`), every object under `obj/crt/` (musl's
startup objects), and GCC's own startup objects `crtbeginS.o` and
`crtendS.o` (the paths the build's compiler command, `CC` in `config.mak`
with its arguments, else `gcc`, prints for `-print-file-name` when run in
the build directory), whose symbol table names a `loader_data_objects`
name through a non-local symbol (a reference or a definition), with the
names, the input's planned source and whether `lean-cc` is shown to have
compiled it (`lean_cc_checked`). The planned source is the design's split:
`assembly` (a `.s` or `.S` source of the same path under musl's `srcdir`,
from `config.mak`, else under the build directory); `unknown` (no source
found); `crt`; `gcc-crt`; `archive`; `gcc-c`, a C unit MUSL.md's Q7 builds
with gcc (`Q7_GCC_UNITS`, with the unit paths of `--planned-foreign FILE`,
a route's own selections); and `c`, any other C unit. The loader is the
objects of the loader-defined names' rule (`ldso/dynlink.lo`,
`ldso/dlstart.lo`). `loader_data_archive_members` lists the selected
members, and `loader_data_inputs_complete` is whether the map enumerated
them (false without `--map`). Every `LOAD` input of the map must be a
`.lo` object or an archive, and every selected member must be readable;
otherwise it is an input error.

Two fields derive from it:

* `loader_data_foreign_refs`, the evidence, fails closed: every entry
  whose object `lean-cc` is not shown to have compiled. An object is shown
  `lean-cc`'s only when it carries a unit record note (`.note.vcc.unit`)
  and `lean-cc --check-ast-record=REC OBJ` accepts the AST record
  `OBJ.vcc-ast-record` beside it: the same check the image check relies
  on (docs/DRIVER.md, `--check-ast-record`; Driver/AstRecord.lean). It
  makes separate comparisons: the object's SHA-256 and size against the
  record's (Driver/AstRecord.lean:863-865); the record's unit, compiled
  again, against the assembly digest the record names; and the object's
  note's tag, level and assembly hash against that compilation
  (Driver/AstRecord.lean:601-606). An archive member or GCC startup object
  is never shown. Without `--lean-cc LEAN_CC` no object is shown, so every
  entry is foreign. The joint theorem's premise that no foreign component
  but the loader names a listed object (#1304, OnlyLoaderNames) needs it
  empty, with the inputs complete, on the `lean-cc`-built `libc.so`.
* `loader_data_refs_planned_split`, the design's expectation, not
  evidence: the entries whose planned source is not `c`. It can be
  incomplete: a unit the design builds with gcc that no list here names
  counts as `c`.

Exit status: 0 when the closure has no function candidate and the planned
split is empty (and, with `--require-checked`, the evidence field too,
with the inputs complete), 1 when one of them fails, 2 on a usage or
input error.

usage: musl_shared_inventory.py BUILD_DIR DYNAMIC_LIST [--map LINK_MAP] [--libc LIBC_SO | --no-libc] [--lean-cc LEAN_CC] [--planned-foreign FILE] [--require-checked]
"""

import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

LOADER = ("ldso/dynlink.lo", "ldso/dlstart.lo")
# The planned split only (an expectation, which can be incomplete: the
# evidence field, `loader_data_foreign_refs`, fails closed and does not use
# it). The musl C units docs/design/MUSL.md's Q7 builds with gcc, by source
# path without the architecture directory (`src/math/x86_64/fma.c` is
# `src/math/fma`). MUSL.md has no single list; this one is taken from Q7's
# text and section 3.5's table: `fma`, `fmaf`, `ilogb`, `ilogbf`,
# `nearbyint`, `nearbyintf`, the `lrint` family, the C units that use the
# nonlocal transfer (`siglongjmp.c`, `sigsetjmp_tail.c`, `timer_create.c`;
# the loader's `dynlink.c` apart), and `crt/crt1.c`; and the conditional
# ones, included whatever route is chosen: `semctl.c`, `mremap.c`, the
# `lround` family, the stdio units with a `va_arg` fetch (O8: the four
# formatted I/O engines), and O8.21's foreign `strfmon.c` with the engines'
# callbacks (`snprintf.c`, `fprintf.c`, `fscanf.c`). A route's other
# selections, such as (A3)'s outlined object, whose path its recorded patch
# gives, come from `--planned-foreign FILE`.
Q7_GCC_UNITS = frozenset([
    "src/math/fma", "src/math/fmaf", "src/math/ilogb", "src/math/ilogbf", "src/math/nearbyint",
    "src/math/nearbyintf", "src/math/lrint", "src/math/lrintf", "src/math/lrintl", "src/math/llrint",
    "src/math/llrintf", "src/math/llrintl", "src/signal/siglongjmp", "src/signal/sigsetjmp_tail",
    "src/time/timer_create", "crt/crt1", "src/ipc/semctl", "src/mman/mremap", "src/math/lround",
    "src/math/lroundf", "src/math/lroundl", "src/math/llround", "src/math/llroundf", "src/math/llroundl",
    "src/stdio/vfprintf", "src/stdio/vfscanf", "src/stdio/vfwprintf", "src/stdio/vfwscanf",
    "src/locale/strfmon", "src/stdio/snprintf", "src/stdio/fprintf", "src/stdio/fscanf"])
GCC_CRT = ("crtbeginS.o", "crtendS.o")
ENV = dict(os.environ, LC_ALL="C", LANG="C", LANGUAGE="")


class InputError(Exception):
    pass


def readelf(args, path):
    r = subprocess.run(["readelf", "-W"] + args + [path], capture_output=True, env=ENV)
    try:
        out, err = r.stdout.decode(), r.stderr.decode()
    except UnicodeDecodeError:
        raise InputError(f"readelf {' '.join(args)} {path}: output is not text")
    if r.returncode != 0 or err.strip():
        raise InputError(f"readelf {' '.join(args)} {path}: {err.strip() or 'exit ' + str(r.returncode)}")
    return out


def read_text(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except UnicodeDecodeError:
        raise InputError(f"{path} is not text")


def elf_kind(path):
    """(class, type, machine) of an ELF file from its header bytes."""
    with open(path, "rb") as f:
        h = f.read(20)
    if len(h) < 20 or h[:4] != b"\x7fELF" or h[5] != 1:
        raise InputError(f"{path}: not a little-endian ELF file")
    return h[4], int.from_bytes(h[16:18], "little"), int.from_bytes(h[18:20], "little")


def check_object(path):
    if elf_kind(path) != (2, 1, 62):
        raise InputError(f"{path}: not an x86-64 ELF64 relocatable object")


SYM_ROW = re.compile(r"\s*(\d+):\s+([0-9a-f]+)\s+(\d+|0x[0-9a-f]+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s*(\S*)")


def symbols(path, dyn=False):
    """(num, value, size, type, bind, vis, ndx, name) of the symbol table."""
    out, seen_table = [], False
    text = readelf(["--dyn-syms" if dyn else "-s"], path)
    for line in text.splitlines():
        if line.startswith("Symbol table '"):
            seen_table = True
            if not dyn and ".dynsym" in line:
                continue
        m = SYM_ROW.match(line)
        if m:
            num, val, size, typ, bind, vis, ndx, name = m.groups()
            out.append(dict(num=int(num), value=int(val, 16), size=int(size, 0), type=typ, bind=bind,
                            vis=vis, ndx=ndx, name=name.split("@")[0]))
    if text.strip() and not seen_table or dyn and not out:
        raise InputError(f"{path}: readelf printed no symbol table")
    return out


def symtab(path):
    """The symbol rows `readelf -s` prints, by symbol index: for a `.lo`
    object, which has only `.symtab`, that table."""
    return {s["num"]: s for s in symbols(path)}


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
RELOC_ROW = re.compile(r"\s*([0-9a-f]+)\s+([0-9a-f]+)\s+(R_X86_64_\S+)(?:\s+[0-9a-f]+\s+(\S+))?")
NO_RELOCS = ("There are no relocations in this file.", "There are no dynamic relocations in this file.")


def relocations(path, dynamic=False):
    """(table, offset, type, symbol index, symbol name or None) of each
    relocation: of every relocation section of an object, or (`dynamic`) of
    an image's dynamic tables, `DT_RELA` and `DT_JMPREL`, whatever else the
    image retains."""
    out, cur, heads = [], None, 0
    text = readelf(["-D", "-r"] if dynamic else ["-r"], path)
    for line in text.splitlines():
        m = RELOC_HEAD.match(line)
        if m:
            cur, heads = m.group("sec") or m.group("dyn"), heads + 1
            continue
        m = RELOC_ROW.match(line)
        if m and cur is not None:
            off, info, t, n = m.groups()
            out.append((cur, int(off, 16), t, int(info, 16) >> 32, n.split("@")[0] if n else None))
    if heads == 0 and text.strip() not in NO_RELOCS:
        raise InputError(f"{path}: readelf -r printed neither a relocation table nor that there is none")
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


def map_objects(map_path, build):
    """The `.lo` inputs of the link, in link order, from the map's `LOAD`
    records, relative to `BUILD_DIR/obj`. A relative path is the link's,
    which musl runs in the build directory."""
    out = []
    obj = os.path.realpath(os.path.join(build, "obj"))
    for line in read_text(map_path).splitlines():
        m = re.match(r"LOAD (.+\.lo)\s*$", line)
        if m:
            p = os.path.realpath(os.path.join(build, m.group(1)))
            if os.path.commonpath([p, obj]) != obj:
                raise InputError(f"the map's input {m.group(1)} is not under {obj}")
            rel = os.path.relpath(p, obj)
            if rel not in out:
                out.append(rel)
    if not out:
        raise InputError(f"{map_path}: no LOAD record of a .lo input")
    return out


def listed_names(path):
    """The names of an explicit dynamic list, `{ name; ... };`, scanned left
    to right so that a comment opener counts only outside a comment."""
    text, i, toks = read_text(path), 0, []
    while i < len(text):
        c = text[i]
        if text.startswith("/*", i):
            j = text.find("*/", i + 2)
            if j < 0:
                raise InputError(f"{path}: an unterminated /* comment")
            i = j + 2
        elif c == "#":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        elif c.isspace():
            i += 1
        elif c in "{};":
            toks.append(c)
            i += 1
        else:
            m = re.compile(r"[A-Za-z_][A-Za-z0-9_]*").match(text, i)
            if not m:
                raise InputError(f"{path}: unexpected {c!r}; only musl's explicit form is read")
            toks.append(m.group(0))
            i = m.end()
    if toks[:1] != ["{"] or toks[-2:] != ["}", ";"]:
        raise InputError(f"{path}: not a dynamic list of the form {{ name; ... }};")
    body, names = toks[1:-2], set()
    if len(body) % 2 or any(body[k] in "{};" or body[k + 1] != ";" for k in range(0, len(body), 2)):
        raise InputError(f"{path}: each entry of the dynamic list must be a name and ';'")
    names.update(body[0::2])
    return names


def libgcc_members(map_path):
    """The `libgcc.a` members the map's archive records name: a record
    starts in column 0 with `ARCHIVE(MEMBER)`, its reason on the same line
    or wrapped onto the next."""
    members = []
    for line in read_text(map_path).splitlines():
        m = re.match(r"(\S.*?)\(([^()]+)\)(?:\s|$)", line)
        if m and os.path.basename(m.group(1)) == "libgcc.a":
            members.append(m.group(2))
    return sorted(set(members))


def image_report(libc):
    if elf_kind(libc) != (2, 3, 62):
        raise InputError(f"{libc}: not an x86-64 ELF64 shared object")
    hdr = readelf(["-h"], libc)
    m = re.search(r"Entry point address:\s+0x([0-9a-f]+)", hdr)
    if not m:
        raise InputError(f"{libc}: readelf printed no entry point")
    entry = int(m.group(1), 16)
    dyn = symbols(libc, dyn=True)
    defined = [s for s in dyn if s["ndx"] != "UND" and s["name"]]
    full = [s for s in symbols(libc) if s["ndx"] not in ("UND", "ABS") and s["name"]]
    rel = relocations(libc, dynamic=True)
    kinds = {}
    for _, _, t, _, _ in rel:
        kinds[t] = kinds.get(t, 0) + 1
    symbolic = sorted({n for _, _, t, _, n in rel if n and t != "R_X86_64_RELATIVE"})
    entry_syms = sorted({s["name"] for s in (full or defined) if s["value"] == entry and s["type"] != "SECTION"})
    phdrs = [dict(type=t, offset=int(o, 16), vaddr=int(v, 16), paddr=int(pa, 16), filesz=int(fs, 16),
                  memsz=int(ms, 16), flags=fl.replace(" ", ""), align=int(al, 16))
             for t, o, v, pa, fs, ms, fl, al in re.findall(
                 r"^\s+([A-Z_]+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+)"
                 r"\s+([RWE ]+?)\s+0x([0-9a-f]+)$", readelf(["-l"], libc), re.M)]
    dents = [dict(tag=t, value=v.strip())
             for t, v in re.findall(r"^\s*0x[0-9a-f]+\s+\((\S+)\)\s+(.*)$", readelf(["-d"], libc), re.M)]
    if not phdrs or not any(p["type"] == "DYNAMIC" for p in phdrs) or not dents:
        raise InputError(f"{libc}: no program headers or no dynamic section")
    return dict(entry=entry_syms, entry_address=entry, phdrs=phdrs, dynamic=dents, dynamic_count=len(dents),
                relocs=kinds, symbolic_names=symbolic,
                dynsym=dict(defined=len({s["name"] for s in defined}),
                            weak=len({s["name"] for s in defined if s["bind"] == "WEAK"}),
                            objects=sorted({s["name"] for s in defined if s["type"] == "OBJECT"})))


def closure(build, los, listed):
    """The sections of the `.lo` inputs reachable from the loader's objects
    (a local or section symbol's relocation to its own section, any other to
    every `.lo` definition of the name), the symbols defined in their code,
    and the relocations in them that name listed names (function candidates,
    data candidates)."""
    obj = os.path.join(build, "obj")
    defs = {}      # global name -> [(lo, section)], every definition in link order
    kinds = {}     # global name -> set of its definitions' types (COMMON for a common symbol)
    nodes = {}     # (lo, section) -> [(offset, reloc type, target (lo, section) or None, name)]
    code = {}      # (lo, section) -> defined symbol names, for executable sections
    lcommons = set()  # names a loader object requests as common
    for lo in los:
        path = os.path.join(obj, lo)
        check_object(path)
        secs = sections(path)
        tab = symtab(path)
        for s in tab.values():
            if not s["name"] or s["type"] in ("SECTION", "FILE") or s["bind"] == "LOCAL":
                pass
            elif s["ndx"] == "COM":
                kinds.setdefault(s["name"], set()).add("COMMON")
                if lo in LOADER:
                    lcommons.add(s["name"])
            elif s["ndx"] not in ("UND", "ABS") and s["ndx"] in secs:
                defs.setdefault(s["name"], []).append((lo, secs[s["ndx"]][0]))
                kinds.setdefault(s["name"], set()).add(s["type"])
            if s["ndx"] in secs and "X" in secs[s["ndx"]][1] and s["name"] and s["type"] != "SECTION":
                code.setdefault((lo, secs[s["ndx"]][0]), set()).add(s["name"])
        for table, off, t, idx, _ in relocations(path):
            s = tab.get(idx)
            if s is None:
                continue
            here = s["ndx"] in secs and (s["bind"] == "LOCAL" or s["type"] == "SECTION")
            tgt = (lo, secs[s["ndx"]][0]) if here else None
            nodes.setdefault((lo, reloc_target_section(table)), []).append((off, t, tgt, s["name"]))
    roots = sorted({(lo, sec) for (lo, sec) in list(nodes) + list(code) if lo in LOADER})
    seen, todo, fslots, dslots = set(roots), list(roots), set(), set()
    while todo:
        lo, sec = todo.pop()
        for off, t, tgt, n in nodes.get((lo, sec), []):
            if tgt is not None:
                targets = [tgt]
            else:
                if n in listed:
                    data = kinds.get(n) and kinds[n] <= {"OBJECT", "COMMON"}
                    (dslots if data else fslots).add((n, lo, sec, off, t))
                targets = defs.get(n, [])        # none: the linker's, or no object defines it
            for x in targets:
                if x not in seen:
                    seen.add(x)
                    todo.append(x)
    fns = sorted(f"{lo}:{s}" for (lo, sec) in seen for s in code.get((lo, sec), ()))
    fmt = lambda xs: [dict(name=n, object=lo, section=sec, offset=off, reloc=t) for (n, lo, sec, off, t) in sorted(xs)]
    ldefs = {n for n, ds in defs.items() if any(lo in LOADER for lo, _ in ds)} | lcommons
    lrefs = {n for (lo, _), rs in nodes.items() if lo in LOADER for _, _, tgt, n in rs if tgt is None and n}
    ldata = sorted(n for n in lrefs - ldefs
                   if kinds.get(n) and kinds[n] <= {"OBJECT", "COMMON"})
    return dict(functions=fns, function_count=len(fns), function_slots=fmt(fslots), data_slots=fmt(dslots),
                data_symbols=sorted({x[0] for x in dslots}), loader_data_objects=ldata)


def source_dir(build):
    """musl's `srcdir` (`config.mak`, relative to the build directory), else
    the build directory (an in-tree build)."""
    p = os.path.join(build, "config.mak")
    if os.path.isfile(p):
        for line in read_text(p).splitlines():
            m = re.match(r"srcdir\s*=\s*(\S+)\s*$", line)
            if m:
                return os.path.normpath(os.path.join(build, m.group(1)))
    return build


def source_kind(src, rel):
    """`assembly`, `c` or `unknown`: the source of the object `obj/REL`."""
    base = os.path.join(src, os.path.splitext(rel)[0])
    if any(os.path.isfile(base + e) for e in (".s", ".S")):
        return "assembly"
    return "c" if os.path.isfile(base + ".c") else "unknown"


def unit_path(rel):
    """The source path of the object `obj/REL` without its extension and
    its architecture directory."""
    parts = os.path.splitext(rel)[0].split("/")
    if len(parts) >= 2 and parts[-2] == "x86_64":
        del parts[-2]
    return "/".join(parts)


def planned_foreign_units(path):
    """`Q7_GCC_UNITS` and the unit paths of a route's record (`--planned-foreign
    FILE`: one source path per line, as `unit_path` writes them; `#` starts a
    comment)."""
    units = set(Q7_GCC_UNITS)
    if path is not None:
        for line in read_text(path).splitlines():
            line = line.split("#", 1)[0].strip()
            if line:
                units.add(unit_path(line))
    return units


def build_cc(build):
    """The compiler command `config.mak` records (`CC`, with its arguments,
    as musl's configure writes it), else `gcc`."""
    p = os.path.join(build, "config.mak")
    if os.path.isfile(p):
        for line in read_text(p).splitlines():
            m = re.match(r"CC\s*=\s*(.*\S)\s*$", line)
            if m:
                try:
                    cmd = shlex.split(m.group(1))
                except ValueError as e:
                    raise InputError(f"{p}: CC is not a command: {e}")
                if cmd:
                    return cmd
    return ["gcc"]


def gcc_crt_objects(build):
    """GCC's startup objects, as the build's compiler command locates them,
    run in the build directory (musl's make runs it there): a relative
    answer is relative to it, and the bare name is no answer."""
    cc, out = build_cc(build), []
    for name in GCC_CRT:
        try:
            r = subprocess.run(cc + [f"-print-file-name={name}"], capture_output=True, text=True, env=ENV, cwd=build)
        except OSError as e:
            raise InputError(f"{' '.join(cc)} -print-file-name={name}: {e.strerror}")
        path = r.stdout.strip()
        full = os.path.normpath(os.path.join(build, path)) if path and path != name else None
        if r.returncode != 0 or full is None or not os.path.isfile(full):
            raise InputError(f"{' '.join(cc)} -print-file-name={name} found no {name} ({path or 'no output'})")
        out.append(full)
    return out


def crt_objects(build):
    d = os.path.join(build, "obj", "crt")
    found = []

    def fail(e):
        raise InputError(f"reading {e.filename}: {e.strerror}")
    for root, _, fs in os.walk(d, onerror=lambda e: None if e.filename == d and not os.path.exists(d) else fail(e)):
        found += [os.path.relpath(os.path.join(root, f), os.path.join(build, "obj")) for f in fs if f.endswith(".o")]
    return sorted(found)


def archive_members(map_path, build):
    """The archive members the link selected, as (archive, member), from the
    map's archive records (`ARCHIVE(MEMBER)` in column 0); an archive path is
    relative to the build directory. Every `LOAD` input of the map must be a
    `.lo` object or an archive, so that the scan sees each selected input."""
    out = []
    for line in read_text(map_path).splitlines():
        m = re.match(r"LOAD (.+?)\s*$", line)
        if m and not (m.group(1).endswith(".lo") or m.group(1).endswith(".a")):
            raise InputError(f"the map loads {m.group(1)}, neither a .lo object nor an archive: the scan cannot see it")
        m = re.match(r"(\S.*?)\(([^()]+)\)(?:\s|$)", line)
        if m and m.group(1).endswith(".a"):
            x = (os.path.normpath(os.path.join(build, m.group(1))), m.group(2))
            if x not in out:
                out.append(x)
    return out


def lean_cc_checked(path, leancc):
    """Whether `lean-cc` is shown to have compiled the object at PATH: it has
    a unit record note and `LEANCC --check-ast-record` accepts the record
    beside it (fail-closed: no `lean-cc`, no note or no record is no)."""
    rec = path + ".vcc-ast-record"
    if leancc is None or not os.path.isfile(rec) or ".note.vcc.unit" not in {n for n, _ in sections(path).values()}:
        return False
    try:
        r = subprocess.run([leancc, f"--check-ast-record={rec}", path], capture_output=True, env=ENV)
    except OSError as e:
        raise InputError(f"{leancc}: {e.strerror}")
    return r.returncode == 0


def loader_data_exports(libc, names):
    """The split of the loader data objects by the image: for each name,
    the dynamic symbols of `libc.so` that are defined, not hidden or
    internal, and whose address lies in the name's definition (its entry in
    the image's full symbol table), so an alias such as `environ` counts.
    Returns (hidden, exported): the names with no such dynamic symbol, and
    for the others `dict(name, exported_as)`."""
    full = {}
    for x in symbols(libc):
        if x["name"] in names and x["ndx"] not in ("UND", "ABS", "COM") and x["type"] == "OBJECT":
            full.setdefault(x["name"], []).append(x)
    missing = sorted(set(names) - set(full))
    if missing:
        raise InputError(f"{libc}: its symbol table defines no object {', '.join(missing)} (a stripped image?)")
    dyn = [x for x in symbols(libc, dyn=True)
           if x["ndx"] != "UND" and x["name"] and x["vis"] not in ("HIDDEN", "INTERNAL")]
    hidden, exported = [], []
    for n in sorted(names):
        spans = [(x["value"], x["value"] + max(x["size"], 1)) for x in full[n]]
        als = sorted({x["name"] for x in dyn if any(lo <= x["value"] < hi for lo, hi in spans)})
        if als:
            exported.append(dict(name=n, exported_as=als))
        else:
            hidden.append(n)
    return hidden, exported


def object_hits(path, names):
    check_object(path)
    return sorted({s["name"] for s in symbols(path)
                   if s["name"] in names and s["bind"] != "LOCAL" and s["type"] not in ("SECTION", "FILE")})


def loader_data_refs(build, los, names, members, leancc=None, planned_units=frozenset(Q7_GCC_UNITS)):
    """The inputs outside the loader (the link's `.lo` objects and selected
    archive members), musl's startup objects and GCC's whose symbol tables
    name a loader data object through a non-local symbol; those of them that
    `lean-cc` is not shown to have compiled (the evidence, fail-closed); and
    those the design plans as foreign (the planned split)."""
    src, crt, refs = source_dir(build), crt_objects(build), []
    for rel in [lo for lo in los if lo not in LOADER] + crt:
        path = os.path.join(build, "obj", rel)
        hit = object_hits(path, names)
        if hit:
            kind = "crt" if rel in crt else source_kind(src, rel)
            if kind == "c" and unit_path(rel) in planned_units:
                kind = "gcc-c"
            refs.append(dict(object=rel, source=kind, names=hit, lean_cc_checked=lean_cc_checked(path, leancc)))
    for path in gcc_crt_objects(build):
        hit = object_hits(path, names)
        if hit:
            refs.append(dict(object=path, source="gcc-crt", names=hit, lean_cc_checked=False))
    if members:
        tmp = tempfile.mkdtemp(prefix="musl-shared-inventory-", dir=os.environ.get("TMPDIR") or "/var/tmp")
        try:
            for i, (ar, member) in enumerate(members):
                out = os.path.join(tmp, f"{i}.o")
                r = subprocess.run(["ar", "p", ar, member], capture_output=True, env=ENV)
                if r.returncode != 0 or not r.stdout:
                    raise InputError(f"ar p {ar} {member}: {r.stderr.decode(errors='replace').strip() or 'no member'}")
                with open(out, "wb") as f:
                    f.write(r.stdout)
                hit = object_hits(out, names)
                if hit:
                    refs.append(dict(object=f"{ar}({member})", source="archive", names=hit, lean_cc_checked=False))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    return refs, [e for e in refs if not e["lean_cc_checked"]], [e for e in refs if e["source"] != "c"]


def parse_args(argv):
    args, opts = [], {}
    it = iter(argv)
    for a in it:
        if a in opts:
            return None
        if a in ("--map", "--libc", "--lean-cc", "--planned-foreign"):
            v = next(it, None)
            if v is None or v.startswith("--"):
                return None
            opts[a] = v
        elif a in ("--no-libc", "--require-checked"):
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
        for p in [dlist] + [opts[k] for k in ("--map", "--libc", "--lean-cc", "--planned-foreign") if k in opts]:
            if not os.path.isfile(p):
                raise InputError(f"no file {p}")
        if "--map" in opts:
            los, src = map_objects(opts["--map"], build), "map"
            absent = [lo for lo in los if not os.path.isfile(os.path.join(build, "obj", lo))]
            if absent:
                raise InputError(f"the map's input {os.path.join(build, 'obj', absent[0])} does not exist")
        else:
            los, src = census(build), "directory"
        listed = listed_names(dlist)
        missing = [lo for lo in LOADER if lo not in los]
        if missing:
            raise InputError("no loader object " + ", ".join(missing) + " under " + os.path.join(build, "obj"))
        rep = dict(objects=len(los), objects_from=src, object_paths=list(los),
                   loader_objects=sorted(lo for lo in los if lo in LOADER), listed=sorted(listed))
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
        if "libc_so" in rep:
            hid, exp = loader_data_exports(libc, rep["pre_handoff"]["loader_data_objects"])
            rep["pre_handoff"]["loader_data_objects_hidden"] = hid
            rep["pre_handoff"]["loader_data_objects_exported"] = exp
        members = archive_members(opts["--map"], build) if "--map" in opts else []
        refs, foreign, planned = loader_data_refs(build, los, set(rep["pre_handoff"]["loader_data_objects"]),
                                                  members, opts.get("--lean-cc"),
                                                  planned_foreign_units(opts.get("--planned-foreign")))
        rep["pre_handoff"]["loader_data_archive_members"] = [f"{a}({m})" for a, m in members]
        rep["pre_handoff"]["loader_data_inputs_complete"] = "--map" in opts
        rep["pre_handoff"]["loader_data_refs"] = refs
        rep["pre_handoff"]["loader_data_foreign_refs"] = foreign
        rep["pre_handoff"]["loader_data_refs_planned_split"] = planned
    except (InputError, OSError) as e:
        print(f"musl-shared-inventory: {e}", file=sys.stderr)
        return 2
    json.dump(rep, sys.stdout, indent=1, sort_keys=True)
    print()
    slots = rep["pre_handoff"]["function_slots"]
    for s in slots:
        print(f"musl-shared-inventory: the pre-handoff closure references the listed name {s['name']}, "
              f"which the link does not define as an object only ({s['object']}, {s['section']}+{s['offset']:#x}, "
              f"{s['reloc']})", file=sys.stderr)
    planned = rep["pre_handoff"]["loader_data_refs_planned_split"]
    for e in planned:
        print(f"musl-shared-inventory: the object {e['object']}, planned foreign ({e['source']}), names the loader "
              f"data object{'s' if len(e['names']) > 1 else ''} {', '.join(e['names'])}", file=sys.stderr)
    foreign = rep["pre_handoff"]["loader_data_foreign_refs"] if "--require-checked" in opts else []
    partial = "--require-checked" in opts and not rep["pre_handoff"]["loader_data_inputs_complete"]
    if partial:
        print("musl-shared-inventory: without --map the link's selected archive members are not enumerated, "
              "so loader_data_foreign_refs is not evidence", file=sys.stderr)
    for e in foreign:
        print(f"musl-shared-inventory: the object {e['object']}, which lean-cc is not shown to have compiled, "
              f"names the loader data object{'s' if len(e['names']) > 1 else ''} {', '.join(e['names'])}",
              file=sys.stderr)
    return 1 if slots or planned or foreign or partial else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
