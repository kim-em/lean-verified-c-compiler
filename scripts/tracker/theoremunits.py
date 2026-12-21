# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theoremunits.py: the generated program modules of the
sample theorems of programs.toml rows built from several units, from a
fetched record's sources, or both (docs/design/TRACKER-THEOREMS.md
section 3.6; theorem-ast.py's third kind of row).

A row of this kind lists its units' modules in theorems.toml's `ast`, in
link order: the row's programs.toml `srcs` (relative to its `root`, under
the record's cache directory), then its `repo_srcs`. Each unit is compiled
as collect.py compiles it (`Program.compile_cmd`: the row's include
directories, then its defines, at -O1, `-x c`), with an AST record
(`-fvcc-ast-record`), from the repository's root, every path spelled
relative to it, a fetched record's files under `.cache/bench/RECORD` (the
default `$BENCH_CACHE`, or a link to it there): so the unit document,
which names the source files as the preprocessor was given them, holds
no path of this host but the system headers'.

Third-party code is not committed (PLAN.md's ground rules), and a unit's
AST reproduces its source and the headers it includes, so these modules
are written into `TrackerTheorems/Generated/`, which git ignores. What
the page and the replay need is committed instead, in the manifest
`TrackerTheorems/Generated.toml`: one `[[unit]]` table per unit of each
such row, with the row's program, the unit's position, its module and
namespace, its source and the source's SHA-256, the command, the unit
document's SHA-256, the files its preprocessing read (the record's
`source.reads`) with their SHA-256s, and the system headers its
declarations come from (`intakeInputs.systemFiles`) with theirs. A read
file is named as the record names it (relative to the repository's root,
or an absolute system path), but for the frontend's own header cache,
`<cfrontend-include>/NAME` (its directory depends on the host's
`$XDG_CACHE_HOME` or `$HOME`). The compile and the record's reading are
collect.py's own (`Program.fixed_compile_cmd`, `recording_compile`,
`unit_record`), so the evidence collect.py records for the page is
compared with the manifest field for field.

Beside them, one `[[program]]` table per such row records what else the
page compares (requirement 3): the row's build mode (`link`, `run`), its
defines (`defs`), its arguments (`args_given`, whether the row has
`args` at all, and `args`), its link arguments (`libs`) and its stdin
file's SHA-256 (`stdin_sha256`, empty for none).
"""
import hashlib
import json
import os
import re
import shlex
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
CACHE_REL = os.path.join(".cache", "bench")
GENERATED = "TrackerTheorems/Generated/"
MANIFEST = "TrackerTheorems/Generated.toml"
LEVEL = "-O1"
LEAN_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def value_sha256(v):
    """The SHA-256 of the JSON value V, canonically written: how the page
    compares a row's defines, arguments and link arguments, as given
    (collect.py's `theorem_inputs`), with no host path published."""
    return hashlib.sha256(json.dumps(v, ensure_ascii=False, separators=(",", ":")).encode("utf-8")).hexdigest()


class UnitsError(Exception):
    """A row of this kind that is malformed (exit status 2 in theorem-ast.py)."""


class Missing(Exception):
    """A prerequisite of the row is absent on this host: a fetched record."""


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def load_module(name, path):
    import importlib.util
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def is_units_row(p):
    """Whether the programs.toml row `p` is of this kind: not a bench
    workload, and a fetched record's or of several units."""
    return "bench" not in p and (p.get("record") != "repo" or
                                 len(p.get("srcs", [])) + len(p.get("repo_srcs", [])) != 1)


def collect_module():
    return load_module("tracker_collect", os.path.join(HERE, "collect.py"))


def plan(row, p):
    """The row's units: a list of dicts with `src` (relative to the
    repository), `module` (the theorems.toml `ast` entry), `namespace`
    (the row's namespace and the module's file name) and `argv` (the
    compile's arguments after the compiler, collect.py's
    `Program.fixed_compile_cmd`, with `OBJ` for the object), and the row's
    `[[program]]` table (`program`). UnitsError for a row this kind does
    not take."""
    if p.get("gen") or p.get("gen_srcs"):
        raise UnitsError(f"{row['program']}: a generation step is not supported for a theorem's program yet")
    br = load_module("bench_run", os.path.join(REPO, "bench", "run.py"))
    co = collect_module()
    prog = co.Program(p, br, os.path.join(REPO, CACHE_REL))
    asts = row["asts"]
    if len(asts) != len(prog.srcs):
        raise UnitsError(f"{row['program']}: ast names {len(asts)} modules, and the program has {len(prog.srcs)}"
                         f" units ({', '.join(os.path.relpath(s, REPO) for s in prog.srcs)})")
    third_party = p.get("record") != "repo"
    out = []
    for src, mod in zip(prog.srcs, asts):
        cmd = prog.fixed_compile_cmd("CC", LEVEL, src, "OBJ")
        if cmd is None:
            raise UnitsError(f"{row['program']}: {os.path.relpath(src, REPO)} has no path relative to the"
                             " repository's root (collect.py's fixed_path)")
        if third_party and not mod.startswith(GENERATED):
            raise UnitsError(f"{row['program']}: {mod}: a unit of a fetched record is generated under {GENERATED}"
                             " (third-party code is not committed)")
        stem = os.path.splitext(os.path.basename(mod))[0]
        if not LEAN_IDENT.fullmatch(stem):
            raise UnitsError(f"{row['program']}: {mod}: its file name is no Lean identifier")
        out.append(dict(src=cmd[-3], module=mod, namespace=f"{row['namespace']}.{stem}", argv=cmd[1:]))
    if len({u["namespace"] for u in out}) != len(out):
        raise UnitsError(f"{row['program']}: two of its modules have one file name")
    stdin = None
    if p.get("stdin"):
        q = os.path.join(REPO, p["stdin"])
        if not os.path.isfile(q):
            raise UnitsError(f"{row['program']}: its stdin file {p['stdin']} is absent")
        stdin = sha256_file(q)
    program = dict(program=row["program"], link=prog.link, run=prog.run, defs=list(prog.defs),
                   args_given="args" in p, args=list(p.get("args", [])), libs=list(prog.libs),
                   stdin_sha256=stdin or "")
    return out, program


def shown(path):
    """A read file's name as the manifest records it (collect.py's read_name)."""
    return collect_module().read_name(path)


def elaborate(u, lean_cc):
    """The unit's entry of the manifest and its document, compiling it as
    planned (collect.py's recording_compile and unit_record). Missing when
    its source is absent (an unfetched record)."""
    src = os.path.join(REPO, u["src"])
    if not os.path.isfile(src):
        raise Missing(f"{u['src']} is absent (fetch its record with bench/fetch.sh into {CACHE_REL})")
    co = collect_module()
    src_sha = sha256_file(src)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        argv = [os.path.join(d, "unit.o") if a == "OBJ" else a for a in u["argv"]]
        rc, out, j, _ = co.recording_compile(lean_cc, argv, d)
    if rc != 0:
        raise RuntimeError(f"lean-cc failed on {u['src']} (exit status {rc}):\n{out}")
    if co.failure_in(co.join_refusals(co.lines_of(out), u["src"])):
        raise RuntimeError(f"lean-cc failed on {u['src']} (a bug line or panic, exit status 0):\n{out}")
    if j is None:
        raise RuntimeError(f"{u['src']}: lean-cc wrote no AST record")
    try:
        ev = co.unit_record(j, u["src"])
    except ValueError as e:
        raise RuntimeError(f"{u['src']}: {e}") from e
    if sha256_file(src) != src_sha:
        raise RuntimeError(f"{u['src']} changed while lean-cc compiled it; run again")
    entry = dict(module=u["module"], namespace=u["namespace"], source=u["src"], source_sha256=src_sha,
                 command=shlex.join(["lean-cc", *u["argv"][:-2]]),
                 document_sha256=ev["document_sha256"], reads=ev["reads"], headers=ev["headers"])
    return entry, j["unit"]["document"]


def module_text(entry, doc, lean_string, program, k, n):
    """The generated module of the unit (`program` the row's, unit `k` of `n`)."""
    return f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# {program}, unit {k + 1} of {n}: the program (generated; do not edit; not committed)

Written by `scripts/tracker/theorem-ast.py` from `{entry["source"]}`
(SHA-256 {entry["source_sha256"]}), by

    {entry["command"]}

run from the repository's root. `TrackerTheorems/Generated.toml` records
this unit: its document's SHA-256 ({entry["document_sha256"]}), the files
its preprocessing read and the system headers it depends on.
-/

namespace {entry["namespace"]}

-- A whole library's unit is deeper than the elaborator's default depth.
set_option maxRecDepth 1000000 in
/-- The unit lean-cc compiles (see the module documentation). -/
def program : LeanCFrontend.Ast.Program :=
  ast_document% {lean_string(doc)}

end {entry["namespace"]}
"""


KEYS = ("program", "index", "module", "namespace", "source", "source_sha256", "command", "document_sha256",
        "reads", "headers")
PROGRAM_KEYS = ("program", "link", "run", "defs", "args_given", "args", "libs", "stdin_sha256")


def _table(name, keys, e):
    out = [f"[[{name}]]"]
    for k in keys:
        v = e[k]
        if isinstance(v, list):
            out.append(f"{k} = [")
            out.extend(f"  {json.dumps(x)}," for x in v)
            out.append("]")
        else:
            out.append(f"{k} = {json.dumps(v)}")
    return out + [""]


def manifest_text(programs, entries):
    """The manifest: each row's `[[program]]` table, then its `[[unit]]`
    tables, the rows in the given order (`programs`)."""
    out = ["# Generated by scripts/tracker/theorem-ast.py: the units of the sample theorems whose",
           "# program modules are generated, not committed (scripts/tracker/theoremunits.py).", ""]
    for p in programs:
        out += _table("program", PROGRAM_KEYS, p)
        for e in entries:
            if e["program"] == p["program"]:
                out += _table("unit", KEYS, e)
    return "\n".join(out)


def read_manifest(tomlsubset, path=None):
    """The manifest's (programs, units), or ([], []) if it does not exist."""
    path = path or os.path.join(REPO, MANIFEST)
    if not os.path.exists(path):
        return [], []
    doc = tomlsubset.load(path)
    if set(doc) - {"unit", "program"}:
        raise UnitsError(f"{MANIFEST}: holds [[program]] and [[unit]] tables only")
    units, programs = doc.get("unit", []), doc.get("program", [])
    for e in units:
        if set(e) != set(KEYS):
            raise UnitsError(f"{MANIFEST}: a unit has exactly the keys {list(KEYS)}")
    for e in programs:
        if set(e) != set(PROGRAM_KEYS):
            raise UnitsError(f"{MANIFEST}: a program has exactly the keys {list(PROGRAM_KEYS)}")
    names = [e["program"] for e in programs]
    if len(set(names)) != len(names):
        raise UnitsError(f"{MANIFEST}: a program has two [[program]] tables")
    for n in names:
        idx = [e["index"] for e in units if e["program"] == n]
        if idx != list(range(len(idx))) or not idx:
            raise UnitsError(f"{MANIFEST}: {n}'s units are not indexed 0, 1, ... in order")
    if {e["program"] for e in units} - set(names):
        raise UnitsError(f"{MANIFEST}: a unit's program has no [[program]] table")
    return programs, units


def headers_here(entry):
    """The headers of `entry` whose digest on this host differs (the
    frontend's own, `<cfrontend-include>/`, come with lean-cc and are
    compared through the reads)."""
    out = []
    for line in entry["headers"]:
        sha, p = line.split("  ", 1)
        if p.startswith("<cfrontend-include>/"):
            continue
        try:
            ok = sha256_file(p) == sha
        except OSError:
            ok = False
        if not ok:
            out.append(p)
    return out
