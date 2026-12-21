# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theoremunits.py: the generated program modules of the
sample theorems of programs.toml rows built from several units, from a
fetched record's sources, or both (docs/design/TRACKER-THEOREMS.md
section 3.6; theorem-ast.py's third kind of row).

A row of this kind lists its units' modules in theorems.toml's `ast`, in
link order: the row's programs.toml `srcs` (relative to its `root`, under
the record's cache directory), then its `repo_srcs`; every module is under
`TrackerTheorems/Generated/` (is_generated is the classification
theorem-ast.py, theorem-proofs.py and generate.py share). Each unit is
compiled as collect.py compiles it (`Program.compile_cmd`: the row's
include directories, then its defines, at -O1, `-x c`), with an AST
record (`-fvcc-ast-record`), from the repository's root, every path
spelled relative to it, a fetched record's files under
`.cache/bench/RECORD`, which must lead to the configured cache
(`$BENCH_CACHE`, as collect.py resolves it; cache_spelling), and the
record verified by bench/fetch.sh --verify-only first (verify_record): so
the unit document, which names the source files as the preprocessor was
given them, holds no path of this host but the system headers'. A
generation step (`gen`, `gen_srcs`) is not supported yet (Unsupported).

Third-party code is not committed (PLAN.md's ground rules), and a unit's
AST reproduces its source and the headers it includes, so these modules
are written into `TrackerTheorems/Generated/`, which git ignores, and a
file there is replaced only by its own row's module (owned). What
the page and the replay need is committed instead, in the manifest
`TrackerTheorems/Generated.toml`: one `[[unit]]` table per unit of each
such row, with the row's program, the unit's position, its module and
namespace, its source and the source's SHA-256, the command, the unit
document's SHA-256, the files its preprocessing read (the record's
`source.reads`) with their SHA-256s, and the system headers its
declarations come from (`intakeInputs.systemFiles`) with theirs. A read
file is named as the record names it (relative to the repository's root,
or an absolute system path under `/usr`), but for the frontend's own
header cache, `<cfrontend-include>/NAME` (its directory depends on the
host's `$XDG_CACHE_HOME` or `$HOME`). The compile and the record's
reading are collect.py's own (`Program.fixed_compile_cmd`,
`recording_compile`, `unit_record`, which also requires the record's
C17 profile and -O1 level), so the evidence collect.py records for the
page is compared with the manifest field for field.

Beside them, one `[[program]]` table per such row records what else the
page compares (requirement 3): the row's build mode (`link`, `run`), its
defines (`defs`), its arguments (`args_given`, whether the row has
`args` at all, and `args`), its link arguments (`libs`) and its stdin
file's SHA-256 (`stdin_sha256`, empty for none). parse_manifest, the one
reader, validates every field's type and every digest line's form.
"""
import hashlib
import json
import os
import re
import shlex
import subprocess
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


class Unsupported(UnitsError):
    """A row of a kind the replay does not take yet (a generation step):
    refused, as a FAIL of that row (theorem-ast.py)."""


class Missing(Exception):
    """A prerequisite of the row is absent on this host: a fetched record
    (absent from the configured cache) or the replay host's system
    headers. SKIP, but on the merge gate's host (--gate) a FAIL reported
    as a missing prerequisite."""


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


def is_generated(row, p):
    """Whether the theorems.toml row `row` (theoremrows'), of the
    programs.toml row `p` (None if it has none), has generated program
    modules: the one classification theorem-ast.py (replay),
    theorem-proofs.py and generate.py (attachment) share. Its modules are
    then all under GENERATED (plan), and a committed row's none."""
    return (p is not None and is_units_row(p)) or len(row["asts"]) != 1


def collect_module():
    return load_module("tracker_collect", os.path.join(HERE, "collect.py"))


def bench_cache():
    """The fetched records' cache, resolved as collect.py and
    bench/fetch.sh resolve it: `$BENCH_CACHE`, or the repository's
    `.cache/bench`."""
    return os.path.realpath(os.environ.get("BENCH_CACHE") or os.path.join(REPO, CACHE_REL))


def cache_spelling(arrange):
    """None if the repository's `.cache/bench`, the fixed spelling a
    fetched unit is compiled through, leads to the configured cache
    (bench_cache); with ARRANGE, a missing `.cache/bench` is made a link to
    it. Else Missing (no link, or no cache) or UnitsError (a
    `.cache/bench` that leads elsewhere), raised."""
    fixed, cache = os.path.join(REPO, CACHE_REL), bench_cache()
    if not os.path.isdir(cache):
        raise Missing(f"the bench cache {cache} does not exist (fetch the record with bench/fetch.sh)")
    if os.path.lexists(fixed):
        if os.path.realpath(fixed) != cache:
            raise UnitsError(f"{CACHE_REL} leads to {os.path.realpath(fixed)}, not to $BENCH_CACHE ({cache})")
        return None
    if not arrange:
        raise Missing(f"{CACHE_REL} does not lead to $BENCH_CACHE ({cache}); theorem-ast.py without --check"
                      " links it")
    os.makedirs(os.path.dirname(fixed), exist_ok=True)
    os.symlink(cache, fixed)
    return None


_verified = {}


def verify_record(record):
    """None if the fetched record RECORD is in the configured cache and
    bench/fetch.sh --verify-only accepts it (its digests), as collect.py
    verifies the records it reads; Missing if it is not in the cache;
    UnitsError if it is there and does not verify. Once per record."""
    if record not in _verified:
        if not os.path.isdir(os.path.join(bench_cache(), record)):
            _verified[record] = Missing(f"the record {record} is not fetched into {bench_cache()}"
                                        f" (bench/fetch.sh {record})")
        else:
            r = subprocess.run(["bash", os.path.join(REPO, "bench", "fetch.sh"), "--verify-only", "--", record],
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                               env=dict(os.environ, BENCH_CACHE=bench_cache()))
            _verified[record] = (None if r.returncode == 0 else
                                 UnitsError(f"the record {record} does not verify (bench/fetch.sh --verify-only):"
                                            f" {' '.join(r.stdout.split())[-300:]}"))
    if _verified[record] is not None:
        raise _verified[record]


def plan(row, p):
    """The row's units: a list of dicts with `src` (relative to the
    repository), `module` (the theorems.toml `ast` entry, under GENERATED),
    `namespace` (the row's namespace and the module's file name), `argv`
    (the compile's arguments after the compiler, collect.py's
    `Program.fixed_compile_cmd`, with `OBJ` for the object) and `fetched`
    (whether the source is the fetched record's, not this repository's),
    and the row's `[[program]]` table (`program`). The fixed spelling of a
    fetched record's file is `.cache/bench/RECORD/...` (cache_spelling
    checks that it leads to the configured cache). UnitsError for a row
    this kind does not take; Unsupported for a generation step."""
    if p.get("gen") or p.get("gen_srcs"):
        raise Unsupported(f"{row['program']}: a generation step (gen, gen_srcs) is not supported for a theorem's"
                          " program yet: its units cannot be replayed (docs/design/TRACKER-THEOREMS.md section 3.6)")
    br = load_module("bench_run", os.path.join(REPO, "bench", "run.py"))
    co = collect_module()
    try:
        prog = co.Program(p, br, os.path.join(REPO, CACHE_REL))
    except SystemExit as e:  # collect.py's refusal of a malformed row
        raise UnitsError(str(e)) from e
    if prog.run and not prog.link:
        raise UnitsError(f"{row['program']}: run = true without link = true: collect.py never launches it")
    asts = row["asts"]
    if len(asts) != len(prog.srcs):
        raise UnitsError(f"{row['program']}: ast names {len(asts)} modules, and the program has {len(prog.srcs)}"
                         f" units ({', '.join(os.path.relpath(s, REPO) for s in prog.srcs)})")
    third_party = p.get("record") != "repo"
    n_fetched = len(p.get("srcs", [])) if third_party else 0
    out = []
    for k, (src, mod) in enumerate(zip(prog.srcs, asts)):
        cmd = prog.fixed_compile_cmd("CC", LEVEL, src, "OBJ")
        if cmd is None:
            raise UnitsError(f"{row['program']}: {os.path.relpath(src, REPO)} has no path relative to the"
                             " repository's root (collect.py's fixed_path)")
        # Every generated module, of a fetched record's unit or not, is
        # written under GENERATED only: never over a committed module.
        if not mod.startswith(GENERATED):
            raise UnitsError(f"{row['program']}: {mod}: a generated program module is written under {GENERATED}"
                             " (third-party code is not committed, and no committed module is overwritten)")
        stem = os.path.splitext(os.path.basename(mod))[0]
        if not LEAN_IDENT.fullmatch(stem):
            raise UnitsError(f"{row['program']}: {mod}: its file name is no Lean identifier")
        out.append(dict(src=cmd[-3], module=mod, namespace=f"{row['namespace']}.{stem}", argv=cmd[1:],
                        fetched=k < n_fetched))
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


def command_of(u):
    """The unit's command as the manifest records it: lean-cc and the
    planned arguments, without the object."""
    return shlex.join(["lean-cc", *u["argv"][:-2]])


def source_digest(u):
    """The SHA-256 of the unit's source now. Missing when a fetched
    record's source is absent; RuntimeError (a FAIL) when a source of this
    repository is: a mistyped path, or a deleted driver, is no missing
    prerequisite."""
    src = os.path.join(REPO, u["src"])
    if not os.path.isfile(src):
        if u["fetched"]:
            raise Missing(f"{u['src']} is absent (fetch its record with bench/fetch.sh into {CACHE_REL})")
        raise RuntimeError(f"{u['src']}, a source of this repository, is absent")
    return sha256_file(src)


def _record(u, lean_cc, co):
    """One recording compile of the unit as planned: its evidence
    (collect.py's unit_record, with `digests`) and document."""
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        # The object is the planned argv's last operand (`-o OBJ`), by position.
        argv = u["argv"][:-1] + [os.path.join(d, "unit.o")]
        rc, out, j, obj = co.recording_compile(lean_cc, argv, d)
        wrote = os.path.isfile(obj)
    if rc != 0:
        raise RuntimeError(f"lean-cc failed on {u['src']} (exit status {rc}):\n{out}")
    if co.failure_in(co.join_refusals(co.lines_of(out), u["src"])):
        raise RuntimeError(f"lean-cc failed on {u['src']} (a bug line or panic, exit status 0):\n{out}")
    if not wrote:
        # A compile that exits 0 and writes no object has not compiled
        # (collect.py counts it an error): its record is no unit's.
        raise RuntimeError(f"{u['src']}: lean-cc exited 0 but wrote no object:\n{out}")
    if j is None:
        raise RuntimeError(f"{u['src']}: lean-cc wrote no AST record")
    try:
        ev = co.unit_record(j, u["src"])
    except ValueError as e:
        raise RuntimeError(f"{u['src']}: {e}") from e
    return ev, j["unit"]["document"]


def elaborate(u, lean_cc):
    """The unit's entry of the manifest and its document, compiling it as
    planned (collect.py's recording_compile and unit_record) twice: a
    discovery compile learns the files the preprocessing reads, and the
    second, bracketed by samples of those files and of the source, must
    give the same document, reads and digests (a file replaced after the
    preprocessor read it and before its digest was taken is seen at one
    of the samples, or changes the second compile's evidence). Missing or
    RuntimeError when its source is absent (source_digest); RuntimeError
    (a FAIL) for a source of this repository that includes a fetched
    record's file (collect.py's fetched_header, the refusal of this
    revision)."""
    co = collect_module()
    src_sha = source_digest(u)
    first, _ = _record(u, lean_cc, co)
    if not u["fetched"] and co.fetched_header(u["src"], first["reads"]):
        raise RuntimeError(f"{u['src']}: {co.FETCHED_HEADER}")
    before = {q: co.file_sha256(q) for q in first["digests"]}
    ev, doc = _record(u, lean_cc, co)
    after = {q: co.file_sha256(q) for q in first["digests"]}
    if (source_digest(u) != src_sha or before != first["digests"] or after != first["digests"]
            or {k: ev[k] for k in ("document_sha256", "reads", "headers", "digests")}
            != {k: first[k] for k in ("document_sha256", "reads", "headers", "digests")}):
        raise RuntimeError(f"{u['src']} or a file it reads changed while lean-cc compiled it; run again")
    entry = dict(module=u["module"], namespace=u["namespace"], source=u["src"], source_sha256=src_sha,
                 command=command_of(u), document_sha256=ev["document_sha256"], reads=ev["reads"],
                 headers=ev["headers"])
    return entry, doc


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
            out.extend(f"  {json.dumps(x, ensure_ascii=False)}," for x in v)
            out.append("]")
        else:
            # Characters as themselves (a supplementary-plane one is no
            # surrogate pair, which tomlsubset reads as two characters).
            out.append(f"{k} = {json.dumps(v, ensure_ascii=False)}")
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


SHA = re.compile(r"[0-9a-f]{64}")
DIGEST_LINE = re.compile(r"([0-9a-f]{64})  (\S.*)")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")
LEAN_FILE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*\.lean")


def _strs(v):
    return isinstance(v, list) and all(isinstance(x, str) for x in v)


def _digest_lines(v):
    """Whether V is a list of "SHA-256  NAME" lines, sorted by name, each
    name once (collect.py's unit_record writes them so)."""
    if not _strs(v):
        return False
    ms = [DIGEST_LINE.fullmatch(x) for x in v]
    if not all(ms):
        return False
    names = [m.group(2) for m in ms]
    return names == sorted(set(names))


def _unit_ok(e):
    """Why the manifest's `[[unit]]` table E is malformed, or None."""
    if set(e) != set(KEYS):
        return f"a unit has exactly the keys {list(KEYS)}"
    for k in ("program", "module", "namespace", "source", "command"):
        if not isinstance(e[k], str) or not e[k]:
            return f"a unit's {k} is a non-empty string"
    # A Boolean is an integer to Python: refused as an index.
    if type(e["index"]) is not int or e["index"] < 0:
        return "a unit's index is a natural number"
    if not (LEAN_FILE.fullmatch(e["module"]) and e["module"].startswith(GENERATED)):
        return f"a unit's module is a .lean path under {GENERATED}"
    if not LEAN_NAME.fullmatch(e["namespace"]):
        return "a unit's namespace is a Lean name"
    src = e["source"]
    if os.path.isabs(src) or os.path.normpath(src) != src or src.split("/")[0] == "..":
        return "a unit's source is a normalised path relative to the repository's root"
    for k in ("source_sha256", "document_sha256"):
        if not (isinstance(e[k], str) and SHA.fullmatch(e[k])):
            return f"a unit's {k} is a SHA-256 in lower-case hexadecimal"
    for k in ("reads", "headers"):
        if not _digest_lines(e[k]):
            return f"a unit's {k} are \"SHA-256  NAME\" lines, sorted by name, each name once"
    return None


def _program_ok(e):
    """Why the manifest's `[[program]]` table E is malformed, or None."""
    if set(e) != set(PROGRAM_KEYS):
        return f"a program has exactly the keys {list(PROGRAM_KEYS)}"
    if not isinstance(e["program"], str) or not e["program"]:
        return "a program's program is a non-empty string"
    for k in ("link", "run", "args_given"):
        if not isinstance(e[k], bool):
            return f"a program's {k} is true or false"
    for k in ("defs", "args", "libs"):
        if not _strs(e[k]):
            return f"a program's {k} is a list of strings"
    if not e["args_given"] and e["args"]:
        return "a program without args (args_given = false) has args = []"
    if not (isinstance(e["stdin_sha256"], str) and (e["stdin_sha256"] == "" or SHA.fullmatch(e["stdin_sha256"]))):
        return "a program's stdin_sha256 is a SHA-256, or empty for no stdin"
    return None


def parse_manifest(tomlsubset, text):
    """The manifest TEXT's (programs, units), validated once for every
    reader (theorem-ast.py, generate.py): its tables' shapes and field
    types (_program_ok, _unit_ok), one `[[program]]` table per program,
    each with units indexed 0, 1, ... in order, and no unit without its
    program's table. UnitsError, or tomlsubset's ValueError, if not."""
    doc = tomlsubset.loads(text)
    if set(doc) - {"unit", "program"}:
        raise UnitsError(f"{MANIFEST}: holds [[program]] and [[unit]] tables only")
    units, programs = doc.get("unit", []), doc.get("program", [])
    if not (isinstance(units, list) and isinstance(programs, list)
            and all(isinstance(e, dict) for e in units + programs)):
        raise UnitsError(f"{MANIFEST}: holds [[program]] and [[unit]] tables only")
    for e in programs:
        why = _program_ok(e)
        if why:
            raise UnitsError(f"{MANIFEST}: {why}")
    for e in units:
        why = _unit_ok(e)
        if why:
            raise UnitsError(f"{MANIFEST}: {why}")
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


def read_manifest(tomlsubset, path=None):
    """The manifest's (programs, units, text), read once (parse_manifest of
    the bytes read, whose text a reader compares with a revision's), or
    ([], [], None) if it does not exist."""
    path = path or os.path.join(REPO, MANIFEST)
    try:
        with open(path, "rb") as f:
            raw = f.read()
    except FileNotFoundError:
        return [], [], None
    text = raw.decode("utf-8")
    programs, units = parse_manifest(tomlsubset, text)
    return programs, units, text


def dependencies(entry):
    """The unit's recorded dependencies, [(kind, sha256, name)], from its
    read files and its system headers: "host" (an absolute path, the
    replay host's), "cache" (a fetched record's file, `.cache/bench/...`),
    "frontend" (`<cfrontend-include>/`, which comes with lean-cc and is
    compared through the compile) or "repo" (a file of this repository,
    by its path relative to the repository's root)."""
    out = []
    for line in entry["reads"] + entry["headers"]:
        sha, name = line.split("  ", 1)
        kind = ("frontend" if name.startswith("<cfrontend-include>/") else "host" if os.path.isabs(name)
                else "cache" if name.startswith(CACHE_REL + "/") else "repo")
        out.append((kind, sha, name))
    return out


def changed(entry, kinds):
    """The dependencies of `entry` of the given kinds whose digest here
    differs (or which are absent), names resolved from the repository's
    root, sorted."""
    out = set()
    for kind, sha, name in dependencies(entry):
        if kind in kinds:
            try:
                ok = sha256_file(os.path.join(REPO, name)) == sha
            except OSError:
                ok = False
            if not ok:
                out.add(name)
    return sorted(out)


def headers_here(entry):
    """The host files of `entry` (absolute paths in its read files and its
    system headers, macro-only headers included) whose digest on this host
    differs: whether the host can replay it."""
    return changed(entry, ("host",))


def owned_by(path, program, namespace):
    """Whether the file PATH is a generated module of the row PROGRAM's
    unit NAMESPACE (module_text's title line and namespace), so a replay
    of that row may remove it."""
    if not os.path.isfile(path) or os.path.islink(path):
        return False
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError):
        return False
    title = re.compile(rf"^# {re.escape(program)}, unit \d+ of \d+: the program \(generated; do not edit; not"
                       r" committed\)$", re.M)
    return bool(title.search(text)) and f"\nnamespace {namespace}\n" in text and \
        f"\nend {namespace}\n" in text


def row_modules(row):
    """The Lean modules of a generated row's own closure, for its build,
    probes and audit: its generated units' modules and every tracked
    `.lean` module in its statement file's directory (the statements,
    world, model, math and proofs)."""
    mods = [m[: -len(".lean")].replace("/", ".") for m in row["asts"]]
    d = os.path.dirname(row["file"])
    try:
        names = sorted(n for n in os.listdir(os.path.join(REPO, d)) if n.endswith(".lean"))
    except OSError:
        names = []
    return mods + [f"{d}/{n}"[: -len(".lean")].replace("/", ".") for n in names]


# The parts of a generated module a regeneration of its row may change:
# its digests, its source and command, its position and the document.
_VARIES = [(re.compile(r"[0-9a-f]{64}"), "SHA"), (re.compile(r"^  ast_document% .*$", re.M), "  DOC"),
           (re.compile(r"^    lean-cc .*$", re.M), "    COMMAND"),
           (re.compile(r"^Written by `scripts/tracker/theorem-ast.py` from `.*`$", re.M), "Written from SRC"),
           (re.compile(r"^# (.*), unit \d+ of \d+: ", re.M), r"# \1, unit K of N: ")]


def module_shape(text):
    """TEXT with every part a regeneration may change blanked: a file
    whose shape is a new module's is that row's generated module (its
    program and namespace), and may be replaced."""
    for rx, rep in _VARIES:
        text = rx.sub(rep, text)
    return text


def owned(path, text):
    """Whether the file PATH may be replaced by the generated module TEXT:
    it does not exist, or it is the same row's generated module
    (module_shape), not a hand-written file."""
    if not os.path.lexists(path):
        return True
    if not os.path.isfile(path) or os.path.islink(path):
        return False
    try:
        with open(path, encoding="utf-8") as f:
            cur = f.read()
    except (OSError, UnicodeDecodeError):
        return False
    return module_shape(cur) == module_shape(text)
