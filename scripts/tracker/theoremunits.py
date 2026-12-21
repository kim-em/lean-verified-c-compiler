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
`$XDG_CACHE_HOME` or `$HOME`).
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
# The frontend's header cache (lean-c-frontend's `include-VERSION-HASH`
# under `$XDG_CACHE_HOME/cfrontend` or `$HOME/.cache/cfrontend`).
FRONTEND_INCLUDE = re.compile(r"^/.*/cfrontend/include-[^/]+/(.+)$")
LEAN_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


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


def plan(row, p):
    """The row's units: a list of dicts with `src` (relative to the
    repository), `module` (the theorems.toml `ast` entry), `namespace`
    (the row's namespace and the module's file name) and `argv` (the
    compile's arguments after the compiler, with `OBJ` and `REC` for the
    object and the record). UnitsError for a row this kind does not
    take."""
    if p.get("gen") or p.get("gen_srcs"):
        raise UnitsError(f"{row['program']}: a generation step is not supported for a theorem's program yet")
    br = load_module("bench_run", os.path.join(REPO, "bench", "run.py"))
    co = load_module("tracker_collect", os.path.join(HERE, "collect.py"))
    prog = co.Program(p, br, os.path.join(REPO, CACHE_REL))
    srcs = [os.path.relpath(s, REPO) for s in prog.srcs]
    prog.incs = [os.path.relpath(i, REPO) for i in prog.incs]
    asts = row["asts"]
    if len(asts) != len(srcs):
        raise UnitsError(f"{row['program']}: ast names {len(asts)} modules, and the program has {len(srcs)} units"
                         f" ({', '.join(srcs)})")
    third_party = p.get("record") != "repo"
    out = []
    for src, mod in zip(srcs, asts):
        if third_party and not mod.startswith(GENERATED):
            raise UnitsError(f"{row['program']}: {mod}: a unit of a fetched record is generated under {GENERATED}"
                             " (third-party code is not committed)")
        stem = os.path.splitext(os.path.basename(mod))[0]
        if not LEAN_IDENT.fullmatch(stem):
            raise UnitsError(f"{row['program']}: {mod}: its file name is no Lean identifier")
        argv = prog.compile_cmd("CC", LEVEL, src, "OBJ")[1:]
        out.append(dict(src=src, module=mod, namespace=f"{row['namespace']}.{stem}", argv=argv))
    if len({u["namespace"] for u in out}) != len(out):
        raise UnitsError(f"{row['program']}: two of its modules have one file name")
    return out


def shown(path):
    """A read file's name as the manifest records it."""
    m = FRONTEND_INCLUDE.match(path)
    return f"<cfrontend-include>/{m.group(1)}" if m else path


def elaborate(u, lean_cc):
    """The unit's entry of the manifest and its document, compiling it as
    planned. Missing when its source is absent (an unfetched record)."""
    src = os.path.join(REPO, u["src"])
    if not os.path.isfile(src):
        raise Missing(f"{u['src']} is absent (fetch its record with bench/fetch.sh into {CACHE_REL})")
    src_sha = sha256_file(src)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        rec = os.path.join(d, "unit.rec.json")
        argv = [os.path.join(d, "unit.o") if a == "OBJ" else a for a in u["argv"]]
        cmd = [lean_cc, *argv, "-fvcc-ast-record=" + rec]
        r = subprocess.run(cmd, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"lean-cc failed on {u['src']} (exit status {r.returncode}):\n{r.stdout}")
        co = load_module("tracker_collect", os.path.join(HERE, "collect.py"))
        if co.failure_in(co.join_refusals(co.lines_of(r.stdout), u["src"])):
            raise RuntimeError(f"lean-cc failed on {u['src']} (a bug line or panic, exit status 0):\n{r.stdout}")
        with open(rec, encoding="utf-8") as f:
            j = json.load(f)
    doc = j["unit"]["document"]
    if hashlib.sha256(doc.encode("utf-8")).hexdigest() != j["unit"]["sha256"]:
        raise RuntimeError(f"{u['src']}: the record's unit document does not have the record's digest")
    reads = j["source"]["reads"]
    if reads is None:
        raise RuntimeError(f"{u['src']}: the record does not name the files its preprocessing read")

    def digest(p):
        q = p if os.path.isabs(p) else os.path.join(REPO, p)
        if not os.path.isfile(q):
            raise RuntimeError(f"{u['src']}: the record names a file {p!r} that is no existing file")
        return sha256_file(q)
    sysf = j["intakeInputs"]["systemFiles"]
    for h in sysf:
        if not (os.path.isabs(h) and os.path.isfile(h)):
            raise RuntimeError(f"{u['src']}: the record names a system file {h!r} that is no existing absolute path")
    if sha256_file(src) != src_sha:
        raise RuntimeError(f"{u['src']} changed while lean-cc compiled it; run again")
    entry = dict(module=u["module"], namespace=u["namespace"], source=u["src"], source_sha256=src_sha,
                 command=shlex.join(["lean-cc", *u["argv"][:-3], u["src"]]),
                 document_sha256=j["unit"]["sha256"],
                 reads=[f"{digest(p)}  {shown(p)}" for p in sorted(reads, key=shown)],
                 headers=[f"{sha256_file(h)}  {h}" for h in sorted(sysf)])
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


def manifest_text(entries):
    """The manifest, its `[[unit]]` tables in the given order."""
    out = ["# Generated by scripts/tracker/theorem-ast.py: the units of the sample theorems whose",
           "# program modules are generated, not committed (scripts/tracker/theoremunits.py).", ""]
    for e in entries:
        out.append("[[unit]]")
        for k in KEYS:
            v = e[k]
            if isinstance(v, list):
                out.append(f"{k} = [")
                out.extend(f"  {json.dumps(x)}," for x in v)
                out.append("]")
            else:
                out.append(f"{k} = {json.dumps(v)}")
        out.append("")
    return "\n".join(out)


def read_manifest(tomlsubset):
    """The manifest's units, or [] if it does not exist."""
    path = os.path.join(REPO, MANIFEST)
    if not os.path.exists(path):
        return []
    doc = tomlsubset.load(path)
    if set(doc) - {"unit"}:
        raise UnitsError(f"{MANIFEST}: holds [[unit]] tables only")
    units = doc.get("unit", [])
    for e in units:
        if set(e) != set(KEYS):
            raise UnitsError(f"{MANIFEST}: a unit has exactly the keys {list(KEYS)}")
    return units


def headers_here(entry):
    """The headers of `entry` whose digest on this host differs."""
    out = []
    for line in entry["headers"]:
        sha, p = line.split("  ", 1)
        try:
            ok = sha256_file(p) == sha
        except OSError:
            ok = False
        if not ok:
            out.append(p)
    return out
