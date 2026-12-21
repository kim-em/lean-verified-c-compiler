# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-ast.py: the programs of the tracker's sample
theorems, as Lean (docs/TRACKER.md, Theorems; issue #698).

For each row of scripts/tracker/theorems.toml, the program is the unit
lean-cc compiles for the tracker program's source with its build's
defines (its bench/run.py workload, as collect.py builds it; or, for a
classic of one source of this repository that is no workload, that
source with no defines): this script runs

    lean-cc -O1 -std=gnu17 DEFS -c -x c SRC -o OBJ -fvcc-ast-record=REC

from the repository's root, SRC relative to it, and writes the record's
unit document (the canonical encoding of the post-intake unit, the
program `Compile.compileObj` is given; lean-cc records it only when it
decodes back to the program itself) into the row's `ast` file, a Lean
module whose `program` is `ast_document% "DOC"` (TrackerTheorems/Embed.lean).
The module also lists the SHA-256 of the system headers the record names
(its intakeInputs.systemFiles: the system files the unit's declarations
come from), since the document depends on them: the host's headers are
an input that the repository does not pin. That is not every header the
preprocessor read (a header of macros only, as glibc's features.h, is
not among them), so a host can match the list and still give another
unit: the check then fails, and names this as a possible cause.

  theorem-ast.py [--lean-cc PATH] [--check | --replay [--replayed-out FILE]]
                 [--gate] [PROGRAM...]

A row whose program modules are generated (several units, or a fetched
record's: scripts/tracker/theoremunits.py) is checked against the
committed manifest TrackerTheorems/Generated.toml instead (units_main,
which gives the order of its checks); --replay checks as --check does
and then writes exactly the modules it validated, removing every other
generated row's own modules, for the build, proof check and audit that
follow (tests/run.sh, theorems); --replayed-out writes the rows and
modules it validated, as JSON, for those steps; --gate, on the merge
gate's replay host, makes a missing prerequisite (a record not fetched,
other files of this host, and for a committed row other system headers)
a FAIL, reported as such. --check and --replay exclude each other.

With --check, nothing is written: each module is compared with what
would be written, and the result is one line per row, PASS, FAIL (the
module is not what lean-cc gives now: regenerate it, then fix the
proofs; or lean-cc failed, a panic or bug line counting as a failure
whatever its exit status, as collect.py counts it) or SKIP (this host's
system headers are not those the module lists, so its program cannot
be reproduced here; the reason is printed). Once the listed headers
match, any other unit fails, whatever the cause: a change of the source
or of lean-cc, or of the host's other headers or of which headers it
selects (a FAIL there is conservative). A module whose list of headers is
missing, malformed or repeats a header fails, and so does one that is not
the row's (its program, command line, namespace and the SHA-256 of its
source as the repository has it now), before any SKIP: a change of the
source fails on every host.
Without --check, a file that exists and is not the row's generated
module is not overwritten (exit status 2).
Exit status 1 if any row fails, 2 on a usage or input error. Without
--check, the modules are written (exit status 1 if lean-cc fails).
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True  # read-only in --check: no caches in the checkout
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts", "tracker"))
import tomlsubset  # noqa: E402
import theoremrows  # noqa: E402
import theoremunits  # noqa: E402

THEOREMS = os.path.join(REPO, "scripts", "tracker", "theorems.toml")
PROGRAMS = os.path.join(REPO, "scripts", "tracker", "programs.toml")
# The level and dialect of the compile: the level is the one the proofs
# use (the intake, and so the unit, does not depend on it), and the
# dialect is collect.py's STD.
LEVEL = "-O1"
STD = "-std=gnu17"
HEADER_LINE = re.compile(r"^    ([0-9a-f]{64})  (\S.*)$")
HEADER_COUNT = re.compile(r"^System headers: (\d+)$")


class InputError(Exception):
    """A malformed table, row or argument: exit status 2."""


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# The keys a programs.toml row without bench may have, for its program to
# be one unit compiled from one source of this repository with no other
# argument: its name and page fields, whether it is linked and run, and
# what its run is given (args, stdin, unset_env, inputs: collect.py uses
# them only to run the linked program). Anything else (defines, include
# directories, a driver, a generation step, libraries) would change the
# unit or the program, unless it is an empty list (`defs = []`), which
# adds nothing.
REPO_KEYS = {"name", "title", "kind", "record", "root", "srcs", "link", "run", "witness",
             "args", "stdin", "unset_env", "inputs"}


def repo_source(name, p):
    """The source of a programs.toml row that is a classic of one source of
    this repository (kind "classic", record "repo", one entry of srcs,
    under root), compiled
    with no defines, include directories or other units; InputError if
    the row is not of that form."""
    srcs = p.get("srcs")
    if (p.get("kind") != "classic" or p.get("record") != "repo" or not isinstance(p.get("root"), str) or not isinstance(srcs, list)
            or len(srcs) != 1 or not isinstance(srcs[0], str)
            or any(p[k] != [] for k in set(p) - REPO_KEYS)):
        raise InputError(f"{name}: not a program of programs.toml built from one bench workload"
                         " or from one source of this repository")
    src = os.path.normpath(os.path.join(p["root"], srcs[0])) if srcs[0] else ""
    if not src or src == "." or os.path.isabs(src) or src == ".." or src.startswith("../"):
        raise InputError(f"{name}: its source {src!r} is not in this repository")
    return src


def load_rows():
    """The rows of theorems.toml, each with its program's source and
    defines: from its bench/run.py workload, or, for a program that is no
    workload, its one source of this repository and no defines
    (repo_source)."""
    try:
        rows = theoremrows.load(THEOREMS, PROGRAMS)
        with open(PROGRAMS, encoding="utf-8") as f:
            progs = {p.get("name"): p for p in tomlsubset.loads(f.read()).get("program", [])
                     if isinstance(p, dict) and isinstance(p.get("name"), str)}
    except (OSError, UnicodeDecodeError, ValueError, AttributeError) as e:
        raise InputError(str(e)) from e
    br = load_module("bench_run", os.path.join(REPO, "bench", "run.py"))
    ws = {w["name"]: w for w in br.WORKLOADS}
    out = []
    for r in rows:
        p = progs.get(r["program"])
        # A generation step (gen, gen_srcs) is not supported for a theorem's
        # program yet: the row's own FAIL, the other rows still checked.
        if p is not None and (p.get("gen") or p.get("gen_srcs")):
            out.append(dict(r, unsupported=f"{r['program']}: a generation step (gen, gen_srcs) is not supported for"
                                           " a theorem's program yet"))
            continue
        # A row of several units or of a fetched record: its modules are
        # generated, not committed (theoremunits.py).
        if theoremunits.is_generated(r, p):
            if p is None:
                raise InputError(f"{r['program']}: a row of several units is a programs.toml row's")
            try:
                units, program = theoremunits.plan(r, p)
                out.append(dict(r, kind="units", units=units, program_table=program, record=p.get("record")))
            except theoremunits.Unsupported as e:
                # Refused as the row's FAIL, with the reason (units_main).
                out.append(dict(r, kind="units", unsupported=str(e)))
            except theoremunits.UnitsError as e:
                raise InputError(str(e)) from e
            continue
        if r["asts"][0].startswith(theoremunits.GENERATED):
            raise InputError(f"{r['program']}: {r['ast']}: a committed program module is not under"
                             f" {theoremunits.GENERATED}, which git ignores")
        if p is not None and "bench" not in p:
            out.append(dict(r, ast=r["asts"][0], src=repo_source(r["program"], p), defs=[]))
            continue
        bench = p.get("bench") if p is not None else None
        if not (isinstance(bench, list) and len(bench) == 1 and isinstance(bench[0], str) and bench[0] in ws):
            raise InputError(f"{r['program']}: not a program of programs.toml built from one bench workload"
                             " or from one source of this repository")
        w = ws[p["bench"][0]]
        srcs = w["srcs"]
        if len(srcs) != 1 or srcs[0][0] != "repo" or w.get("incs") or w.get("flags_str"):
            raise InputError(f"{r['program']}: its workload is not one source of this repository with defines only")
        # A committed row's one module, whether `ast` is a string or a
        # one-element list.
        out.append(dict(r, ast=r["asts"][0], src=srcs[0][1], defs=list(w.get("defs", []))))
    return out


def lean_string(s):
    """`s` as a Lean string literal."""
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ord(ch) < 0x20 or ch == "\x7f":
            out.append("\\x%02x" % ord(ch))
        else:
            out.append(ch)
    # The word the audit forbids anywhere in Lean source (scripts/audit_source.py:
    # the FFI attribute's name) is written with its first letter escaped: the
    # AST's linkage and storage class `extern` of the system headers' declarations.
    return '"' + "".join(out).replace("ext" + "ern", "\\x65xt" + "ern") + '"'


LEAN_ESCAPE = re.compile(r'\\(\\|"|n|x[0-9a-f]{2})')


def lean_unstring(lit):
    """The string a Lean string literal `lit` that lean_string writes
    denotes, or None if `lit` is not exactly such a literal (one literal,
    in lean_string's own escapes, nothing after it)."""
    if len(lit) < 2 or lit[0] != '"' or lit[-1] != '"':
        return None
    body, out, i = lit[1:-1], [], 0
    while i < len(body):
        ch = body[i]
        if ch == '"':
            return None
        if ch == "\\":
            m = LEAN_ESCAPE.match(body, i)
            if not m:
                return None
            e = m.group(1)
            out.append({"\\": "\\", '"': '"', "n": "\n"}.get(e) or chr(int(e[1:], 16)))
            i = m.end()
        else:
            out.append(ch)
            i += 1
    s = "".join(out)
    return s if lean_string(s) == lit else None


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def elaborate(row, lean_cc):
    """(document, [(sha256, header)], command, source sha256) of the row's
    program. The source is hashed before and after the compile, and a
    change between the two is refused: the digest is of the bytes the
    compile read."""
    src_sha = sha256_file(os.path.join(REPO, row["src"]))
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        rec = os.path.join(d, "unit.rec.json")
        # `-x c`, as the tracker's compile (collect.py) has it: the source is C
        # whatever its name.
        cmd = [lean_cc, LEVEL, STD, *row["defs"], "-c", "-x", "c", row["src"], "-o", os.path.join(d, "unit.o"),
               "-fvcc-ast-record=" + rec]
        p = subprocess.run(cmd, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode != 0:
            raise RuntimeError(f"lean-cc failed (exit status {p.returncode}):\n{p.stdout}")
        # A bug line or a panic is a failure whatever the exit status, as
        # the tracker counts it (collect.py).
        co = load_module("tracker_collect", os.path.join(REPO, "scripts", "tracker", "collect.py"))
        if co.failure_in(co.join_refusals(co.lines_of(p.stdout), row["src"])):
            raise RuntimeError(f"lean-cc failed (a bug line or panic, exit status 0):\n{p.stdout}")
        # A compile that exits 0 and writes no object has not compiled
        # (collect.py counts it an error): its record is no unit's.
        if not os.path.isfile(os.path.join(d, "unit.o")):
            raise RuntimeError(f"lean-cc exited 0 but wrote no object:\n{p.stdout}")
        with open(rec, encoding="utf-8") as f:
            r = json.load(f)
    doc = r["unit"]["document"]
    if hashlib.sha256(doc.encode("utf-8")).hexdigest() != r["unit"]["sha256"]:
        raise RuntimeError("the record's unit document does not have the record's digest")
    fetched = fetched_reads(r)
    if fetched:
        raise RuntimeError(f"{row['src']}: a source of this repository that includes a fetched record's file"
                           f" ({', '.join(fetched)}) is not supported for a theorem's program yet")
    inputs = r["intakeInputs"]
    if inputs.get("kind") != "system-files":
        raise RuntimeError(f"unexpected intake inputs: {inputs.get('kind')}")
    # The record names the presumed names of the system files its tokens
    # come from (#line can rename one, C17 6.10.4p4): each must be an
    # existing absolute file, taken as the header itself; a name that is
    # not is refused, rather than hashed as some other file.
    for h in inputs["systemFiles"]:
        if not (os.path.isabs(h) and os.path.isfile(h)):
            raise RuntimeError(f"the record names a system file {h!r} that is no existing absolute path")
    headers = [(sha256_file(h), h) for h in sorted(inputs["systemFiles"])]
    if sha256_file(os.path.join(REPO, row["src"])) != src_sha:
        raise RuntimeError(f"{row['src']} changed while lean-cc compiled it; run again")
    return doc, headers, command_of(row), src_sha


# The metadata a module's doc comment shows (the command, the source's and
# the headers' paths) may hold anything a path or a define may: escaped so
# that it can neither close nor open a Lean block comment, nor break a
# line (a backslash before `\\`, `/`, `-` or `n`), and read back by
# uncomment (generate.py has its own reader of the same escapes).
COMMENT_ESC = {"\\": "\\\\", "\n": "\\n"}
COMMENT_UNESC = re.compile(r"\\(.)")


def comment(text):
    out = "".join(COMMENT_ESC.get(c, c) for c in text)
    return out.replace("-/", "-\\/").replace("/-", "/\\-")


def uncomment(text):
    return COMMENT_UNESC.sub(lambda m: "\n" if m.group(1) == "n" else m.group(1), text)


def fetched_reads(r):
    """The files the record's preprocessing read (`source.reads`) that are
    a fetched record's: under the repository's `.cache/bench` or the
    configured bench cache ($BENCH_CACHE, an empty value meaning unset),
    by any spelling (a relative name is the compile's, from the
    repository's root). A unit that reads one holds third-party text
    (C17 5.1.1.1p1, 6.10.2p3), whether or not its tokens come from a
    system file, so it is no committed module's. RuntimeError if the
    record has no read list."""
    reads = (r.get("source") or {}).get("reads")
    if not (isinstance(reads, list) and all(isinstance(x, str) for x in reads)):
        raise RuntimeError("the record has no list of the files its preprocessing read (source.reads)")
    caches = {os.path.realpath(os.path.join(REPO, ".cache", "bench")),
              os.path.realpath(os.environ.get("BENCH_CACHE") or os.path.join(REPO, ".cache", "bench"))}
    out = []
    for x in reads:
        real = os.path.realpath(os.path.join(REPO, x))
        if any(real == c or real.startswith(c + os.sep) for c in caches):
            out.append(x)
    return sorted(set(out))


def module_text(row, doc, headers, command, src_sha):
    title = row["program"]
    hl = "\n".join(f"    {h}  {comment(p)}" for h, p in headers)
    return f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# {title}: the program (generated; do not edit)

Written by `scripts/tracker/theorem-ast.py` (docs/TRACKER.md, *Theorems*),
and checked by the `theorems` area of `tests/run.sh`. `program` is the
post-intake unit that

    {comment(command)}

compiles, run from the repository's root, from the source

Source: {src_sha}  {comment(row["src"])}
Document: {hashlib.sha256(doc.encode("utf-8")).hexdigest()}

the unit document of its AST
record (`-fvcc-ast-record`), the program `Compile.compileObj` is given.
Until milestone 14's frozen-AST compile is what the tracker uses, it is
the program at the pinned frontend revision on a host with these system
headers (the record's system files, those the unit's declarations come
from), which the document depends on, as it does on headers of macros
only, which the record does not name:

System headers: {len(headers)}
{hl}

The tracker's own compile reads its runner's headers, and names the
source by another path, so its unit need not be this one byte for byte.
-/

namespace {row["namespace"]}

/-- The unit lean-cc compiles for the program (see the module
documentation). -/
def program : LeanCFrontend.Ast.Program :=
  ast_document% {lean_string(doc)}

end {row["namespace"]}
"""


def listed_headers(text):
    """The headers the module lists, or None if its list is missing or
    malformed: one `System headers: N` line, then exactly N header lines,
    each well formed and naming a distinct absolute path, then a blank
    line."""
    lines = text.splitlines()
    counts = [i for i, x in enumerate(lines) if x.startswith("System headers:")]
    if len(counts) != 1 or not HEADER_COUNT.match(lines[counts[0]]):
        return None
    i = counts[0] + 1
    n = int(HEADER_COUNT.match(lines[i - 1]).group(1))
    block = []
    while i < len(lines) and lines[i].strip():
        block.append(lines[i])
        i += 1
    got = [HEADER_LINE.match(x) for x in block]
    if len(got) != n or not all(got):
        return None
    out = [(m.group(1), uncomment(m.group(2))) for m in got]
    if len({p for _, p in out}) != n or not all(os.path.isabs(p) for _, p in out):
        return None
    return out


DOC_LINE = re.compile(r"^  ast_document% .*$", re.M)
DOC_SHA = re.compile(r"^Document: [0-9a-f]{64}$", re.M)


def skeleton(text):
    """The module without its document and its digest: what the row and
    its headers fix."""
    return DOC_SHA.sub("Document: SHA", DOC_LINE.sub("  ast_document% DOC", text, count=1), count=1)


def document_ok(text):
    """None if the module's document line is one literal lean_string
    writes, of the document whose digest the `Document:` line records;
    else the reason it is not."""
    lines = DOC_LINE.findall(text)
    shas = re.findall(r"^Document: ([0-9a-f]{64})$", text, re.M)
    if len(lines) != 1 or len(shas) != 1:
        return "has not exactly one document line and one Document digest"
    doc = lean_unstring(lines[0][len("  ast_document% "):])
    if doc is None:
        return "has a document line that is not exactly one generated string literal"
    if hashlib.sha256(doc.encode("utf-8")).hexdigest() != shas[0]:
        return "has a document whose digest is not the one its Document line records"
    return None


def wrapper(text):
    """The module with every part a regeneration may change blanked (the
    document, its digest, the source digest, the command and the header
    list): what makes it a generated module of its row."""
    text = skeleton(text)
    text = re.sub(r"^Source: .*$", "Source: SRC", text, count=1, flags=re.M)
    text = re.sub(r"^    lean-cc .*$", "    COMMAND", text, count=1, flags=re.M)
    # The whole header block, whatever its length (none included), as one shape.
    return re.sub(r"^System headers: \d+\n(?:    [0-9a-f]{64}  .*\n)*\n*", "System headers: N\n\n", text,
                  count=1, flags=re.M)


def command_of(row):
    """The compile command, shell-quoted (shlex.join): the argument
    vector elaborate runs, with lean-cc's name."""
    return shlex.join(["lean-cc", LEVEL, STD, *row["defs"], "-c", "-x", "c", row["src"]])


def unchanged(r, path, old, src_sha):
    """Whether the program module and the source still have the bytes the
    check validated (OLD, and the digest SRC_SHA): a verdict is about them,
    so an input that changed during the check FAILs (printed here)."""
    try:
        with open(path, encoding="utf-8") as f:
            same = f.read() == old
        same = same and sha256_file(os.path.join(REPO, r["src"])) == src_sha
    except (OSError, UnicodeDecodeError):
        same = False
    if not same:
        print(f"FAIL {r['program']}: {r['ast']} or {r['src']} changed during the check (run it again)")
    return same


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cc", default=os.path.join(REPO, ".lake", "build", "bin", "lean-cc"))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--replay", action="store_true",
                      help="--check, and write the generated rows' modules that it validated (units_main)")
    ap.add_argument("--gate", action="store_true",
                    help="the merge gate's replay host: a missing prerequisite is a FAIL")
    ap.add_argument("--replayed-out", metavar="FILE",
                    help="with --replay: write the rows it replayed and their modules (JSON), for the build,"
                         " proof check and audit that follow")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args(argv)
    if a.gate and not (a.check or a.replay):
        ap.error("--gate goes with --check or --replay")
    if a.replayed_out and not a.replay:
        ap.error("--replayed-out goes with --replay")
    # The committed rows' modules are checked, never written, in a replay.
    a.verify = a.check or a.replay
    # An explicit path is the caller's, not the checkout's (the compile runs
    # in the repository's root); a bare name is looked up on PATH.
    if os.sep in a.lean_cc:
        a.lean_cc = os.path.abspath(a.lean_cc)
    try:
        rows = load_rows()
    except InputError as e:
        print(f"theorem-ast: {e}", file=sys.stderr)
        return 2
    names = [r["program"] for r in rows]
    for n in a.programs:
        if n not in names:
            print(f"theorem-ast: {n}: no row of theorems.toml", file=sys.stderr)
            return 2
    rows = [r for r in rows if not a.programs or r["program"] in a.programs]
    status = 0
    unit_rows = [r for r in rows if r.get("kind") == "units"]
    rows = [r for r in rows if r.get("kind") != "units"]
    replayed = []
    if unit_rows:
        st, replayed = units_main(unit_rows, a)
        status = max(status, st)
    if a.replayed_out:
        # Exactly the rows this replay validated and wrote, and their
        # modules' closures (theoremunits.row_modules): what the build,
        # the proof check and the audit that follow take, never a scan of
        # TrackerTheorems/Generated/, which can hold stale files.
        with open(a.replayed_out, "w", encoding="utf-8") as f:
            # `complete`: every generated row replayed, so the umbrella
            # TrackerTheoremsGen, which imports them all, can be built.
            json.dump({"rows": [x["program"] for x in replayed],
                       "modules": [m for x in replayed for m in x["modules"]],
                       "complete": bool(replayed) and len(replayed) == len(unit_rows) and not a.programs}, f)
    for r in rows:
        if "unsupported" in r:
            print(f"FAIL {r['program']}: {r['unsupported']}")
            status = max(status, 1)
            continue
        path = os.path.join(REPO, r["ast"])
        if a.verify:
            try:
                with open(path, encoding="utf-8") as f:
                    old = f.read()
            except (OSError, UnicodeDecodeError) as e:
                print(f"FAIL {r['program']}: cannot read {r['ast']}: {e}")
                status = max(status, 1)
                continue
            listed = listed_headers(old)
            if listed is None:
                print(f"FAIL {r['program']}: {r['ast']} has no well-formed list of system headers"
                      f" (regenerate it with scripts/tracker/theorem-ast.py)")
                status = max(status, 1)
                continue
            # The module is this row's (its program, command and namespace),
            # whatever the host: checked before the headers can make it SKIP.
            try:
                src_now = sha256_file(os.path.join(REPO, r["src"]))
            except OSError as e:
                print(f"FAIL {r['program']}: cannot read {r['src']}: {e}")
                status = max(status, 1)
                continue
            why = document_ok(old)
            if why is not None:
                print(f"FAIL {r['program']}: {r['ast']} {why} (regenerate it with scripts/tracker/theorem-ast.py)")
                status = max(status, 1)
                continue
            if skeleton(old) != skeleton(module_text(r, "", listed, command_of(r), src_now)):
                print(f"FAIL {r['program']}: {r['ast']} is not the module of this row's program, command"
                      f" ({command_of(r)}) and namespace (regenerate it with scripts/tracker/theorem-ast.py)")
                status = max(status, 1)
                continue
            here = []
            for h, p in listed:
                try:
                    here.append((sha256_file(p), p))
                except OSError:
                    here.append(("missing", p))
            if here != listed:
                diff = [p for (h, p), (g, _) in zip(listed, here) if h != g]
                if not unchanged(r, path, old, src_now):
                    status = max(status, 1)
                    continue
                why = (f"this host's system headers are not those {r['ast']} lists ({', '.join(diff)}), so its"
                       " program cannot be reproduced here")
                if a.gate:
                    # The merge gate replays every row: a missing prerequisite fails.
                    print(f"FAIL {r['program']}: a missing prerequisite: {why}")
                    status = max(status, 1)
                else:
                    print(f"SKIP {r['program']}: {why}")
                continue
        try:
            doc, headers, command, src_sha = elaborate(r, a.lean_cc)
        except (RuntimeError, OSError, KeyError, ValueError) as e:
            print(f"FAIL {r['program']}: {e}")
            status = max(status, 1)
            continue
        text = module_text(r, doc, headers, command, src_sha)
        if a.verify:
            if text == old and not unchanged(r, path, old, src_now):
                status = max(status, 1)
            elif text == old:
                print(f"PASS {r['program']}: {r['ast']} is the unit lean-cc compiles")
            else:
                print(f"FAIL {r['program']}: {r['ast']} is not the unit lean-cc compiles now"
                      f" (regenerate it with scripts/tracker/theorem-ast.py, then fix the proofs; a host"
                      f" header outside the list, one of macros only, or another selection of headers, as"
                      f" of another GCC's, can also cause this)")
                status = max(status, 1)
        else:
            if os.path.exists(path):
                try:
                    with open(path, encoding="utf-8") as f:
                        cur = f.read()
                except (OSError, UnicodeDecodeError):
                    cur = None
                # Overwritten only if it is this row's generated module, but
                # for the parts a regeneration changes.
                if cur is None or wrapper(cur) != wrapper(text):
                    print(f"theorem-ast: {r['ast']} exists and is not {r['program']}'s generated module;"
                          f" not overwritten", file=sys.stderr)
                    status = 2
                    continue
            os.makedirs(os.path.dirname(path), exist_ok=True)
            # Written to a sibling, then renamed over the module: a failed
            # write leaves the old module whole.
            fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".theorem-ast-", suffix=".lean")
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    f.write(text)
                os.replace(tmp, path)
            except BaseException:
                os.unlink(tmp)
                raise
            print(f"wrote {r['ast']}")
    return status


def units_main(rows, a):
    """theorem-ast.py for the rows whose program modules are generated
    (theoremunits.py): (exit status, the rows replayed, each
    {"program", "modules"}). In a check (--check, or --replay) each row is
    compared with the committed manifest, never regenerated, in this order:
    1. what no host changes: its build (the `[[program]]` table), its units'
       modules in order, namespaces, sources and commands, the digests of
       its sources of this repository and of the repository's files its
       units read (a source of this repository that reads a fetched
       record's file is refused, the settled refusal of this revision);
    2. its fetched record: the configured cache spelt as `.cache/bench`
       and the record verified by bench/fetch.sh --verify-only, then the
       digests of the record's sources and of its files the units read;
    3. whether this host can replay it: the host files (absolute paths)
       the manifest lists, read files and system headers alike, macro-only
       headers included;
    4. each unit compiled (twice, theoremunits.elaborate) and its document,
       read files and system headers compared.
    The verdict is PASS; FAIL (a mismatch, a source of this repository that
    is absent, a record that does not verify, or a row of a kind not
    replayed yet: a generation step, or a source of this repository that
    includes a fetched record's file); or SKIP, for a missing prerequisite
    (a record not fetched, or other host files), which with --gate is a
    FAIL reported as such. --check writes nothing, and fails a module that
    exists and is not what it validated; --replay writes exactly the
    modules of each row that passed, from the documents it validated, and
    removes the modules of a row that did not, where they are that row's
    own (theoremunits.owned_by); the rows it returns are only those it
    validated and wrote. Without either, the modules and the rows' entries
    of the manifest are regenerated."""
    status = 0
    replayed = []

    def drop(r):
        """In a replay, a row that did not pass has its modules removed,
        each only if it is that row's generated module (owned_by)."""
        if not a.replay or "units" not in r:
            return
        for u in r["units"]:
            path = os.path.join(REPO, u["module"])
            if theoremunits.owned_by(path, r["program"], u["namespace"]):
                os.unlink(path)
                print(f"removed {u['module']} (not validated)")
    try:
        man_programs, man, man_text = theoremunits.read_manifest(tomlsubset)
    except (theoremunits.UnitsError, ValueError, OSError, UnicodeDecodeError) as e:
        print(f"theorem-ast: {e}", file=sys.stderr)
        for r in rows:
            drop(r)
        return 2, []
    new, new_programs = {}, {}
    if a.gate:
        # The gate replays the committed manifest, not a working copy's.
        try:
            head = subprocess.run(["git", "-C", REPO, "show", f"HEAD:{theoremunits.MANIFEST}"],
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, check=True).stdout
        except (OSError, subprocess.CalledProcessError):
            head = None
        if head != (man_text.encode("utf-8") if man_text is not None else None):
            for r in rows:
                print(f"FAIL {r['program']}: {theoremunits.MANIFEST} is not the one committed at HEAD")
                drop(r)
            return 1, []

    def missing(prog, why):
        nonlocal status
        if a.gate:
            print(f"FAIL {prog}: a missing prerequisite: {why}")
            status = max(status, 1)
        else:
            print(f"SKIP {prog}: {why}")

    def regenerate():
        return " (regenerate them with scripts/tracker/theorem-ast.py, then fix the proofs)"
    for r in rows:
        prog = r["program"]
        if "unsupported" in r:
            print(f"FAIL {prog}: {r['unsupported']}")
            status = max(status, 1)
            continue
        recorded = [e for e in man if e["program"] == prog]
        recorded_program = [e for e in man_programs if e["program"] == prog]
        fetched = [u for u in r["units"] if u["fetched"]]
        try:
            if a.verify:
                # 1. What no host changes.
                if recorded_program != [r["program_table"]]:
                    raise RuntimeError(f"its build (defines, arguments, link arguments, stdin, build mode) is not"
                                       f" the one {theoremunits.MANIFEST} records" + regenerate())
                fixed = [dict(module=u["module"], namespace=u["namespace"], source=u["src"],
                              command=theoremunits.command_of(u)) for u in r["units"]]
                if [{k: e[k] for k in fixed[0]} for e in recorded] != fixed:
                    raise RuntimeError(f"its units (their modules in order, namespaces, sources and commands) are"
                                       f" not those {theoremunits.MANIFEST} records" + regenerate())
                for u, e in zip(r["units"], recorded):
                    if u["fetched"]:
                        continue
                    if theoremunits.source_digest(u) != e["source_sha256"]:
                        raise RuntimeError(f"{u['src']} is not the source {theoremunits.MANIFEST} records"
                                           + regenerate())
                    if any(k == "cache" for k, _, _ in theoremunits.dependencies(e)):
                        raise RuntimeError(f"{u['src']}: {theoremunits.collect_module().FETCHED_HEADER}")
                bad = sorted({n for e in recorded for n in theoremunits.changed(e, ("repo",))})
                if bad:
                    raise RuntimeError(f"a file of this repository its units read ({', '.join(bad)}) is not the"
                                       f" one {theoremunits.MANIFEST} records" + regenerate())
            # 2. The fetched record: the configured cache's fixed spelling,
            # and the record, verified.
            if fetched:
                theoremunits.cache_spelling(arrange=not a.check)
                theoremunits.verify_record(r["record"])
            if a.verify:
                for u, e in zip(r["units"], recorded):
                    if u["fetched"] and theoremunits.source_digest(u) != e["source_sha256"]:
                        raise RuntimeError(f"{u['src']} is not the source {theoremunits.MANIFEST} records"
                                           + regenerate())
                bad = sorted({n for e in recorded for n in theoremunits.changed(e, ("cache",))})
                if bad:
                    raise RuntimeError(f"a fetched file its units read ({', '.join(bad)}) is not the one"
                                       f" {theoremunits.MANIFEST} records" + regenerate())
                # 3. Whether this host can replay it.
                stale = sorted({h for e in recorded for h in theoremunits.headers_here(e)})
                if stale:
                    raise theoremunits.Missing(f"this host's files are not those {theoremunits.MANIFEST} lists"
                                               f" ({', '.join(stale)}), so its units cannot be replayed here")
            # 4. The compile.
            got = [theoremunits.elaborate(u, a.lean_cc) for u in r["units"]]
        except theoremunits.Missing as e:
            missing(prog, str(e))
            drop(r)
            continue
        except (theoremunits.UnitsError, RuntimeError, OSError, KeyError, ValueError, TypeError) as e:
            print(f"FAIL {prog}: {e}")
            status = max(status, 1)
            drop(r)
            continue
        n = len(got)
        entries = [dict(program=prog, index=k, **e) for k, (e, _) in enumerate(got)]
        texts = [theoremunits.module_text(e, doc, lean_string, prog, k, n) for k, (e, doc) in enumerate(got)]
        if a.verify and entries != recorded:
            print(f"FAIL {prog}: its units are not those {theoremunits.MANIFEST} records (their documents, read"
                  " files or system headers differ" + regenerate() + ")")
            status = max(status, 1)
            drop(r)
            continue
        paths = [os.path.join(REPO, e["module"]) for e in entries]
        if a.check:
            bad = []
            for e, text, path in zip(entries, texts, paths):
                if os.path.lexists(path):
                    try:
                        with open(path, encoding="utf-8") as f:
                            same = f.read() == text
                    except (OSError, UnicodeDecodeError):
                        same = False
                    if not same:
                        bad.append(e["module"])
            if bad:
                print(f"FAIL {prog}: {', '.join(bad)} not the module of its unit (regenerate it)")
                status = max(status, 1)
            else:
                print(f"PASS {prog}: its {n} units are those {theoremunits.MANIFEST} records")
            continue
        # A destination that exists is replaced only if it is this row's
        # generated module (theoremunits.owned): never a hand-written file.
        foreign = [e["module"] for e, text, path in zip(entries, texts, paths) if not theoremunits.owned(path, text)]
        if foreign:
            print(f"FAIL {prog}: {', '.join(foreign)} exists and is not {prog}'s generated module; not overwritten")
            status = max(status, 1)
            drop(r)
            continue
        for e, text, path in zip(entries, texts, paths):
            os.makedirs(os.path.dirname(path), exist_ok=True)
            fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".theorem-ast-", suffix=".lean")
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as f:
                    f.write(text)
                os.replace(tmp, path)
            except BaseException:
                os.unlink(tmp)
                raise
            print(f"wrote {e['module']}")
        if a.replay:
            print(f"PASS {prog}: its {n} units are those {theoremunits.MANIFEST} records (written)")
            replayed.append(dict(program=prog, modules=theoremunits.row_modules(r)))
            continue
        new[prog] = entries
        new_programs[prog] = r["program_table"]
    if not a.verify and new:
        # The manifest: the rows of theorems.toml in order, each with its
        # new tables or those already recorded; no other row's kept.
        order = [r["program"] for r in load_rows() if r.get("kind") == "units"]
        out, progs = [], []
        for prog in order:
            out += new.get(prog, [e for e in man if e["program"] == prog])
            progs += [new_programs[prog]] if prog in new_programs else [e for e in man_programs if e["program"] == prog]
        path = os.path.join(REPO, theoremunits.MANIFEST)
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".theorem-ast-", suffix=".toml")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(theoremunits.manifest_text(progs, out))
        os.replace(tmp, path)
        print(f"wrote {theoremunits.MANIFEST}")
    return status, replayed


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
