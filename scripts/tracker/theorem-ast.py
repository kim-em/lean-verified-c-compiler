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

  theorem-ast.py [--lean-cc PATH] [--check [--gate]] [PROGRAM...]

--gate, on the merge gate's host, makes a missing prerequisite (this
host's system headers are not those a module lists) a FAIL, reported as
such.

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
import theoremrows  # noqa: E402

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
# them only to run the linked program), and bench_sized (workloads that
# are other builds of the source, which generate.py only shows beside the
# row). Anything else (defines, include directories, a driver, a
# generation step, libraries) would change the unit or the program, unless
# it is an empty list (`defs = []`), which adds nothing.
REPO_KEYS = {"name", "title", "kind", "record", "root", "srcs", "link", "run", "witness",
             "args", "stdin", "unset_env", "inputs", "bench_sized"}


def one_line(text):
    """TEXT with each line break written `\\uXXXX`: a verdict is one line,
    whatever a path or name in it holds."""
    return "".join(f"\\u{ord(c):04x}" if c in LINE_BREAKS else c for c in text)


def say(kind, program, msg):
    """Print the verdict KIND (PASS, FAIL or SKIP) of PROGRAM: one line."""
    print(f"{kind} {one_line(program)}: {one_line(msg)}")


def transcript(text):
    """lean-cc's output, to stderr, each line indented, outside the verdict
    stream (no line of it starts a verdict)."""
    for x in text.splitlines():
        print(f"  | {x}", file=sys.stderr)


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
    # A `..` is applied by the kernel after the symbolic links before it
    # (`link/../p.c` opens p.c beside link's target), not lexically: a
    # spelling with one would name, normalized, another file than the one
    # collect.py compiles.
    if ".." in os.path.join(p["root"], srcs[0]).split("/"):
        raise InputError(f"{name}: its source {os.path.join(p['root'], srcs[0])!r} has a '..' component")
    return src


def load_rows():
    """The rows of theorems.toml, each with its program's source and
    defines: from its bench/run.py workload, or, for a program that is no
    workload, its one source of this repository and no defines
    (repo_source)."""
    try:
        rows = theoremrows.load(THEOREMS, PROGRAMS)
        progs = theoremrows.programs(PROGRAMS)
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
        if p is not None and "bench" not in p:
            out.append(dict(r, src=repo_source(r["program"], p), defs=[]))
            continue
        try:
            src, defs = theoremrows.workload_recipe(r["program"], p if p is not None else {}, ws)
        except ValueError as e:
            raise InputError(str(e)) from e
        out.append(dict(r, src=src, defs=defs))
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
    compile read. A source that resolves to a fetched record's file (a
    symbolic link into the bench cache, say) is refused: it is no
    source of this repository."""
    if fetched(row["src"]):
        raise RuntimeError(f"{row['src']}: the source resolves to a fetched record's file (under the bench cache),"
                           " which is no source of this repository")
    repo_real = os.path.realpath(REPO)
    src_real = os.path.realpath(walk(row["src"])[1])
    if os.path.commonpath([src_real, repo_real]) != repo_real:
        raise RuntimeError(f"{row['src']}: the source resolves outside the repository ({src_real}), so it is no"
                           " source of this repository")
    src_sha = sha256_file(os.path.join(REPO, row["src"]))
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR") or "/var/tmp") as d:
        rec = os.path.join(d, "unit.rec.json")
        # `-x c`, as the tracker's compile (collect.py) has it: the source is C
        # whatever its name.
        cmd = [lean_cc, LEVEL, STD, *row["defs"], "-c", "-x", "c", row["src"], "-o", os.path.join(d, "unit.o"),
               "-fvcc-ast-record=" + rec]
        p = subprocess.run(cmd, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode != 0:
            transcript(p.stdout)
            raise RuntimeError(f"lean-cc failed (exit status {p.returncode}; its output is on stderr)")
        # A bug line or a panic is a failure whatever the exit status, as
        # the tracker counts it (collect.py).
        co = load_module("tracker_collect", os.path.join(REPO, "scripts", "tracker", "collect.py"))
        if co.failure_in(co.join_refusals(co.lines_of(p.stdout), row["src"])):
            transcript(p.stdout)
            raise RuntimeError("lean-cc failed (a bug line or panic, exit status 0; its output is on stderr)")
        # A compile that exits 0 and writes no object, or an empty one, has
        # not compiled (collect.py counts it an error): its record is no unit's.
        obj = os.path.join(d, "unit.o")
        if not os.path.isfile(obj) or os.path.getsize(obj) == 0:
            transcript(p.stdout)
            raise RuntimeError("lean-cc exited 0 but wrote no object, or an empty one (its output is on stderr)")
        with open(rec, encoding="utf-8") as f:
            r = json.load(f)
    doc = r["unit"]["document"]
    if hashlib.sha256(doc.encode("utf-8")).hexdigest() != r["unit"]["sha256"]:
        raise RuntimeError("the record's unit document does not have the record's digest")
    from_cache = fetched_reads(r)
    if from_cache:
        raise RuntimeError(f"{row['src']}: a source of this repository that includes a fetched record's file"
                           f" ({', '.join(from_cache)}) is not supported for a theorem's program yet")
    # A file a __has_include, __has_include_next or __has_embed lookup
    # found is held to the rule a read is: its existence alone can select
    # the unit's declarations (#1482). An absent lookup is accepted
    # (fetched_lookups).
    probed_cache = fetched_lookups(r)
    if probed_cache:
        raise RuntimeError(f"{row['src']}: a source of this repository whose __has_include or __has_embed finds a"
                           f" fetched record's file ({', '.join(probed_cache)}) is not supported for a theorem's"
                           " program yet")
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
# the headers' paths) is escaped so that it can neither close nor open a
# Lean block comment, nor break a line: theoremrows.comment, read back by
# theoremrows.uncomment (generate.py's reader too).
LINE_BREAKS = theoremrows.LINE_BREAKS
comment = theoremrows.comment
uncomment = theoremrows.uncomment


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
    return sorted({x for x in reads if fetched(x)})


LOOKUP_KEYS = ["op", "name", "quoted", "dir", "start", "found"]
LOOKUP_OPS = ("__has_include", "__has_include_next", "__has_embed")


def lookups(r):
    """The lookups of __has_include, __has_include_next and __has_embed the
    record's preprocessing made (`source.lookups`, #1482): each a dict of exactly
    LOOKUP_KEYS, in that order, of their types (`dir` and `found` a string
    or None, `start` a natural number), with one of LOOKUP_OPS. A found
    lookup's `found` is the path it found, as lean-cc names a read (a
    relative one from the compile's directory, the repository's root); an
    absent one's is None. RuntimeError if the record has no such list, or
    an entry is not one."""
    ls = (r.get("source") or {}).get("lookups")
    if not isinstance(ls, list):
        raise RuntimeError("the record has no list of its preprocessing's file lookups (__has_include,"
                           " __has_include_next, __has_embed: source.lookups)")
    for x in ls:
        if not (isinstance(x, dict) and list(x) == LOOKUP_KEYS and x["op"] in LOOKUP_OPS
                and isinstance(x["name"], str) and isinstance(x["quoted"], bool)
                and (x["dir"] is None or isinstance(x["dir"], str))
                and isinstance(x["start"], int) and not isinstance(x["start"], bool) and x["start"] >= 0
                and (x["found"] is None or isinstance(x["found"], str))):
            raise RuntimeError(f"the record has a file lookup that is not one (source.lookups): {x!r}")
    return ls


def fetched_lookups(r):
    """The files the record's __has_include, __has_include_next and
    __has_embed lookups found (`lookups`) that are a fetched record's, by
    the rule of a read (fetched_reads: `fetched`). A unit whose
    declarations depend on whether such a file exists (a __has_embed with
    a parameter it does not support finds a resource and reads nothing)
    depends on third-party files, as one that reads it does, so it is no
    committed module's either. An absent lookup (found
    None) is accepted: it names no file, and the record keeps it, so this
    check sees it; on a host where the name is found instead, the module
    check compiles that host's unit and fails if it is not the module's.
    RuntimeError if the record has no lookup list (lookups)."""
    return sorted({x["found"] for x in lookups(r) if x["found"] is not None and fetched(x["found"])})


def cache_roots():
    """The bench caches, resolved: the repository's `.cache/bench` and the
    configured one ($BENCH_CACHE, an empty value meaning unset)."""
    return {os.path.realpath(os.path.join(REPO, ".cache", "bench")),
            os.path.realpath(os.environ.get("BENCH_CACHE") or os.path.join(REPO, ".cache", "bench"))}


_BENCH_RUN = []


def bench_run():
    """bench/run.py, loaded once."""
    if not _BENCH_RUN:
        _BENCH_RUN.append(load_module("bench_run", os.path.join(REPO, "bench", "run.py")))
    return _BENCH_RUN[0]


def walk(path):
    """(the names the kernel passes through opening `path`, a relative one
    from the repository's root, and the path it ends at): bench/run.py's
    kernel_names, which visits each component in turn, then each
    component of a symbolic link's target, relative to the directory
    reached, before going on."""
    return bench_run().kernel_names(os.path.join(REPO, path))


def fetched(path):
    """Whether `path` (a relative one from the repository's root) is a
    fetched record's file: among the names the kernel passes through to
    open it (walk: every component of every symbolic link's target
    included, so a link outside the cache to a link inside one is seen),
    one inside a bench cache that is a symbolic link (a record directory,
    a directory under one, or the file itself, pointing anywhere:
    bench/run.py's compile_input_records refuses such a name too, fetch.sh
    never creating one); or the path it ends at is in a cache."""
    caches = cache_roots()

    def inside(p, strict=True):
        return any((p != c or not strict) and os.path.commonpath([p, c]) == c for c in caches)
    names, end = walk(path)
    return any(inside(n) and os.path.islink(n) for n in names) or inside(os.path.realpath(end), strict=False)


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
        say("FAIL", r["program"], f"{r['ast']} or {r['src']} changed during the check (run it again)")
    return same


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-cc", default=os.path.join(REPO, ".lake", "build", "bin", "lean-cc"))
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--gate", action="store_true",
                    help="the merge gate's host: a missing prerequisite is a FAIL")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args(argv)
    if a.gate and not a.check:
        ap.error("--gate goes with --check")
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
    for r in rows:
        if "unsupported" in r:
            say("FAIL", r["program"], f"{r['unsupported']}")
            status = max(status, 1)
            continue
        path = os.path.join(REPO, r["ast"])
        if a.check:
            try:
                with open(path, encoding="utf-8") as f:
                    old = f.read()
            except (OSError, UnicodeDecodeError) as e:
                say("FAIL", r["program"], f"cannot read {r['ast']}: {e}")
                status = max(status, 1)
                continue
            listed = listed_headers(old)
            if listed is None:
                say("FAIL", r["program"], f"{r['ast']} has no well-formed list of system headers"
                      f" (regenerate it with scripts/tracker/theorem-ast.py)")
                status = max(status, 1)
                continue
            # The module is this row's (its program, command and namespace),
            # whatever the host: checked before the headers can make it SKIP.
            try:
                src_now = sha256_file(os.path.join(REPO, r["src"]))
            except OSError as e:
                say("FAIL", r["program"], f"cannot read {r['src']}: {e}")
                status = max(status, 1)
                continue
            why = document_ok(old)
            if why is not None:
                say("FAIL", r["program"], f"{r['ast']} {why} (regenerate it with scripts/tracker/theorem-ast.py)")
                status = max(status, 1)
                continue
            if skeleton(old) != skeleton(module_text(r, "", listed, command_of(r), src_now)):
                say("FAIL", r["program"], f"{r['ast']} is not the module of this row's program, command"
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
                    # The merge gate checks every row: a missing prerequisite fails.
                    say("FAIL", r["program"], f"a missing prerequisite: {why}")
                    status = max(status, 1)
                else:
                    say("SKIP", r["program"], f"{why}")
                continue
        try:
            doc, headers, command, src_sha = elaborate(r, a.lean_cc)
        except (RuntimeError, OSError, KeyError, ValueError) as e:
            say("FAIL", r["program"], f"{e}")
            status = max(status, 1)
            continue
        text = module_text(r, doc, headers, command, src_sha)
        if a.check:
            if text == old and not unchanged(r, path, old, src_now):
                status = max(status, 1)
            elif text == old:
                say("PASS", r["program"], f"{r['ast']} is the unit lean-cc compiles")
            else:
                say("FAIL", r["program"], f"{r['ast']} is not the unit lean-cc compiles now"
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


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
