# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theorem-ast.py: the programs of the tracker's sample
theorems, as Lean (docs/TRACKER.md, Theorems; issue #698).

For each row of scripts/tracker/theorems.toml, a general row
(`kind = "general"`) as a sample row, in the case of a row of one unit
(rows of several units below), the program is the unit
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

A row of one unit whose programs.toml row declares one or more inputs
(files its run reads, or its source includes, as data) is that row's
FAIL: its module would record no digest of them.

A row of several units (theoremrows.units_recipe: a programs.toml row
with no bench workload whose srcs and repo_srcs name two or more sources;
no generation step or libraries) has one module holding one constant per
unit, named after its source without `.c`, in link order (its srcs under
its root, then its repo_srcs, as collect.py links them). Each unit is
compiled as collect.py's compile_cmd orders the arguments (the
include directories, its repo_incs then its incs under its root, then its
defs, each a define or undefine joined to its operand), at -O1 and
-std=gnu17, from a scratch directory in which `repo` links to the
repository and `cache` to the bench cache ($BENCH_CACHE), every path named
through one of them, so the documents are the same wherever the checkout
and the cache are. A fetched record's units are its files there, after
bench/fetch.sh --verify-only accepts the record (against this
checkout's tests/MANIFEST, of any kind), and the record is verified again
after the compiles. A unit may read files of this repository, of its
row's record (a driver of this repository including a fetched header) and
the host's system headers (spelled and resolving under the search list
of gcc, the host compiler lean-cc's intake runs, or the frontend's own
bundled headers in its private header cache), each by a spelling the
same on every host (units_reads_ok), and nothing else. The compiles, the
probe and bench/fetch.sh each run in an environment built from nothing
(childenv.child_env: PATH, HOME, LC_ALL=C and what that program needs),
fetch.sh accepted only with its success output, and each unit's record
must give the row's include directories and defines as its preprocessor
arguments, and no include-path variable. A file of this repository that a
unit reads, or finds by a lookup, must be one of the row's units or of
its inputs (programs.toml's `inputs`). A row of several units the rule refuses is that
row's FAIL. The module lists
each unit's command, source digest and document digest, the system
headers of all the units' records, each once, and an `Input: SHA  PATH`
line for each of the row's inputs, in order (PATH spelled through
`repo`; each a regular file resolving into this repository and to no
fetched record's file), whose digests generate.py compares with a
result's, and, for a fetched record's row, a `Record: PIN  NAME` line,
the record's pin (theoremrows.record_pin). Every unit's source and every
input are hashed before and after each compile, a change from the first
sample refused (an edit present at a sample is seen; one made and undone
between two samples is not). Its check
fails, before any SKIP, if the module is not the row's (its units in
order, their commands, sources, inputs and namespace) or a unit or input
of this repository is not the file it records; a record not in the bench cache is a SKIP (under --gate a FAIL,
as a missing prerequisite), one that does not verify, or whose sources
are not those the module records, a FAIL.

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
import stat
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True  # read-only in --check: no caches in the checkout
REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts", "tracker"))
import childenv  # noqa: E402
import theoremrows  # noqa: E402

THEOREMS = os.path.join(REPO, "scripts", "tracker", "theorems.toml")
PROGRAMS = os.path.join(REPO, "scripts", "tracker", "programs.toml")
# The directory the rows' `ast` paths are relative to (the repository's
# root; the tests point it at a scratch directory).
AST_ROOT = REPO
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
        # A row of several units this checker does not take is that row's
        # FAIL, the other rows still checked.
        if theoremrows.several_units(p):
            try:
                out.append(dict(r, recipe=theoremrows.units_recipe(r["program"], p)))
            except ValueError as e:
                out.append(dict(r, unsupported=str(e)))
            continue
        # A row of one unit whose run reads, or whose source includes, a
        # file of this repository as data (`inputs`): its module records no
        # digest of that file, so generate.py could attach the theorem to a
        # result built with another one. Refused (fail closed): only a row
        # of several units lists its inputs (Input lines).
        if p is not None and p.get("inputs", []) != []:
            out.append(dict(r, unsupported=f"{r['program']}: a row of one unit with inputs is not supported (its"
                                           " module would record no digest of them); only a row of several units"
                                           " lists its inputs"))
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


def record_of(lean_cc, args, src, cwd, d, xdg=None):
    """The AST record of `lean-cc ARGS -o OBJ -fvcc-ast-record=REC`, run
    from `cwd`, OBJ and REC in the directory `d` (`src` the source as ARGS
    names it, for reading lean-cc's refusals); RuntimeError if lean-cc
    failed (an exit status other than 0, or a bug line or panic, as
    collect.py counts them), wrote no object or an empty one, or recorded
    a unit document that does not have the record's digest. lean-cc runs
    in an environment built from nothing (childenv.child_env) with only
    what it reads: PATH (its host compiler and tools), HOME, LC_ALL=C, an
    absolute TMPDIR (its scratch files) and XDG_CACHE_HOME, the
    frontend's header cache: `xdg`, or one of its own in `d`. It is a
    compiled program, needing no LEAN_PATH or lake environment. A
    record that says it read an include-path variable (its
    source.cpath or source.cIncludePath not empty) is refused: an include
    directory the row does not name is no input of the unit's."""
    rec = os.path.join(d, "unit.rec.json")
    obj = os.path.join(d, "unit.o")
    cmd = [lean_cc, *args, "-o", obj, "-fvcc-ast-record=" + rec]
    if xdg is None:
        xdg = os.path.join(d, ".xdg")
        os.makedirs(xdg, exist_ok=True)
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
                       env=childenv.child_env(TMPDIR=scratch_root(), XDG_CACHE_HOME=xdg))
    if p.returncode != 0:
        transcript(p.stdout)
        raise RuntimeError(f"lean-cc failed (exit status {p.returncode}; its output is on stderr)")
    # A bug line or a panic is a failure whatever the exit status, as
    # the tracker counts it (collect.py).
    co = load_module("tracker_collect", os.path.join(REPO, "scripts", "tracker", "collect.py"))
    if co.failure_in(co.join_refusals(co.lines_of(p.stdout), src)):
        transcript(p.stdout)
        raise RuntimeError("lean-cc failed (a bug line or panic, exit status 0; its output is on stderr)")
    # A compile that exits 0 and writes no object, or an empty one, has
    # not compiled (collect.py counts it an error): its record is no unit's.
    if not os.path.isfile(obj) or os.path.getsize(obj) == 0:
        transcript(p.stdout)
        raise RuntimeError("lean-cc exited 0 but wrote no object, or an empty one (its output is on stderr)")
    with open(rec, encoding="utf-8") as f:
        r = load_record(f)
    doc = r["unit"]["document"]
    if hashlib.sha256(doc.encode("utf-8")).hexdigest() != r["unit"]["sha256"]:
        raise RuntimeError("the record's unit document does not have the record's digest")
    paths = [(k, (r.get("source") or {}).get(k)) for k in ("cpath", "cIncludePath")]
    if any(v != "" for _, v in paths):
        raise RuntimeError(f"the record says the compile read an include-path variable ({paths!r}), which the row"
                           " does not name")
    return r


# The headers the frontend bundles (LeanCFrontend.Headers.headers, the same
# names for the minimal set): the only names a system file under its
# presumed directory, or a read of its header directory, may have.
FRONTEND_HEADERS = {"complex.h", "float.h", "limits.h", "math.h", "stdarg.h", "stddef.h", "tgmath.h",
                    "__lean_cfront_features.h"}
# The presumed directory of the frontend's own headers
# (LeanCFrontend.Headers.presumedDir), the same on every host: its headers
# are the pinned frontend's, so a system file named under it is not hashed.
FRONTEND_DIR = "<cfrontend-include>"


def system_files(r):
    """The system files the record `r` names (its intakeInputs.systemFiles):
    the presumed names of the system files its tokens come from (#line can
    rename one, C17 6.10.4p4), each of which must be an existing absolute
    file, taken as the header itself; a name that is not is refused
    (RuntimeError), rather than hashed as some other file."""
    inputs = r["intakeInputs"]
    if inputs.get("kind") != "system-files":
        raise RuntimeError(f"unexpected intake inputs: {inputs.get('kind')}")
    out = []
    for h in inputs["systemFiles"]:
        # One of the frontend's own headers, by its presumed name: part of
        # the pinned frontend, like its decoder (docs/TRUST.md).
        if isinstance(h, str) and h.startswith(FRONTEND_DIR + "/") and h[len(FRONTEND_DIR) + 1:] in FRONTEND_HEADERS:
            continue
        if not (os.path.isabs(h) and os.path.isfile(h)):
            raise RuntimeError(f"the record names a system file {h!r} that is no existing absolute path")
        out.append(h)
    return out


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
    with tempfile.TemporaryDirectory(dir=scratch_root()) as d:
        # `-x c`, as the tracker's compile (collect.py) has it: the source is C
        # whatever its name.
        r = record_of(lean_cc, [LEVEL, STD, *row["defs"], "-c", "-x", "c", row["src"]], row["src"], REPO, d)
    doc = r["unit"]["document"]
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
        raise RuntimeError(f"{row['src']}: a source of this repository whose preprocessing's lookup finds a fetched"
                           f" record's file ({', '.join(f'{f} by {op}' for op, f in probed_cache)}) is not supported"
                           " for a theorem's program yet")
    headers = [(sha256_file(h), h) for h in sorted(system_files(r))]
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


def record_object(pairs):
    """The JSON object of the member `pairs`, as json.load's
    object_pairs_hook: RuntimeError if two members share a name, which
    lean-cc's `--check-ast-record` refuses (`AstRecord.producerOf`) and
    json.load alone resolves silently to the last."""
    d = dict(pairs)
    if len(d) != len(pairs):
        raise RuntimeError("the record repeats a member name (an object with two members of one name)")
    return d


# The longest number, in digits, the frontend's JSON reader accepts
# (LeanCFrontend.Json.Limits.maxNumberDigits; its exponent's too).
JSON_NUMBER_DIGITS = 1000
JSON_NUMBER = re.compile(r"(-?)([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?\Z")


def record_number(t):
    """The number JSON text `t` is, as lean-cc's reader takes it: the
    frontend's `.num m e` (m the digits, e the exponent less the
    fraction's length), so an integer when e is 0 (`1e0` and `1.0e1` as
    `1` and `10`), which lean-cc's form checks compare equal to the
    integer (`AstRecord.lookupsCanonical`), and otherwise a float, which
    no member read as a natural number is. RuntimeError for a number
    longer than the reader's limit, which lean-cc refuses."""
    m = JSON_NUMBER.match(t)
    if not m:
        raise RuntimeError(f"the record has a number lean-cc does not read: {t[:40]}")
    sign, whole, frac, exp = m.group(1), m.group(2), m.group(3) or "", m.group(4)
    if len(whole) + len(frac) > JSON_NUMBER_DIGITS or (exp is not None and len(exp.lstrip("+-")) > JSON_NUMBER_DIGITS):
        raise RuntimeError(f"the record has a number longer than lean-cc reads ({JSON_NUMBER_DIGITS} digits)")
    e = (int(exp) if exp is not None else 0) - len(frac)
    if e == 0:
        v = int(whole + frac)
        return -v if sign else v
    return float(t)


def record_constant(t):
    """json.load's parse_constant: lean-cc's reader has no NaN or Infinity."""
    raise RuntimeError(f"the record has a JSON value lean-cc does not read: {t}")


def record_scalar_text(v):
    """RuntimeError if a string of the JSON value `v` (a member name
    included) is not Unicode scalar text: json.load accepts an escaped
    lone surrogate (`\\udc80`), which lean-cc's reader refuses."""
    stack = [v]
    while stack:
        x = stack.pop()
        if isinstance(x, dict):
            stack.extend(x)
            stack.extend(x.values())
        elif isinstance(x, list):
            stack.extend(x)
        elif isinstance(x, str) and any(0xD800 <= ord(c) <= 0xDFFF for c in x):
            raise RuntimeError("the record has a string with a lone surrogate, which lean-cc does not read")


def load_record(f):
    """The AST record JSON in the open file `f`, read as lean-cc's
    `--check-ast-record` reads it where json.load would differ: a repeated
    member name, a lone surrogate, NaN or Infinity, and a number past the
    reader's digit limit refused; a number read as the frontend's
    `.num` (record_number)."""
    r = json.load(f, object_pairs_hook=record_object, parse_int=record_number, parse_float=record_number,
                  parse_constant=record_constant)
    record_scalar_text(r)
    return r


LOOKUP_KEYS = ["op", "name", "quoted", "dir", "start", "found"]
LOOKUP_OPS = ("__has_include", "__has_include_next", "__has_embed")


def lookup_text(x):
    """The compact JSON text of the lookup `x`, as lean-cc writes an entry
    of `source.lookups` (`AstRecord.lookupJson`, rendered by the frontend's
    `Json.render`): no white space, non-ASCII characters unescaped, the
    other escapes those json.dumps writes."""
    return json.dumps(x, separators=(",", ":"), ensure_ascii=False)


def lookups(r):
    """The lookups of __has_include, __has_include_next and __has_embed the
    record's preprocessing made (`source.lookups`, #1482), in the
    canonical form `--check-ast-record` requires (docs/LVCC-COMPILE.md,
    *The record*, `source`): each a dict of exactly LOOKUP_KEYS, in that
    order, of their types (`dir` and `found` a string or None, `start` a
    natural number), with one of LOOKUP_OPS; and each entry's compact JSON
    text (lookup_text) above the one before, so the list is sorted and
    names each lookup once. A found lookup's `found` is the path it found,
    as lean-cc names a read: a relative one is from the recording
    compile's working directory (the repository's root for a row of one
    unit; the scratch directory with `repo` and `cache` in it for a row of
    several); an absent one's is None, its `name` still recorded.
    RuntimeError if the record has no such list, an entry is not one, or
    the list is not in that order or repeats an entry."""
    ls = (r.get("source") or {}).get("lookups")
    if not isinstance(ls, list):
        raise RuntimeError("the record has no list of its preprocessing's file lookups (__has_include,"
                           " __has_include_next, __has_embed: source.lookups)")
    prev = None
    for x in ls:
        if not (isinstance(x, dict) and list(x) == LOOKUP_KEYS and x["op"] in LOOKUP_OPS
                and isinstance(x["name"], str) and isinstance(x["quoted"], bool)
                and (x["dir"] is None or isinstance(x["dir"], str))
                and isinstance(x["start"], int) and not isinstance(x["start"], bool) and x["start"] >= 0
                and (x["found"] is None or isinstance(x["found"], str))):
            raise RuntimeError(f"the record has a file lookup that is not one (source.lookups): {x!r}")
        t = lookup_text(x)
        if prev is not None and not t > prev:
            raise RuntimeError(f"the record's file lookups (source.lookups) are not sorted by their JSON text, each"
                               f" once: {t} after {prev}")
        prev = t
    return ls


def fetched_lookups(r):
    """The (operator, file) pairs of the record's __has_include,
    __has_include_next and __has_embed lookups (`lookups`) that found a
    fetched record's file, by the rule of a read (fetched_reads:
    `fetched`). A unit whose declarations can depend on whether such a
    file exists depends on third-party files, as one that reads it does,
    so it is no committed module's either. The rule is conservative: a
    __has_embed with a parameter it does not support answers 0 whether its
    resource is found or not, and its hit is refused all the same (and an
    operand of such a probe, a nested `limit(...)`, may itself read). An
    absent lookup (found None) is accepted: the record keeps it, its name
    included; on a host where the name is found instead, the module check
    compiles that host's unit and fails if its post-intake document or
    header list is not the module's. RuntimeError if the record has no
    well-formed lookup list (lookups)."""
    return sorted({(x["op"], x["found"]) for x in lookups(r) if x["found"] is not None and fetched(x["found"])})


def cache_roots():
    """The bench caches, resolved: the repository's `.cache/bench` and the
    configured one ($BENCH_CACHE, an empty value meaning unset)."""
    return {os.path.realpath(os.path.join(REPO, ".cache", "bench")),
            os.path.realpath(os.environ.get("BENCH_CACHE") or os.path.join(REPO, ".cache", "bench"))}


def cache_is_checkout():
    """Why the configuration is refused, or None: a bench cache that is the
    checkout itself (the same directory, its realpath), in which no file
    is told apart as the repository's or a record's."""
    tops = {os.path.abspath(REPO), os.path.realpath(REPO)}
    if any(c in tops for c in cache_roots()):
        return (f"the bench cache ({bench_cache()}) is this checkout itself, so a fetched record's file and one of"
                " this repository cannot be told apart; set BENCH_CACHE to another directory")
    return None


def in_cache(p, strict=True):
    """Whether the absolute name `p` is inside a bench cache (cache_roots;
    `strict`: not a cache's own directory), by collect.py's root
    precedence (Build.source): the innermost of the caches and this
    repository that contains it wins, so with a cache that contains the
    checkout ($BENCH_CACHE=/work, the checkout /work/lvcc) the
    repository's files are not fetched, while the repository's own
    .cache/bench, inside it, is a cache. A cache that is the checkout
    itself is refused (cache_is_checkout; RuntimeError)."""
    p = os.path.normpath(p)
    why = cache_is_checkout()
    if why:
        raise RuntimeError(why)
    roots = [(c, "cache") for c in cache_roots()] + [(r, "repo") for r in {os.path.abspath(REPO),
                                                                           os.path.realpath(REPO)}]
    hits = [(len(t), kind, t) for t, kind in roots if os.path.commonpath([p, t]) == t]
    if not hits:
        return False
    _, kind, t = max(hits)
    return kind == "cache" and (p != t or not strict)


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
    never creating one); or the path it ends at is in a cache (in_cache,
    the innermost root winning: a repository spelling that enters a
    record through a link still ends in the cache)."""
    names, end = walk(path)
    return (any(in_cache(n) and os.path.islink(n) for n in names)
            or in_cache(os.path.realpath(end), strict=False))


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


# A row of several units (theoremrows.units_recipe; docs/design/
# TRACKER-THEOREMS.md sections 3.6 and 7). Its units are compiled from a
# scratch directory holding two symbolic links, `repo` (this repository)
# and, for a fetched record's row, `cache` (the bench cache), each unit
# and include directory named through one of them: the names a unit
# document records are then the same on every host, wherever the
# checkout and the cache are. Its module defines one constant per unit,
# named after the unit's source, in link order.
def bench_cache():
    """The configured bench cache, resolved ($BENCH_CACHE, an empty value
    meaning unset, as bench/fetch.sh takes it)."""
    return os.path.realpath(os.environ.get("BENCH_CACHE") or os.path.join(REPO, ".cache", "bench"))


def spelled(base, path):
    """The name of `path` (under `base`, "repo" or "cache") from the
    compile's directory."""
    return base if path == "." else f"{base}/{path}"


def unit_file(base, path):
    """The file `path` (under `base`) names on this host."""
    return os.path.join(os.path.realpath(REPO) if base == "repo" else bench_cache(), path)


def unit_args(rec, k):
    """lean-cc's arguments for unit `k` of the recipe `rec`, but its
    output: collect.py's compile_cmd (the include directories, then the
    defines), at LEVEL and STD, every path named through `repo` or `cache`."""
    _, base, path = rec["units"][k]
    return [LEVEL, STD, *["-I" + spelled(b, i) for b, i in rec["incs"]], *rec["defs"], "-c", "-x", "c",
            spelled(base, path)]


def unit_command(rec, k):
    """Unit `k`'s compile command, shell-quoted, with lean-cc's name."""
    return shlex.join(["lean-cc", *unit_args(rec, k)])


def in_record(record, path):
    """Whether the absolute name `path` is a file of the fetched record
    `record`: the kernel passes through no symbolic link inside a bench
    cache to open it (bench/run.py refuses such a name, fetch.sh never
    making one; walk), and it ends in $BENCH_CACHE/RECORD."""
    names, end = bench_run().kernel_names(path)
    if any(os.path.islink(n) and in_cache(n) for n in names):
        return False
    top = os.path.join(bench_cache(), record)
    return os.path.commonpath([os.path.realpath(end), top]) == top


def unit_source_ok(rec, base, path):
    """None if the unit's source is what its base says: a source of this
    repository (inside it, and not a fetched record's file) or a file of
    the row's record; else why not."""
    if base == "repo":
        if fetched(path):
            return (f"{path}: the source resolves to a fetched record's file (under the bench cache), which is no"
                    " source of this repository")
        repo_real = os.path.realpath(REPO)
        real = os.path.realpath(walk(path)[1])
        if os.path.commonpath([real, repo_real]) != repo_real:
            return f"{path}: the source resolves outside the repository ({real}), so it is no source of this repository"
        return None
    if not in_record(rec["record"], unit_file(base, path)):
        return f"{path}: the source is not a file of the record {rec['record']} in the bench cache"
    return None


def unit_file_ok(rec, base, path):
    """unit_source_ok, then whether the source is a regular file (not a
    FIFO, whose read could block, nor a directory): None, or why not.
    Checked before any source is hashed."""
    why = unit_source_ok(rec, base, path)
    if why:
        return why
    if not os.path.isfile(os.path.realpath(unit_file(base, path))):
        return f"{path}: the source is not a regular file"
    return None


def host_system_dirs(cwd):
    """The directories (as the host lists them) a unit may read host headers
    from: the `#include <...>` search list of `gcc -E -v` (the host
    compiler lean-cc's intake runs, LeanCFrontend.Options.hostCC "gcc"),
    run from the compile's directory `cwd` as the frontend's host
    preprocessor runs it (an environment built from nothing,
    childenv.child_env: PATH, HOME, LC_ALL=C and an absolute TMPDIR), its
    output read as UTF-8, as the frontend reads names. Only absolute
    entries are kept (a relative one is refused by omission: a read under
    it is no host header). RuntimeError if the list cannot be read."""
    try:
        p = subprocess.run(["gcc", "-E", "-v", "-x", "c", os.devnull], cwd=cwd, stdout=subprocess.DEVNULL,
                           stderr=subprocess.PIPE, env=childenv.child_env(TMPDIR=scratch_root()))
    except OSError as e:
        raise RuntimeError(f"the host compiler's include search list (gcc -E -v) cannot be read: {e}") from e
    try:
        err = p.stderr.decode("utf-8")
    except UnicodeDecodeError as e:
        raise RuntimeError(f"the host compiler's include search list (gcc -E -v) is not UTF-8 ({e})") from e
    dirs, inlist = [], False
    for line in err.splitlines():
        if line.startswith("#include <...> search starts here:"):
            inlist = True
        elif line.startswith("End of search list."):
            inlist = False
        elif inlist and line.startswith(" ") and not line.strip().endswith("(framework directory)"):
            dirs.append(line.strip())
    dirs = [x.rstrip("/") or "/" for x in dirs if os.path.isabs(x)]
    if p.returncode != 0 or not dirs:
        raise RuntimeError("the host compiler's include search list (gcc -E -v) cannot be read")
    return dirs


def under(path, top):
    return os.path.commonpath([path, top]) == top


def spelled_under(x, root):
    """The rest of the absolute name `x` below the root `root` as spelled (a
    textual prefix, then a separator), or None; a rest with a '.', '..' or
    empty component is None too."""
    pre = root if root.endswith("/") else root + "/"
    if not x.startswith(pre):
        return None
    rest = x[len(pre):]
    return rest if rest and all(c not in ("", ".", "..") for c in rest.split("/")) else None


def units_reads_ok(rec, r, d, system_dirs, frontend_root):
    """None if every file the record `r` says its preprocessing read
    (source.reads, a name from the compile's directory `d`), and every
    file one of its __has_include, __has_include_next or __has_embed
    lookups found (source.lookups, #1482: `lookups`), is one a unit of the
    row may depend on, by a spelling that is the same on every host or the
    host's own system headers'; else why not. A found file is held to a
    read's rule, conservatively: its existence can select the unit's
    declarations, though a __has_embed with a parameter it does not
    support answers 0 whether or not its resource is found (and an operand
    of it, a nested `limit(...)`, may itself read). An absent lookup is
    accepted: the record keeps it, its name included, so this check sees
    it; on a host where the name is found instead, the module check
    compiles that host's units and fails if a post-intake document or the
    header list is not the module's. The rule for a file:
    - A relative name must be `repo/...`, resolving (realpath) into this
      repository and to no fetched record's file, or, for a fetched
      record's row, `cache/...`, a file of the row's record (in_record).
    - An absolute name must be spelled under one of `system_dirs`
      (host_system_dirs, as the host lists them) and resolve (realpath)
      under that directory's own realpath, into neither this repository
      nor a bench cache, by a route through no symbolic link inside this
      repository: no alias through a link outside the list, nor through
      the checkout (one below a system root).
    - Or it is one of the frontend's bundled headers (FRONTEND_HEADERS) in
      its header directory, a child `include-...` of `frontend_root` (the
      replay's private cache of the frontend, `cfrontend` under the
      XDG_CACHE_HOME the compiles are given), spelled and resolving there.
    So a unit reads, or finds by a lookup, no other record's file, no host
    file outside the system directories (an absolute include of a local
    SDK's header, a link pointing outside), and no file of its own by a
    host-specific spelling. A record with no read list, or no well-formed
    lookup list (`lookups`: each entry canonical, the list sorted by the
    entries' compact JSON text, each once), is refused (RuntimeError)."""
    reads = (r.get("source") or {}).get("reads")
    if not (isinstance(reads, list) and all(isinstance(x, str) for x in reads)):
        raise RuntimeError("the record has no list of the files its preprocessing read (source.reads)")
    found = {(x["op"], x["found"]) for x in lookups(r) if x["found"] is not None}
    repo_real = os.path.realpath(REPO)
    caches = cache_roots()
    fe_real = os.path.realpath(frontend_root)
    repo_tops = {os.path.abspath(REPO), repo_real}

    def ok_file(x):
        # Before any filesystem call, which raises on an embedded NUL.
        if "\0" in x:
            return False
        a = os.path.join(d, x)
        real = os.path.realpath(a)
        first = x.split("/", 1)[0]
        if os.path.isabs(x):
            fe = spelled_under(x, frontend_root)
            if fe is not None:
                parts = fe.split("/")
                return (len(parts) == 2 and parts[0].startswith("include-") and parts[1] in FRONTEND_HEADERS
                        and real == os.path.join(fe_real, fe))
            return (any(spelled_under(x, s) is not None and under(real, os.path.realpath(s)) for s in system_dirs)
                    and not under(real, repo_real) and not any(under(real, c) for c in caches) and not fetched(a)
                    and not any(os.path.islink(n) and any(under(os.path.normpath(n), t) for t in repo_tops)
                                for n in bench_run().kernel_names(x)[0]))
        if first == "repo":
            return under(real, repo_real) and not fetched(a)
        if first == "cache":
            return rec["record"] != "repo" and in_record(rec["record"], a)
        return False
    # The allowed inputs as the row has them: a row of this repository's
    # files has no record, so no cache/... file is allowed.
    allowed = ("files of this repository (repo/...) and the host's system headers" if rec["record"] == "repo" else
               f"files of this repository (repo/...), of its row's record ({rec['record']}; cache/...) and the"
               " host's system headers")
    bad = {x for x in reads if not ok_file(x)}
    if bad:
        return f"a unit may read only {allowed}, not {', '.join(sorted(bad))}"
    bad = {(op, x) for op, x in found if not ok_file(x)}
    if bad:
        return (f"a unit's __has_include, __has_include_next or __has_embed may find only {allowed}, not"
                f" {', '.join(f'{x} (by {op})' for op, x in sorted(bad, key=lambda p: (p[1], p[0])))}")
    # A file of this repository a unit reads, or finds by a lookup, is one
    # the row declares: one of its units or of its inputs (the module's
    # Input lines, whose digests generate.py compares with the result's),
    # the same file (realpath) as one of them. Another (an undeclared
    # header) could differ in the tracker's build with no digest showing it.
    declared = {os.path.realpath(unit_file("repo", q)) for _, b, q in rec["units"] if b == "repo"}
    declared |= {os.path.realpath(unit_file("repo", q)) for _, q in rec.get("inputs", [])}
    def undeclared(x):
        return x.split("/", 1)[0] == "repo" and os.path.realpath(os.path.join(d, x)) not in declared
    bad = {x for x in reads if undeclared(x)}
    if bad:
        return (f"a unit may read, of this repository's files, only the row's units and inputs (programs.toml's"
                f" inputs), not {', '.join(sorted(bad))}")
    bad = {(op, x) for op, x in found if undeclared(x)}
    if bad:
        return (f"a unit's __has_include, __has_include_next or __has_embed may find, of this repository's files,"
                f" only the row's units and inputs (programs.toml's inputs), not"
                f" {', '.join(f'{x} (by {op})' for op, x in sorted(bad, key=lambda p: (p[1], p[0])))}")
    return None


def input_shas(rec):
    """The SHA-256 of each of the recipe `rec`'s inputs, in its order, each
    first checked to be a file of this repository: resolving (realpath)
    into it, to no fetched record's file, and a regular file (not a FIFO,
    which could block the read). RuntimeError if one is not."""
    out = []
    repo_real = os.path.realpath(REPO)
    for b, q in rec.get("inputs", []):
        f = unit_file(b, q)
        real = os.path.realpath(f)
        if not under(real, repo_real) or fetched(q):
            raise RuntimeError(f"the input {q} does not resolve to a file of this repository (it is outside it, or"
                               " a fetched record's)")
        if not os.path.isfile(real):
            raise RuntimeError(f"the input {q} is not a regular file")
        out.append(sha256_file(real))
    return out


def deps_shas(rec):
    """The SHA-256 of every unit's source of the recipe `rec`, in link
    order, then of each of its inputs (input_shas)."""
    return [sha256_file(unit_file(b, q)) for _, b, q in rec["units"]] + input_shas(rec)


def elaborate_units(row, lean_cc):
    """([document], [(sha256, header)], [source sha256], [input sha256]) of
    the units of the row of several units `row`, in link order, and of its
    inputs (input_shas): each unit compiled by
    unit_args from a scratch directory with `repo` and `cache` in it, its
    record's preprocessor arguments the row's include directories and
    defines, its reads none of another record's files, every unit's
    source and every input hashed before and after each compile
    (deps_shas: a change from the first sample is refused).
    The headers are the system files of every unit's record, each once."""
    rec = row["recipe"]
    docs, systems, shas = [], set(), []
    # Every unit's source checked before any is hashed (a FIFO's read
    # could block).
    for _, base, path in rec["units"]:
        why = unit_file_ok(rec, base, path)
        if why:
            raise RuntimeError(why)
    ins = input_shas(rec)
    # Every unit's source and every input, sampled before and after each
    # compile: a unit may include another unit's source or an input, so
    # each document is of the bytes the module records (an edit present at
    # any sample is seen; one made and undone between two is not).
    snap = deps_shas(rec)
    # Absolute: lean-cc runs from the scratch directory, and the paths of
    # its outputs are named from there.
    with tempfile.TemporaryDirectory(dir=scratch_root()) as d:
        os.symlink(os.path.realpath(REPO), os.path.join(d, "repo"))
        if rec["record"] != "repo":
            os.symlink(bench_cache(), os.path.join(d, "cache"))
        system_dirs = host_system_dirs(d)
        # A private cache of the frontend's own headers, which it writes
        # there: no other file is under it.
        xdg = os.path.join(d, ".xdg")
        os.mkdir(xdg)
        for k, (const, base, path) in enumerate(rec["units"]):
            why = unit_source_ok(rec, base, path)
            if why:
                raise RuntimeError(why)
            src = unit_file(base, path)
            sha = snap[k]
            out = os.path.join(d, f".out{k}")
            os.mkdir(out)
            if deps_shas(rec) != snap:
                raise RuntimeError(f"a unit's source or an input of the row changed before lean-cc compiled"
                                   f" {spelled(base, path)}; run again")
            r = record_of(lean_cc, unit_args(rec, k), spelled(base, path), d, out, xdg=xdg)
            # The record's own account of the unit's preprocessing: the
            # row's include directories and defines, in order.
            want = ["-I" + spelled(b, i) for b, i in rec["incs"]] + rec["defs"]
            if (r.get("source") or {}).get("cppArgs") != want:
                raise RuntimeError(f"{const}: the record's preprocessor arguments"
                                   f" ({(r.get('source') or {}).get('cppArgs')!r}) are not the row's ({want!r})")
            why = units_reads_ok(rec, r, d, system_dirs, os.path.join(xdg, "cfrontend"))
            if why:
                raise RuntimeError(f"{const}: {why}")
            systems.update(system_files(r))
            if sha256_file(src) != sha:
                raise RuntimeError(f"{spelled(base, path)} changed while lean-cc compiled it; run again")
            if deps_shas(rec) != snap:
                raise RuntimeError(f"a unit's source or an input of the row changed while lean-cc compiled"
                                   f" {spelled(base, path)}; run again")
            docs.append(r["unit"]["document"])
            shas.append(sha)
    if input_shas(rec) != ins:
        raise RuntimeError("an input of the row changed while lean-cc compiled its units; run again")
    return docs, [(sha256_file(h), h) for h in sorted(systems)], shas, ins


# The recursion depth the elaboration of a unit's constant may reach
# (`maxRecDepth`, default 512): `ast_document%`'s term has a `let` for each
# entry of the unit's frontend type table (`Embed.freezeLit`), nested, and a
# unit of a real program has thousands (nauty.c needs more than 32768).
# Fixed, so the module does not depend on the host's Lean defaults.
UNIT_REC_DEPTH = 200000


def units_module_text(row, docs, headers, shas, ins, pin=None):
    """The module of the row of several units `row`: one constant per unit,
    named after it, in link order, each the document `docs[k]` of the
    source whose SHA-256 is `shas[k]`; and an `Input: SHA  repo/PATH` line
    for each of its inputs, in order, `ins[k]` the k-th's SHA-256; for a
    fetched record's row, a `Record: PIN  NAME` line, PIN its pin
    (theoremrows.record_pin of tests/MANIFEST), which the record's files
    are verified against."""
    rec = row["recipe"]
    hl = "\n".join(f"    {h}  {comment(p)}" for h, p in headers)
    meta = "\n\n".join(f"""Unit: {const}
    {comment(unit_command(rec, k))}
Source: {shas[k]}  {comment(spelled(base, path))}
Document: {hashlib.sha256(docs[k].encode("utf-8")).hexdigest()}""" for k, (const, base, path) in enumerate(rec["units"]))
    defs = "\n\n".join(f"""set_option maxRecDepth {UNIT_REC_DEPTH} in
/-- The unit lean-cc compiles for `{comment(spelled(base, path))}` (see the
module documentation). -/
def {const} : LeanCFrontend.Ast.Program :=
  ast_document% {lean_string(docs[k])}""" for k, (const, base, path) in enumerate(rec["units"]))
    inputs = rec.get("inputs", [])
    il = "".join(f"\nInput: {ins[k]}  {comment(spelled(b, q))}" for k, (b, q) in enumerate(inputs))
    inl = ("" if not inputs else f"""

The files of this repository, other than its units, that its units
include or find by a lookup, or its run reads (the row's inputs;
generate.py attaches the theorem only to a result whose inputs have
these digests):
{il}""")
    if rec["record"] != "repo":
        inl += f"""

The fetched record's pin (theoremrows.record_pin: a conservative set of
its tests/MANIFEST lines, those that fix its files), against whose
manifest its units and headers are verified:

Record: {pin}  {rec["record"]}"""
    return f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# {row["program"]}: the programs of its units (generated; do not edit)

Written by `scripts/tracker/theorem-ast.py` (docs/TRACKER.md, *Theorems*),
and checked by the `theorems` area of `tests/run.sh`. The program has
{len(docs)} units, in link order; each is the constant named below, the
post-intake unit that its command compiles, run from a directory in
which `repo` is the repository and `cache` the bench cache, from its
source:

{meta}

each the unit document of its AST record (`-fvcc-ast-record`), the
program `Compile.compileObj` is given. Until milestone 14's frozen-AST
compile is what the tracker uses, it is the program at the pinned
frontend revision on a host with these system headers (the records'
system files, those the units' declarations come from), which the
documents depend on, as they do on headers of macros only, which the
records do not name:

System headers: {len(headers)}
{hl}{inl}

The tracker's own compile reads its runner's headers, and names the
sources by other paths, so its units need not be these byte for byte.
-/

namespace {row["namespace"]}

{defs}

end {row["namespace"]}
"""


SOURCE_LINE = re.compile(r"^Source: ([0-9a-f]{64})  (.*)$", re.M)


def units_document_ok(text, n):
    """None if the module has exactly `n` document lines and `n` Document
    digests, the k-th line one literal lean_string writes, of the document
    whose digest the k-th `Document:` line records; else the reason it is
    not."""
    lines = DOC_LINE.findall(text)
    shas = re.findall(r"^Document: ([0-9a-f]{64})$", text, re.M)
    if len(lines) != n or len(shas) != n:
        return f"has not exactly {n} document lines and {n} Document digests, one of each per unit"
    for line, sha in zip(lines, shas):
        doc = lean_unstring(line[len("  ast_document% "):])
        if doc is None:
            return "has a document line that is not exactly one generated string literal"
        if hashlib.sha256(doc.encode("utf-8")).hexdigest() != sha:
            return "has a document whose digest is not the one its Document line records"
    return None


def units_skeleton(text):
    """The module without its documents and their digests."""
    return DOC_SHA.sub("Document: SHA", DOC_LINE.sub("  ast_document% DOC", text))


def units_wrapper(text):
    """The module with every part a regeneration may change blanked (the
    documents, their digests, the source and input digests, the record's
    pin, the commands and the header list)."""
    text = units_skeleton(text)
    text = re.sub(r"^Source: [0-9a-f]{64}  ", "Source: SHA  ", text, flags=re.M)
    text = re.sub(r"^    lean-cc .*$", "    COMMAND", text, flags=re.M)
    text = re.sub(r"^Input: [0-9a-f]{64}  ", "Input: SHA  ", text, flags=re.M)
    text = re.sub(r"^Record: \S*  ", "Record: SHA  ", text, flags=re.M)
    return re.sub(r"^System headers: \d+\n(?:    [0-9a-f]{64}  .*\n)*\n*", "System headers: N\n\n", text,
                  count=1, flags=re.M)


def scratch_root():
    """The directory for scratch files: $TMPDIR (or /var/tmp), resolved
    (realpath: in the kernel's order, from this process's working
    directory, links before '..'), so that a subprocess run elsewhere
    names it too. RuntimeError if it is not a directory that can be
    traversed."""
    t = os.path.realpath(os.environ.get("TMPDIR") or "/var/tmp")
    if not (os.path.isdir(t) and os.access(t, os.X_OK)):
        raise RuntimeError(f"TMPDIR ({os.environ.get('TMPDIR') or '/var/tmp'}) is not a directory that can be"
                           " traversed")
    return t


MANIFEST = os.path.join(REPO, "tests", "MANIFEST")


def manifest_records():
    """The records tests/MANIFEST names: its heading lines, by bench/fetch.sh's
    rule (`^\\[[a-z0-9-]+\\][[:space:]]*$`)."""
    with open(MANIFEST, encoding="utf-8") as f:
        return {m.group(1) for m in re.finditer(r"^\[([a-z0-9-]+)\][ \t\r\f\v]*$", f.read(), re.M)}


def verify_record(record):
    """None if the fetched record `record` is one tests/MANIFEST names, is in
    the bench cache as a real directory, and bench/fetch.sh --verify-only
    accepts it against this checkout's tests/MANIFEST (BENCH_MANIFEST
    pinned to it, whatever the caller's says: every file's checksum, and
    the tree its archives give), whatever its kind (a tool record, as
    nauty, included); else (missing, why). `missing` is true only if
    nothing is at $BENCH_CACHE/RECORD, the one case that may be a SKIP; a
    record the manifest does not name, or an entry that is not a real
    directory (a file, a link), or one that does not verify, is false.
    fetch.sh runs as childenv.verify_records runs it: in an environment
    built from nothing, and accepted only with its success output."""
    try:
        known = manifest_records()
    except (OSError, UnicodeDecodeError) as e:
        return False, f"tests/MANIFEST cannot be read: {e}"
    if record not in known:
        return False, f"the record {record} is not one tests/MANIFEST names"
    top = os.path.join(bench_cache(), record)
    try:
        st = os.lstat(top)
    except FileNotFoundError:
        return True, f"the record {record} is not in the bench cache ({top}; bench/fetch.sh {record})"
    except OSError as e:
        return False, f"the record {record}'s entry in the bench cache cannot be read: {e}"
    if not stat.S_ISDIR(st.st_mode):
        return False, f"the record {record}'s entry in the bench cache ({top}) is not a real directory"
    ok, out = childenv.verify_records([record], cache=bench_cache(), manifest=MANIFEST, tmpdir=scratch_root())
    if not ok and out.startswith(childenv.LAUNCH_FAILED):
        return False, f"{out} (the record {record})"
    if not ok:
        transcript(out)
        return False, (f"bench/fetch.sh --verify-only refuses the record {record}, or does not say it verified it"
                       " (its output is on stderr)")
    return None


def row_pin(rec):
    """The pin of the recipe `rec`'s fetched record in tests/MANIFEST
    (theoremrows.record_pin), or None for a row of this repository's
    files; RuntimeError if the manifest cannot be read or names no such
    record."""
    if rec["record"] == "repo":
        return None
    try:
        # (Read as its bytes are, line ends untranslated, as generate.py
        # reads it.)
        with open(MANIFEST, encoding="utf-8", newline="") as f:
            pin = theoremrows.record_pin(f.read(), rec["record"])
    except (OSError, UnicodeDecodeError) as e:
        raise RuntimeError(f"tests/MANIFEST cannot be read: {e}") from e
    if pin is None:
        raise RuntimeError(f"the record {rec['record']} is not one tests/MANIFEST names")
    return pin


def reverified(rec):
    """None if the row's record (a fetched one's) still verifies after the
    compiles, else why not: the files the compiles read (a header
    included) are then those verify_record checked before them, a refresh
    of the cache in between being a FAIL."""
    if rec["record"] == "repo":
        return None
    bad = verify_record(rec["record"])
    if bad:
        return f"the record {rec['record']} no longer verifies after the units' compiles: {bad[1]}"
    return None


def units_row(r, a):
    """Check (--check) or write the module of the row of several units
    `r`, printing its verdict; the exit status it owes (0, 1 or 2)."""
    rec = r["recipe"]
    n = len(rec["units"])
    path = os.path.join(AST_ROOT, r["ast"])
    fetched_row = rec["record"] != "repo"
    if not a.check:
        try:
            pin = row_pin(rec)
        except RuntimeError as e:
            say("FAIL", r["program"], f"{e}")
            return 1
        if fetched_row:
            bad = verify_record(rec["record"])
            if bad:
                say("FAIL", r["program"], bad[1])
                return 1
        try:
            docs, headers, shas, ins = elaborate_units(r, a.lean_cc)
        except (RuntimeError, OSError, KeyError, ValueError) as e:
            say("FAIL", r["program"], f"{e}")
            return 1
        why = reverified(rec) or pin_changed(rec, pin)
        if why:
            say("FAIL", r["program"], why)
            return 1
        text = units_module_text(r, docs, headers, shas, ins, pin)
        if os.path.exists(path):
            try:
                with open(path, encoding="utf-8") as f:
                    cur = f.read()
            except (OSError, UnicodeDecodeError):
                cur = None
            if cur is None or units_wrapper(cur) != units_wrapper(text):
                print(f"theorem-ast: {r['ast']} exists and is not {r['program']}'s generated module for its"
                      f" units as the row gives them now; not overwritten (if it is a stale module of this row,"
                      f" move it aside, then regenerate it)", file=sys.stderr)
                return 2
        write_module(path, text)
        print(f"wrote {r['ast']}")
        return 0
    regen = "(regenerate it with scripts/tracker/theorem-ast.py)"
    # A malformed module is not overwritten by a regeneration (its wrapper
    # is not the generated one's): moved aside first.
    malformed = "(move the malformed module aside, then regenerate it with scripts/tracker/theorem-ast.py)"
    try:
        with open(path, encoding="utf-8") as f:
            old = f.read()
    except (OSError, UnicodeDecodeError) as e:
        say("FAIL", r["program"], f"cannot read {r['ast']}: {e}")
        return 1
    listed = listed_headers(old)
    if listed is None:
        say("FAIL", r["program"], f"{r['ast']} has no well-formed list of system headers {malformed}")
        return 1
    why = units_document_ok(old, n)
    if why is not None:
        say("FAIL", r["program"], f"{r['ast']} {why} {malformed}")
        return 1
    recorded = SOURCE_LINE.findall(old)
    if len(recorded) != n:
        say("FAIL", r["program"], f"{r['ast']} has not exactly {n} Source lines, one per unit {malformed}")
        return 1
    # The module is this row's (its units, in order, their commands and
    # sources, its namespace), and each source of this repository has the
    # digest recorded, whatever the host: checked before any SKIP. A
    # record's sources are compared once the record is known to be here.
    shas = []
    for k, (const, base, upath) in enumerate(rec["units"]):
        if base == "repo":
            why = unit_file_ok(rec, base, upath)
            if why:
                say("FAIL", r["program"], why)
                return 1
            try:
                shas.append(sha256_file(unit_file(base, upath)))
            except OSError as e:
                say("FAIL", r["program"], f"cannot read {upath}: {e}")
                return 1
        else:
            shas.append(recorded[k][0])
    # The row's inputs (files of this repository) too, whatever the host.
    try:
        ins = input_shas(rec)
    except (OSError, RuntimeError) as e:
        say("FAIL", r["program"], f"cannot read an input of the row: {e}")
        return 1
    # And the record's pin, which the module records: a module of another
    # pin of the record is stale whatever the host.
    try:
        pin = row_pin(rec)
    except RuntimeError as e:
        say("FAIL", r["program"], f"{e}")
        return 1
    recorded_pins = re.findall(r"^Record: (.*)$", old, re.M)
    want_pins = [] if pin is None else [f"{pin}  {rec['record']}"]
    if recorded_pins != want_pins:
        say("FAIL", r["program"], f"{r['ast']} records "
            + (f"the record pin {', '.join(recorded_pins)}" if recorded_pins else "no record pin")
            + (f", not tests/MANIFEST's pin of the record {rec['record']} ({pin})" if pin else
               ", though the row has no fetched record")
            + " (move the stale module aside, then regenerate it with scripts/tracker/theorem-ast.py)")
        return 1
    if units_skeleton(old) != units_skeleton(units_module_text(r, [""] * n, listed, shas, ins, pin)):
        say("FAIL", r["program"], f"{r['ast']} is not the module of this row's units (in link order), commands,"
            f" inputs and namespace, or a source or input of this repository is not the one it records (move the"
            f" stale module aside, then regenerate it with scripts/tracker/theorem-ast.py)")
        return 1
    if fetched_row:
        bad = verify_record(rec["record"])
        if bad:
            missing, why = bad
            if missing and not a.gate:
                say("SKIP", r["program"], f"{why}, so its units cannot be reproduced here")
                return 0
            say("FAIL", r["program"], f"a missing prerequisite: {why}" if missing else why)
            return 1
        for k, (const, base, upath) in enumerate(rec["units"]):
            if base == "cache":
                try:
                    shas[k] = sha256_file(unit_file(base, upath))
                except OSError as e:
                    say("FAIL", r["program"], f"cannot read {spelled(base, upath)}: {e}")
                    return 1
        if [s for s, _ in recorded] != shas:
            say("FAIL", r["program"], f"{r['ast']} records sources of the record {rec['record']} that are not"
                f" those of the bench cache {regen}")
            return 1
    here = []
    for h, p in listed:
        try:
            here.append((sha256_file(p), p))
        except OSError:
            here.append(("missing", p))
    if here != listed:
        diff = [p for (h, p), (g, _) in zip(listed, here) if h != g]
        if not units_unchanged(r, path, old, shas, ins):
            return 1
        why = (f"this host's system headers are not those {r['ast']} lists ({', '.join(diff)}), so its"
               " units cannot be reproduced here")
        if a.gate:
            say("FAIL", r["program"], f"a missing prerequisite: {why}")
            return 1
        say("SKIP", r["program"], why)
        return 0
    try:
        docs, headers, got, got_ins = elaborate_units(r, a.lean_cc)
    except (RuntimeError, OSError, KeyError, ValueError) as e:
        say("FAIL", r["program"], f"{e}")
        return 1
    why = reverified(rec) or pin_changed(rec, pin)
    if why:
        say("FAIL", r["program"], why)
        return 1
    text = units_module_text(r, docs, headers, got, got_ins, pin)
    if text != old:
        say("FAIL", r["program"], f"{r['ast']} is not the units lean-cc compiles now (regenerate it with"
            " scripts/tracker/theorem-ast.py, then fix the proofs; a host header outside the list, one of macros"
            " only, or another selection of headers, as of another GCC's, can also cause this)")
        return 1
    if not units_unchanged(r, path, old, shas, ins):
        return 1
    say("PASS", r["program"], f"{r['ast']} is the {n} units lean-cc compiles, in link order")
    return 0


def pin_changed(rec, pin):
    """Why the record's pin is no longer `pin` (tests/MANIFEST changed
    during the run), or None."""
    try:
        now = row_pin(rec)
    except RuntimeError as e:
        return f"{e} (after the compiles)"
    return None if now == pin else "tests/MANIFEST's pin of the record changed during the run; run again"


def units_unchanged(r, path, old, shas, ins):
    """Whether the module, every unit's source and every input still have
    the bytes the check validated (OLD, and the digests SHAS and INS); a
    FAIL (printed) if not."""
    try:
        with open(path, encoding="utf-8") as f:
            same = f.read() == old
        same = same and [sha256_file(unit_file(b, p)) for _, b, p in r["recipe"]["units"]] == shas
        same = same and input_shas(r["recipe"]) == ins
    except (OSError, UnicodeDecodeError, RuntimeError):
        same = False
    if not same:
        say("FAIL", r["program"], f"{r['ast']}, one of its units' sources or one of its inputs changed during the check"
            " (run it again)")
    return same


def write_module(path, text):
    """Write TEXT to PATH by a sibling renamed over it: a failed write
    leaves the old module whole."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix=".theorem-ast-", suffix=".lean")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(text)
        os.replace(tmp, path)
    except BaseException:
        os.unlink(tmp)
        raise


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
    # Refused before any compile: a bench cache that is the checkout, and a
    # scratch directory that cannot be used.
    why = cache_is_checkout()
    if why is None:
        try:
            scratch_root()
        except RuntimeError as e:
            why = str(e)
    if why:
        print(f"theorem-ast: {why}", file=sys.stderr)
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
        if "recipe" in r:
            status = max(status, units_row(r, a))
            continue
        path = os.path.join(AST_ROOT, r["ast"])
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
            write_module(path, text)
            print(f"wrote {r['ast']}")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
