# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theoremrows.py: the rows of scripts/tracker/theorems.toml,
validated once for its three readers (theorem-ast.py, theorem-proofs.py and
generate.py; docs/TRACKER.md, Theorems).

`load(path, programs_path)` returns the rows of the table, or raises
ValueError with the reason: the table holds `[[theorem]]` rows and nothing
else; each row has exactly the keys `program` (a program of programs.toml),
`namespace` (a Lean name), `ast` and `file` (repository-relative `.lean`
paths), `statements` (two Lean names, the C theorem's,
then the machine-code corollary's), `summary` (the page's statement of the
fact in words: one line of at most SUMMARY_MAX printable characters, not
starting or ending with whitespace) and, optionally, `proofs` (two Lean
names, in the same order; omitted until they are proved), `world` (the
`.lean` module defining the row's `world : Common.World`), `libc` (the
library functions the world installs, distinct names of LIBFNS; without
`world` only `["putchar"]`, the default), and `math` and `fact` (the
module of the featured fact and its theorem's Lean name, both or neither;
docs/design/TRACKER-THEOREMS.md sections 3.6 and 10.1); no two rows share a
program, namespace, ast module, file, world or math module, and no module
is two of a row's or two rows' ast, file, world and math.

A row with `kind = "general"` (the only value `kind` takes; a row without
it is a sample row) states a theorem not of one run, about the inputs of
its program that its proposition says: its `ast` module is generated and checked as a sample row's,
its `statements` are one or two distinct Lean names (the C theorem's,
then, optionally, the machine-code corollary's), and it has none of
`proofs`, `world`, `libc`, `math` and `fact` (its world may depend on the
input). This loader checks only the row's own fields: that each statement
is listed in scripts/main-statements.txt and of its place's form is
theorem-proofs.py's check, and its proof, if any, scripts/check-axioms.sh's
(or, for one in another repository, scripts/tracker/external-check.py's).
Each returned row also has `kind` ("sample" or "general") and `libc`
(resolved; empty for a general row).
"""
import hashlib
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tomlsubset  # noqa: E402

PROGRAM = re.compile(r"[a-z0-9][a-z0-9-]*")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")
LEAN_FILE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*\.lean")
REQUIRED = {"program", "namespace", "ast", "file", "statements", "summary"}
KEYS = REQUIRED | {"proofs", "world", "libc", "math", "fact", "kind"}
# A general row's kind, and the keys of a sample row's fixed run that a
# general row does not have.
GENERAL = "general"
SAMPLE_ONLY = ("proofs", "world", "libc", "math", "fact")
GENERAL_STATEMENTS = (1, 2)
# The library functions a world may install (Common.LibFn's constructors,
# by their C names).
LIBFNS = ("putchar", "printf", "puts", "fputs", "getchar", "malloc", "calloc", "free",
          "memcpy", "memset", "strlen", "exit")
DEFAULT_LIBC = ["putchar"]
STATEMENTS = 2
SUMMARY_MAX = 120


# A workload define of a theorem's program: `-DNAME`, `-DNAME=VALUE` or
# `-UNAME`, joined to its operand. Nothing else (an optimisation level, a
# dialect, an include directory) changes the unit, whose command fixes
# -O1 and -std=gnu17 (theorem-ast.py).
MACRO_OPTION = re.compile(r"-D[A-Za-z_][A-Za-z0-9_]*(=.*)?|-U[A-Za-z_][A-Za-z0-9_]*", re.S)


def programs(programs_path):
    """{name: row} of programs.toml; ValueError if a row has no name or
    two rows share one (collect.py refuses that table too)."""
    with open(programs_path, encoding="utf-8") as f:
        rows = tomlsubset.loads(f.read()).get("program", [])
    out = {}
    for p in rows:
        name = p.get("name") if isinstance(p, dict) else None
        if not isinstance(name, str):
            raise ValueError(f"{programs_path}: a [[program]] row has no name")
        if name in out:
            raise ValueError(f"{programs_path}: two [[program]] rows are named {name!r}")
        out[name] = p
    return out


def workload_recipe(name, p, ws):
    """(source, defines) of the programs.toml row `p` (of program `name`)
    built from a bench/run.py workload (`ws`: bench/run.py's workloads,
    by name): it names exactly one, a known one, of one source of this
    repository, with no include directories, no FLAGS_STR, no libraries
    (the plain recipe generate.py's attachment requires) and defines of
    MACRO_OPTION's form only (no -O, no -std: those collect.py and the
    replay fix). ValueError otherwise. The one rule the replay
    (theorem-ast.py) and the proof checker (theorem-proofs.py) apply."""
    bench = p.get("bench")
    if not (isinstance(bench, list) and len(bench) == 1 and isinstance(bench[0], str) and bench[0] in ws):
        raise ValueError(f"{name}: not a program of programs.toml built from one bench workload"
                         " or from one source of this repository")
    w = ws[bench[0]]
    srcs, defs = w.get("srcs"), w.get("defs", [])
    one = (isinstance(srcs, list) and len(srcs) == 1 and isinstance(srcs[0], (list, tuple)) and len(srcs[0]) == 2
           and srcs[0][0] == "repo" and isinstance(srcs[0][1], str) and srcs[0][1]
           and not os.path.isabs(srcs[0][1]) and ".." not in srcs[0][1].split("/"))
    if not one or w.get("incs") or w.get("flags_str") or w.get("libs"):
        raise ValueError(f"{name}: its workload is not one source of this repository (a relative path with no"
                         " '..') with defines only (no include directories, FLAGS_STR or libraries)")
    if not (isinstance(defs, list) and all(isinstance(d, str) and MACRO_OPTION.fullmatch(d) for d in defs)):
        bad = [d for d in defs if not (isinstance(d, str) and MACRO_OPTION.fullmatch(d))] if isinstance(defs, list) else [defs]
        raise ValueError(f"{name}: its workload's defs give {bad[0]!r}, which is not a define (-DNAME, -DNAME=VALUE)"
                         " or an undefine (-UNAME) joined to its operand; the unit's level and dialect are fixed")
    return srcs[0][1], list(defs)


# A row of several units (docs/design/TRACKER-THEOREMS.md sections 3.6
# and 7): the keys its programs.toml row may have, beyond those of the
# one-source classic (theorem-ast.py's REPO_KEYS), each giving its units,
# their include directories or defines, or a page field (driver_calls).
# Any other key (a generation step, libraries) is absent or an empty list.
UNITS_KEYS = {"name", "title", "kind", "record", "root", "srcs", "repo_srcs", "incs", "repo_incs", "defs", "link",
              "run", "witness", "args", "stdin", "unset_env", "inputs", "bench_sized", "driver_calls"}
# A unit's constant in its row's program module: its source's name without
# `.c`, which must be a plain Lean identifier.
UNIT_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
RECORD = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")


def several_units(p):
    """Whether the programs.toml row `p` is a row of several units: no
    bench workload, and its srcs and repo_srcs name two or more sources
    together. Its program module holds one constant per unit (units_recipe);
    a row of one unit is a workload's or a one-source classic's, whose
    module holds `program`."""
    if not isinstance(p, dict) or "bench" in p:
        return False
    return sum(len(p[k]) for k in ("srcs", "repo_srcs") if isinstance(p.get(k), list)) >= 2


def _rel(name, what, path):
    """`path` normalized, if it is a relative path with no '..' component
    (the kernel applies one after the symbolic links before it, so a
    spelling with one can name another file than the one collect.py
    compiles); ValueError otherwise."""
    if not (isinstance(path, str) and path and not os.path.isabs(path) and ".." not in path.split("/")
            and "\0" not in path):
        raise ValueError(f"{name}: its {what} {path!r} is not a relative path with no '..' component (nor a NUL)")
    return os.path.normpath(path)


def units_recipe(name, p):
    """The units of the programs.toml row `p` (of program `name`), a row of
    several units (several_units), as collect.py compiles and links them:
    {"record", "units": [(constant, base, path)], "incs": [(base, path)],
    "defs", "inputs": [(base, path)]}, `base` "repo" (a path in this
    repository) or "cache" (a path in the bench cache, under the row's
    record); the inputs are its `inputs`, files of this repository, each
    normalized path once. The units are its srcs, under
    its root, then its repo_srcs, in that order (collect.py's link order);
    the include directories its repo_incs, then its incs under its root;
    the defines its defs, each of MACRO_OPTION's form (no level, no
    dialect). Each unit's constant is its source's name without `.c`, a
    plain Lean identifier, and no two units share one. ValueError if the
    row is not of that form (a generation step, libraries, or a key that
    is none of UNITS_KEYS and not an empty list). The one rule the replay
    (theorem-ast.py), the proof checker (theorem-proofs.py) and the page
    (generate.py) apply. A row run through a driver (repo_srcs) needs
    collect.py's nonblank driver_calls, and no path it returns (source,
    include directory, input) or define holds a NUL; its stdin is not
    checked here (theorem-proofs.py reads it)."""
    if not several_units(p):
        raise ValueError(f"{name}: not a row of several units (no bench, two or more of srcs and repo_srcs)")
    extra = sorted(k for k in set(p) - UNITS_KEYS if p[k] != [])
    if extra:
        raise ValueError(f"{name}: a row of several units has no {', '.join(extra)} (only {sorted(UNITS_KEYS)})")
    record, root = p.get("record"), p.get("root")
    if not (isinstance(record, str) and RECORD.fullmatch(record)):
        raise ValueError(f"{name}: its record {record!r} is not a record's name")
    root = _rel(name, "root", root)
    # collect.py reads a fetched row's sources from $BENCH_CACHE/ROOT, and
    # bench/fetch.sh fetches the record into $BENCH_CACHE/RECORD.
    if record != "repo" and not (root == record or root.startswith(record + "/")):
        raise ValueError(f"{name}: its root {root!r} is not in its record {record!r}")
    base = "repo" if record == "repo" else "cache"
    lists = {}
    for k in ("srcs", "repo_srcs", "incs", "repo_incs", "defs", "inputs"):
        v = p.get(k, [])
        if not (isinstance(v, list) and all(isinstance(x, str) for x in v)):
            raise ValueError(f"{name}: its {k} is not a list of strings")
        lists[k] = v
    units = ([(base, _rel(name, "source", os.path.join(root, s))) for s in lists["srcs"]]
             + [("repo", _rel(name, "source", s)) for s in lists["repo_srcs"]])
    incs = ([("repo", _rel(name, "include directory", i)) for i in lists["repo_incs"]]
            + [(base, _rel(name, "include directory", os.path.join(root, i))) for i in lists["incs"]])
    bad = [d for d in lists["defs"] if not MACRO_OPTION.fullmatch(d) or "\0" in d]
    if bad:
        raise ValueError(f"{name}: its defs give {bad[0]!r}, which is not a define (-DNAME, -DNAME=VALUE) or an"
                         " undefine (-UNAME) joined to its operand; the unit's level and dialect are fixed")
    # A run through a driver of this repository (repo_srcs) says what the
    # driver calls, as collect.py requires of the row.
    dc = p.get("driver_calls")
    if p.get("run") and lists["repo_srcs"] and not (isinstance(dc, str) and dc.strip()):
        raise ValueError(f"{name}: a row run through a driver (repo_srcs) needs driver_calls, a nonblank string"
                         " (collect.py)")
    out = []
    for b, path in units:
        stem, ext = os.path.splitext(os.path.basename(path))
        if ext != ".c" or not UNIT_NAME.fullmatch(stem):
            raise ValueError(f"{name}: its unit {path!r} is not named NAME.c, NAME a Lean identifier (the unit's"
                             " constant)")
        if any(stem == c for c, _, _ in out):
            raise ValueError(f"{name}: two of its units are named {stem!r} (each unit's constant is its name)")
        out.append((stem, b, path))
    # The files of this repository its run reads, or a unit includes or
    # finds by a lookup (a header of declarations too), other than its
    # units (`inputs`): collect.py records their digests beside the
    # units', and the program module lists them (theorem-ast.py's Input
    # lines; its replay refuses an undeclared one a unit reads).
    # (A spelling ending in `/` or `/.` names a directory's entry, so
    # normalizing it away could name a file collect.py cannot open.)
    bad = [i for i in lists["inputs"] if i.endswith(("/", "/.")) or i == "."]
    if bad:
        raise ValueError(f"{name}: its input {bad[0]!r} ends in '/' or '/.' (a directory's name, not a file's)")
    inputs = [("repo", _rel(name, "input", i)) for i in lists["inputs"]]
    if len(set(inputs)) != len(inputs):
        raise ValueError(f"{name}: its inputs name a file twice")
    return {"record": record, "units": out, "incs": incs, "defs": list(lists["defs"]), "inputs": inputs}


# The keys of a tests/MANIFEST record that can fix its files, a
# conservative set (bench/fetch.sh's verification of a fetched record
# uses fetch, unpack and select, and checks kind; file, exclude and tree
# are the other records' forms): the record's pin. The others (upstream,
# revision, licence, notes) are prose.
PIN_KEYS = ("kind", "fetch", "unpack", "select", "file", "exclude", "tree")


def record_pin(manifest_text, record):
    """The SHA-256 of the record `record`'s pin in the tests/MANIFEST text
    `manifest_text`: its lines of PIN_KEYS, in order, each `key: value`
    as written, joined by newlines (parsed as bench/fetch.sh parses it: a
    comment or blank line skipped, `[name]` a heading); None if the
    manifest names no such record. A module of several units of a fetched
    record records it (theorem-ast.py's Record line), so a module of
    another pin of the record (another header at the same path) is
    stale."""
    cur, found, lines = None, False, []
    for line in manifest_text.split("\n"):
        if re.match(r"^\s*#", line) or not line.strip():
            continue
        m = re.match(r"^\[([a-z0-9-]+)\]\s*$", line)
        if m:
            cur = m.group(1)
            found = found or cur == record
            continue
        if cur == record:
            key = line.split(": ", 1)[0]
            if key in PIN_KEYS:
                lines.append(line)
    return hashlib.sha256("\n".join(lines).encode("utf-8")).hexdigest() if found else None


# A program module's doc-comment metadata (theorem-ast.py writes it,
# generate.py reads it): a backslash before `\\`, `/` and `-` (so the text
# can neither close nor open a Lean block comment) and each character
# str.splitlines breaks a line at written `\\uXXXX`.
LINE_BREAKS = "\n\r\x0b\x0c\x1c\x1d\x1e\x85\u2028\u2029"
COMMENT_ESC = {"\\": "\\\\", **{c: f"\\u{ord(c):04x}" for c in LINE_BREAKS}}
COMMENT_UNESC = re.compile(r"\\(u[0-9a-f]{4}|.)", re.S)


def comment(text):
    out = "".join(COMMENT_ESC.get(c, c) for c in text)
    return out.replace("-/", "-\\/").replace("/-", "/\\-")


def uncomment(text):
    return COMMENT_UNESC.sub(lambda m: chr(int(m.group(1)[1:], 16)) if len(m.group(1)) == 5 else m.group(1), text)


def encoded(text):
    """Whether `text` is metadata exactly as comment writes it: read back
    and written again, byte for byte (an older generator's, or a stray
    `\\-`, would be misread)."""
    return comment(uncomment(text)) == text


def names(v, n):
    return isinstance(v, list) and len(v) == n and all(isinstance(x, str) and LEAN_NAME.fullmatch(x) for x in v)


def load(path, programs_path, text=None):
    """The rows of the table at PATH; with TEXT, of the table TEXT, the
    bytes a caller read from PATH once (generate.py compares the same
    bytes with a revision)."""
    try:
        if text is None:
            with open(path, encoding="utf-8") as f:
                text = f.read()
        doc = tomlsubset.loads(text)
        progs = set(programs(programs_path))
    except (OSError, UnicodeDecodeError, ValueError, AttributeError) as e:
        raise ValueError(f"{path}: {e}") from e
    if set(doc) != {"theorem"} or not isinstance(doc["theorem"], list):
        raise ValueError(f"{path}: the table must hold [[theorem]] rows and nothing else, not {sorted(doc)}")
    rows = doc["theorem"]
    for r in rows:
        prog = r.get("program") if isinstance(r, dict) else None
        if not isinstance(r, dict) or set(r) - KEYS or not REQUIRED <= set(r):
            raise ValueError(f"{path}: {prog!r}: a row has the keys {sorted(REQUIRED)}, and optionally"
                             f" {sorted(KEYS - REQUIRED)}, and no other")
        if not (isinstance(prog, str) and PROGRAM.fullmatch(prog) and prog in progs):
            raise ValueError(f"{path}: {prog!r}: not a program of programs.toml")
        general = "kind" in r
        if general and r["kind"] != GENERAL:
            raise ValueError(f"{path}: {prog}: kind, if given, is {GENERAL!r}, not {r['kind']!r}")
        if general:
            extra = [k for k in SAMPLE_ONLY if k in r]
            if extra:
                raise ValueError(f"{path}: {prog}: a general row has no {', '.join(extra)} (none of"
                                 f" {', '.join(SAMPLE_ONLY)}: its world may depend on the input, and its proof is"
                                 " checked through scripts/main-statements.txt)")
        if not (isinstance(r["namespace"], str) and LEAN_NAME.fullmatch(r["namespace"])):
            raise ValueError(f"{path}: {prog}: bad namespace {r['namespace']!r}")
        for k in ("ast", "file", "world", "math"):
            if k in r and not (isinstance(r[k], str) and LEAN_FILE.fullmatch(r[k])):
                raise ValueError(f"{path}: {prog}: bad {k} {r[k]!r}")
        if ("math" in r) != ("fact" in r):
            raise ValueError(f"{path}: {prog}: math and fact are given together or not at all")
        if "fact" in r and not (isinstance(r["fact"], str) and LEAN_NAME.fullmatch(r["fact"])):
            raise ValueError(f"{path}: {prog}: bad fact {r['fact']!r}")
        if "libc" in r:
            lc = r["libc"]
            if not (isinstance(lc, list) and lc and all(isinstance(x, str) and x in LIBFNS for x in lc)
                    and len(set(lc)) == len(lc)):
                raise ValueError(f"{path}: {prog}: libc must be a non-empty list of distinct names of {list(LIBFNS)},"
                                 f" not {lc!r}")
            if "world" not in r and lc != DEFAULT_LIBC:
                raise ValueError(f"{path}: {prog}: a row without a world installs putchar only (libc {DEFAULT_LIBC})")
        if general and not (any(names(r["statements"], n) for n in GENERAL_STATEMENTS)
                            and len(set(r["statements"])) == len(r["statements"])):
            raise ValueError(f"{path}: {prog}: a general row's statements must be 1 or 2 distinct Lean names, the C"
                             " theorem's, then, optionally, the corollary's")
        if not general and not names(r["statements"], STATEMENTS):
            raise ValueError(f"{path}: {prog}: statements must be {STATEMENTS} Lean names, the C theorem's,"
                             " then the corollary's")
        summ = r["summary"]
        if not (isinstance(summ, str) and summ and summ == summ.strip() and len(summ) <= SUMMARY_MAX
                and summ.isprintable()):
            raise ValueError(f"{path}: {prog}: summary must be one line of at most {SUMMARY_MAX} printable"
                             f" characters, not starting or ending with whitespace, not {summ!r}")
        if "proofs" in r and not names(r["proofs"], STATEMENTS):
            raise ValueError(f"{path}: {prog}: proofs, if given, must be {STATEMENTS} Lean names, one per statement")
    for k in ("program", "namespace"):
        vals = [r[k] for r in rows]
        if len(set(vals)) != len(vals):
            raise ValueError(f"{path}: two rows share a {k}")
    # Every module named once over the table: an ast module, a statements
    # file, a world or a math module of one row is none of the others,
    # and no other row's.
    seen = {}
    for r in rows:
        for k, m in [(k, r[k]) for k in ("ast", "file", "world", "math") if k in r]:
            if m in seen:
                raise ValueError(f"{path}: {r['program']}: its {k} {m} is also {seen[m]}")
            seen[m] = f"{r['program']}'s {k}"
    return [dict(r, kind=r.get("kind", "sample"), proofs=list(r.get("proofs", [])),
                 libc=[] if "kind" in r else list(r.get("libc", DEFAULT_LIBC))) for r in rows]
