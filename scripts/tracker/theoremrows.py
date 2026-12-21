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
is two of a row's or two rows' ast, file, world and math. Each returned
row also has `libc` (resolved).
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tomlsubset  # noqa: E402

PROGRAM = re.compile(r"[a-z0-9][a-z0-9-]*")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")
LEAN_FILE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*\.lean")
REQUIRED = {"program", "namespace", "ast", "file", "statements", "summary"}
KEYS = REQUIRED | {"proofs", "world", "libc", "math", "fact"}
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
        if not names(r["statements"], STATEMENTS):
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
    return [dict(r, proofs=list(r.get("proofs", [])), libc=list(r.get("libc", DEFAULT_LIBC))) for r in rows]
