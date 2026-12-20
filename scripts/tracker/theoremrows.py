# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/theoremrows.py: the rows of scripts/tracker/theorems.toml,
validated once for its three readers (theorem-ast.py, theorem-proofs.py and
generate.py; docs/TRACKER.md, Theorems).

`load(path, programs_path)` returns the rows of the table, or raises
ValueError with the reason: the table holds `[[theorem]]` rows and nothing
else; each row has exactly the keys `program` (a program of programs.toml),
`namespace` (a Lean name), `ast` and `file` (repository-relative `.lean`
paths), `statements` (two Lean names, the C theorem's, then the machine-code
corollary's), `summary` (the page's statement of the fact in words: one line
of at most SUMMARY_MAX printable characters, not starting or ending with
whitespace) and, optionally, `proofs` (two Lean names, in the same order; omitted
until they are proved); no two rows share a program, namespace, ast or file,
and no row's ast is a statements file.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tomlsubset  # noqa: E402

PROGRAM = re.compile(r"[a-z0-9][a-z0-9-]*")
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*")
LEAN_FILE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(/[A-Za-z_][A-Za-z0-9_]*)*\.lean")
KEYS = {"program", "namespace", "ast", "file", "statements", "summary", "proofs"}
STATEMENTS = 2
SUMMARY_MAX = 120


def names(v, n):
    return isinstance(v, list) and len(v) == n and all(isinstance(x, str) and LEAN_NAME.fullmatch(x) for x in v)


def load(path, programs_path):
    try:
        with open(path, encoding="utf-8") as f:
            doc = tomlsubset.loads(f.read())
        with open(programs_path, encoding="utf-8") as f:
            progs = {p.get("name") for p in tomlsubset.loads(f.read()).get("program", [])
                     if isinstance(p, dict) and isinstance(p.get("name"), str)}
    except (OSError, UnicodeDecodeError, ValueError, AttributeError) as e:
        raise ValueError(f"{path}: {e}") from e
    if set(doc) != {"theorem"} or not isinstance(doc["theorem"], list):
        raise ValueError(f"{path}: the table must hold [[theorem]] rows and nothing else, not {sorted(doc)}")
    rows = doc["theorem"]
    for r in rows:
        prog = r.get("program") if isinstance(r, dict) else None
        if not isinstance(r, dict) or set(r) - KEYS or not KEYS - {"proofs"} <= set(r):
            raise ValueError(f"{path}: {prog!r}: a row has exactly the keys {sorted(KEYS)} (proofs optional)")
        if not (isinstance(prog, str) and PROGRAM.fullmatch(prog) and prog in progs):
            raise ValueError(f"{path}: {prog!r}: not a program of programs.toml")
        if not (isinstance(r["namespace"], str) and LEAN_NAME.fullmatch(r["namespace"])):
            raise ValueError(f"{path}: {prog}: bad namespace {r['namespace']!r}")
        for k in ("ast", "file"):
            if not (isinstance(r[k], str) and LEAN_FILE.fullmatch(r[k])):
                raise ValueError(f"{path}: {prog}: bad {k} {r[k]!r}")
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
    for k in ("program", "namespace", "ast", "file"):
        vals = [r[k] for r in rows]
        if len(set(vals)) != len(vals):
            raise ValueError(f"{path}: two rows share a {k}")
    if any(r["ast"] == q["file"] for r in rows for q in rows):
        raise ValueError(f"{path}: a row's ast is a statements file")
    return [dict(r, proofs=list(r.get("proofs", []))) for r in rows]
