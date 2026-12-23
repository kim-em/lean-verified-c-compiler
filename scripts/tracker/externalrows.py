# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/externalrows.py: the entries of scripts/tracker/externals.toml
and their check records in scripts/tracker/externals-results.json, validated
once for their readers: scripts/check-axioms.sh (`--check`), the checker
scripts/tracker/external-check.py and the page, generate.py
(docs/design/EXTERNAL-PROOFS.md).

An entry says that a theorem of another repository proves one of this
repository's statements. `load(path, programs_path, external_list)` returns
the entries, or raises ValueError with the reason: the table holds
`[[external]]` rows and nothing else; each row has exactly the keys

  name              the entry's key (lower-case letters, digits and `-`);
  statement         the statement's Lean name;
  statement_module  its module;
  summary           the page's statement of the fact in words (one line of at
                    most SUMMARY_MAX printable characters, no outer spaces);
  programs          the programs of programs.toml whose rows show it (one or
                    more, distinct);
  repo              the external repository, `https://github.com/OWNER/NAME`;
  commit            its commit that proves it (40 lower-case hex digits; a
                    branch or tag moves, so it is refused);
  theorem           the theorem's Lean name, in that repository;
  theorem_module    its module;
  theorem_file      its file there, THEOREM_MODULE's path from the repository's
                    root plus `.lean` (the only layout accepted), for the
                    page's link;
  licence           the repository's licence, one of LICENCES (SPDX);

no two rows share a name or a statement; no row's statement elides a body
(tests/statement-deps/elided.txt: its truth could change with its listing
unchanged); and the statements of the rows are
exactly those of scripts/main-external.txt (`MODULE NAME` lines), each with
its module, and each of those is a statement of scripts/main-statements.txt
with that module (so statement-deps.sh keeps its golden file).
(scripts/check-axioms.sh checks, besides, that none is proved in this
repository or listed as unproved.)

`load_results(path, entries)` returns {name: record} of the check records,
or raises ValueError: a JSON object whose keys are entry names, each a
record with exactly the keys of RECORD_KEYS (see check_record).

`status(entry, record, golden)` is what the page shows: "current",
"stale", "failed" or "unchecked", with a reason, decided from the record
and the bytes of the statement's golden file (tests/statement-deps/) of
the page's checkout, so the page rebuilds nothing.
"""
import datetime
import hashlib
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import theoremrows  # noqa: E402
import tomlsubset  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
EXTERNALS = os.path.join(HERE, "externals.toml")
RESULTS = os.path.join(HERE, "externals-results.json")
PROGRAMS = os.path.join(HERE, "programs.toml")
EXTERNAL_LIST = os.path.join(REPO, "scripts", "main-external.txt")
STATEMENTS = os.path.join(REPO, "scripts", "main-statements.txt")
ELIDED = os.path.join(REPO, "tests", "statement-deps", "elided.txt")
GOLDEN = os.path.join(REPO, "tests", "statement-deps")

NAME = re.compile(r"[a-z0-9][a-z0-9-]*")
LEAN_NAME = theoremrows.LEAN_NAME
REPO_URL = re.compile(r"https://github\.com/[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9._-]+")
COMMIT = re.compile(r"[0-9a-f]{40}")
SHA256 = re.compile(r"[0-9a-f]{64}")
# The licences a row may name (SPDX identifiers).
LICENCES = frozenset(("Apache-2.0", "MIT", "BSD-2-Clause", "BSD-3-Clause", "ISC", "MPL-2.0", "LGPL-2.1-only",
                      "LGPL-2.1-or-later", "LGPL-3.0-only", "LGPL-3.0-or-later", "GPL-2.0-only",
                      "GPL-2.0-or-later", "GPL-3.0-only", "GPL-3.0-or-later", "CC0-1.0", "Unlicense"))
TOOLCHAIN = re.compile(r"[A-Za-z0-9._/:+-]+")
CHECKED_AT = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z")
KEYS = ("name", "statement", "statement_module", "summary", "programs", "repo", "commit", "theorem",
        "theorem_module", "theorem_file", "licence")
SUMMARY_MAX = theoremrows.SUMMARY_MAX
STANDARD_AXIOMS = ("Classical.choice", "Quot.sound", "propext")
IDENTITY = ("repo", "commit", "theorem", "theorem_module", "theorem_file", "statement", "statement_module")
RECORD_KEYS = IDENTITY + ("lvcc_commit", "toolchain", "checked_at", "verdict",
               "reason", "axioms", "statement_listing_sha256", "kernel_rechecked")
# Duplicate keys (a hand-merged file) are refused, not resolved.


def _no_duplicates(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError(f"key {k!r} given twice")
        d[k] = v
    return d
REASON_MAX = 300


# The one grammar of the statement lists' lines, as scripts/main-theorems.sh's
# `read -r` reads them: lines end at `\n` only, fields are separated by
# runs of spaces and tabs, and any other character is a field's. A line
# holding any other whitespace or control character (a `\r` of a CRLF
# line, a non-breaking space) is refused, so no reader takes it otherwise.
LIST_SEP = re.compile(r"[ \t]+")


def read_list(path):
    """The (module, name) pairs of a statement list (scripts/main-*.txt):
    each line not blank and whose first field does not start with `#` is
    two fields (LIST_SEP's grammar). Only the shape is checked
    (scripts/main-theorems.sh checks the lists themselves); ValueError on
    a line of another shape or with another whitespace or control
    character, or a name given twice. Read by the tracker's
    theorem-proofs.py too."""
    out = []
    with open(path, encoding="utf-8", newline="") as f:
        text = f.read()
    for i, line in enumerate(text.split("\n"), 1):
        bad = [c for c in line if c not in " \t" and (c.isspace() or not c.isprintable())]
        if bad:
            raise ValueError(f"{path}:{i}: a line with the character {bad[0]!r}, which scripts/main-theorems.sh"
                             " does not read as these lists' readers do (fields are separated by spaces and tabs)")
        w = [x for x in LIST_SEP.split(line) if x]
        if not w or w[0].startswith("#"):
            continue
        if len(w) != 2:
            raise ValueError(f"{path}:{i}: malformed line (want MODULE NAME): {line.rstrip()!r}")
        if any(n == w[1] for _, n in out):
            raise ValueError(f"{path}:{i}: {w[1]} listed twice")
        out.append((w[0], w[1]))
    return out


def elided_statements(path):
    """The statements the elision file (tests/statement-deps/elided.txt,
    lines `THEOREM CONSTANT`) elides something for."""
    out = set()
    with open(path, encoding="utf-8") as f:
        for line in f:
            w = line.split("#", 1)[0].split()
            if w:
                out.add(w[0])
    return out


def load(path=EXTERNALS, programs_path=PROGRAMS, external_list=EXTERNAL_LIST, statements=STATEMENTS, text=None,
         elided=ELIDED):
    if text is None:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    try:
        doc = tomlsubset.loads(text)
    except ValueError as e:
        raise ValueError(f"{path}: {e}") from e
    if set(doc) - {"external"}:
        raise ValueError(f"{path}: only [[external]] tables are allowed, not {sorted(set(doc) - {'external'})}")
    rows = doc.get("external", [])
    progs = theoremrows.programs(programs_path)
    seen_names, seen_stmts, out = set(), set(), []
    for r in rows:
        if not isinstance(r, dict):
            raise ValueError(f"{path}: an [[external]] row is not a table")
        name = r.get("name")
        where = f"{path}: {name!r}"
        if set(r) != set(KEYS):
            missing, extra = sorted(set(KEYS) - set(r)), sorted(set(r) - set(KEYS))
            raise ValueError(f"{where}: " + "; ".join(
                ([f"missing keys {missing}"] if missing else []) + ([f"unknown keys {extra}"] if extra else [])))
        for k in KEYS:
            if k != "programs" and not isinstance(r[k], str):
                raise ValueError(f"{where}: {k} must be a string")
        if not NAME.fullmatch(name):
            raise ValueError(f"{where}: name must be lower-case letters, digits and '-'")
        for k in ("statement", "statement_module", "theorem", "theorem_module"):
            if not LEAN_NAME.fullmatch(r[k]):
                raise ValueError(f"{where}: {k} {r[k]!r} is not a Lean name of this table's grammar"
                                 " (ASCII letters, digits and _, dot-separated)")
        summ = r["summary"]
        if not (summ and summ == summ.strip() and len(summ) <= SUMMARY_MAX and summ.isprintable()):
            raise ValueError(f"{where}: summary must be one line of at most {SUMMARY_MAX} printable characters,"
                             " not starting or ending with whitespace")
        ps = r["programs"]
        if not (isinstance(ps, list) and ps and all(isinstance(p, str) for p in ps) and len(set(ps)) == len(ps)):
            raise ValueError(f"{where}: programs must be a non-empty list of distinct program names")
        for p in ps:
            if p not in progs:
                raise ValueError(f"{where}: program {p!r} is not in {programs_path}")
        if not REPO_URL.fullmatch(r["repo"]) or r["repo"].endswith((".git", ".")):
            raise ValueError(f"{where}: repo must be https://github.com/OWNER/NAME, not {r['repo']!r}")
        if not COMMIT.fullmatch(r["commit"]):
            raise ValueError(f"{where}: commit must be a commit, 40 lower-case hex digits (a branch or tag"
                             f" moves), not {r['commit']!r}")
        if r["theorem_file"] != r["theorem_module"].replace(".", "/") + ".lean":
            raise ValueError(f"{where}: theorem_file must be theorem_module's file at the repository's root,"
                             f" {r['theorem_module'].replace('.', '/') + '.lean'}, not {r['theorem_file']!r}")
        if r["licence"] not in LICENCES:
            raise ValueError(f"{where}: licence must be one of the SPDX identifiers {sorted(LICENCES)},"
                             f" not {r['licence']!r}")
        if name in seen_names:
            raise ValueError(f"{where}: two rows have this name")
        if r["statement"] in seen_stmts:
            raise ValueError(f"{where}: two rows name the statement {r['statement']}")
        seen_names.add(name)
        seen_stmts.add(r["statement"])
        out.append(dict(r, programs=list(ps)))
    # A statement with elided bodies is about whatever those functions are,
    # at the pin: a later body could change its truth with the listing
    # unchanged, so it is never checked externally.
    el = elided_statements(elided)
    for r in out:
        if r["statement"] in el:
            raise ValueError(f"{path}: {r['name']!r}: {r['statement']} elides bodies ({elided}), so an external"
                             " proof of it could not be compared with this revision's statement")
    listed = read_list(external_list)
    stmts = set(read_list(statements))
    for m, n in listed:
        if (m, n) not in stmts:
            raise ValueError(f"{external_list} lists {m} {n}, which {statements} does not list (with that module)")
    have = {(r["statement_module"], r["statement"]) for r in out}
    for m, n in listed:
        if (m, n) not in have:
            raise ValueError(f"{external_list} registers {m} {n}, which no row of {path} names"
                             f" (with that statement_module)")
    for m, n in sorted(have - set(listed)):
        raise ValueError(f"{path}: the row naming {n} ({m}) is not registered in {external_list}")
    return out


def check_record(where, rec):
    """Raise ValueError unless `rec` is a check record: exactly the keys of
    RECORD_KEYS; `repo`, `theorem` and `statement` as the entry has them;
    `commit` and `lvcc_commit` commits; `toolchain` a toolchain name;
    `checked_at` a UTC time `YYYY-MM-DDTHH:MM:SSZ`; `verdict` "proved" (no
    `reason`, the axioms a subset of the standard three, sorted, and the
    listing's SHA-256) or "failed" (a one-line `reason`; the axioms and the
    listing's digest as far as the check got, else empty and null);
    `kernel_rechecked` a boolean, false unless proved."""
    if not isinstance(rec, dict) or set(rec) != set(RECORD_KEYS):
        raise ValueError(f"{where}: a record has exactly the keys {list(RECORD_KEYS)}")
    for k in IDENTITY + ("toolchain", "checked_at", "verdict"):
        if not isinstance(rec[k], str):
            raise ValueError(f"{where}: {k} must be a string")
    if not REPO_URL.fullmatch(rec["repo"]) or rec["repo"].endswith((".git", ".")):
        raise ValueError(f"{where}: malformed repo {rec['repo']!r}")
    for k in ("theorem", "theorem_module", "statement", "statement_module"):
        if not LEAN_NAME.fullmatch(rec[k]):
            raise ValueError(f"{where}: malformed {k} {rec[k]!r}")
    if rec["theorem_file"] != rec["theorem_module"].replace(".", "/") + ".lean":
        raise ValueError(f"{where}: theorem_file {rec['theorem_file']!r} is not theorem_module's file")
    if not (isinstance(rec["commit"], str) and COMMIT.fullmatch(rec["commit"])):
        raise ValueError(f"{where}: commit must be 40 hex digits")
    lc = rec["lvcc_commit"]
    if not (lc is None or isinstance(lc, str) and COMMIT.fullmatch(lc)):
        raise ValueError(f"{where}: lvcc_commit must be 40 hex digits or null")
    if not (TOOLCHAIN.fullmatch(rec["toolchain"]) or rec["toolchain"] == ""):
        raise ValueError(f"{where}: malformed toolchain {rec['toolchain']!r}")
    if not CHECKED_AT.fullmatch(rec["checked_at"]):
        raise ValueError(f"{where}: checked_at must be YYYY-MM-DDTHH:MM:SSZ")
    try:
        datetime.datetime.strptime(rec["checked_at"], "%Y-%m-%dT%H:%M:%SZ")
    except ValueError as e:
        raise ValueError(f"{where}: checked_at: {e}") from e
    axs, sha, kr, why = rec["axioms"], rec["statement_listing_sha256"], rec["kernel_rechecked"], rec["reason"]
    if not (isinstance(axs, list) and all(isinstance(a, str) for a in axs) and axs == sorted(set(axs))):
        raise ValueError(f"{where}: axioms must be a sorted list of distinct names")
    if not (sha is None or isinstance(sha, str) and SHA256.fullmatch(sha)):
        raise ValueError(f"{where}: statement_listing_sha256 must be 64 hex digits or null")
    if kr is not False:
        raise ValueError(f"{where}: kernel_rechecked must be false (no check rechecks the whole environment in the kernel yet)")
    if rec["verdict"] == "proved":
        if why is not None:
            raise ValueError(f"{where}: a proved record has no reason (null)")
        if not set(axs) <= set(STANDARD_AXIOMS):
            raise ValueError(f"{where}: a proved record's axioms are within {list(STANDARD_AXIOMS)}")
        if sha is None or lc is None or not rec["toolchain"]:
            raise ValueError(f"{where}: a proved record has its lvcc commit, toolchain and listing digest")
    elif rec["verdict"] == "failed":
        if not (isinstance(why, str) and why.strip() and why.isprintable() and len(why) <= REASON_MAX):
            raise ValueError(f"{where}: a failed record has a one-line reason of at most {REASON_MAX} characters")
    else:
        raise ValueError(f"{where}: verdict must be 'proved' or 'failed'")


def load_results(path, entries):
    """{name: record} of the check records at `path` (no file: none)."""
    try:
        with open(path, encoding="utf-8") as f:
            doc = json.load(f, object_pairs_hook=_no_duplicates)
    except FileNotFoundError:
        return {}
    except (OSError, UnicodeDecodeError, ValueError) as e:
        raise ValueError(f"{path}: {e}") from e
    if not isinstance(doc, dict):
        raise ValueError(f"{path}: not a JSON object")
    by_name = {e["name"]: e for e in entries}
    for name, rec in doc.items():
        if name not in by_name:
            raise ValueError(f"{path}: a record of {name!r}, which externals.toml has no row of")
        check_record(f"{path}: {name}", rec)
    return doc


# Only a current check counts as proved, and then as checked externally by
# the tracker, apart from this repository's own proofs: a stale, failed or
# unchecked external theorem counts as unproved, wherever proofs are
# counted (the page's chips and totals).
COUNTS_AS_PROVED = frozenset(("current",))
LABEL = {"current": "checked externally by the tracker",
         "stale": "stale: counted as unproved",
         "failed": "failed: counted as unproved",
         "unchecked": "unchecked: counted as unproved"}


def counts(statuses):
    """(checked, unproved) of the statuses of external theorems: those that
    count as proved (checked externally by the tracker, current) and
    those that count as unproved (stale, failed, unchecked)."""
    statuses = list(statuses)
    checked = sum(st in COUNTS_AS_PROVED for st in statuses)
    return checked, len(statuses) - checked


def listing_sha256(data):
    """The digest a record keeps of a statement listing (StatementDeps'
    file, as bytes): SHA-256, hex."""
    return hashlib.sha256(data).hexdigest()


def golden_path(statement, golden_dir=GOLDEN):
    return os.path.join(golden_dir, statement + ".txt")


def needs_listing(entry, record):
    """Whether the status of the entry with the record `record` (or None)
    depends on the statement's listing: a proved record of the entry's
    identity (status's last cases)."""
    return record is not None and all(record[k] == entry[k] for k in IDENTITY) and record["verdict"] == "proved"


def status(entry, record, golden):
    """(STATUS, REASON) of an entry, for the page. `golden` is the bytes of
    the statement's golden file in the page's checkout (None: there is
    none). A record of another repository, commit, theorem or statement
    than the entry's is no record of it (the entry moved on without a
    check): "unchecked"."""
    if record is None:
        return "unchecked", "no check recorded"
    differ = [k for k in IDENTITY if record[k] != entry[k]]
    if differ:
        return "unchecked", "the recorded check is of another " + ", ".join(differ) + " than the row names"
    if record["verdict"] == "failed":
        return "failed", record["reason"]
    if golden is None:
        return "stale", "this revision has no statement listing to compare"
    if listing_sha256(golden) == record["statement_listing_sha256"]:
        return "current", "the statement listing of the checked build is this revision's"
    return "stale", "the statement listing of the checked build differs from this revision's"


def main(argv=None):
    import argparse
    ap = argparse.ArgumentParser(prog="externalrows.py", allow_abbrev=False,
                                 description="Validate externals.toml and its records (exit 1 with the reason).")
    ap.add_argument("--check", action="store_true", required=True)
    ap.add_argument("--externals", default=EXTERNALS)
    ap.add_argument("--programs", default=PROGRAMS)
    ap.add_argument("--external-list", default=EXTERNAL_LIST)
    ap.add_argument("--statements", default=STATEMENTS)
    ap.add_argument("--elided", default=ELIDED)
    ap.add_argument("--results", default=RESULTS)
    a = ap.parse_args(argv)
    try:
        entries = load(a.externals, a.programs, a.external_list, a.statements, elided=a.elided)
        load_results(a.results, entries)
    except (OSError, ValueError) as e:
        print(f"externalrows: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
