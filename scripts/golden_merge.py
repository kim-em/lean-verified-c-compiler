#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""golden_merge.py: a git merge driver for the statement-deps goldens.

Usage: python3 -I scripts/golden_merge.py BASE OURS THEIRS   (git's %O %A %B)
       python3 -I scripts/golden_merge.py --selftest           (Python 3.7 or later)

A golden file tests/statement-deps/<NAME>.txt (scripts/statement-deps.sh)
is three `#` header lines, the statement's own line, and then one line
`NAME KIND FINGERPRINT MODULE` per constant, sorted by name, the order in
which scripts/StatementDeps.lean writes them (`String.<` on the printed
name, which is code-point order, as Python's `<` on `str`). Two pull
requests that change different constants often touch neighbouring lines.
The Slice checkers, for example, sort together, and git's text merge then
stops on lines that do not conflict at all (docs/design/MERGE-GATE.md).

This driver merges the three versions per constant instead, keyed by the
NAME field:
- a constant changed, added or removed on one side only is taken from that
  side;
- a constant changed alike on both sides is taken once;
- a constant changed differently on both sides is a conflict on its line
  only. Its line is written between conflict markers at its sorted place,
  and the exit status is 1.
The statement's own line is merged the same way. The header must be
unchanged on at least one side.

The result is advisory. The goldens are what scripts/StatementDeps.lean
prints, and when the merge gate requires statement-deps it regenerates
them on the merged tree. The regenerated files must equal this driver's
result. If they differ, the merge changed which constants a statement
reaches, and the difference needs review. See docs/design/MERGE-GATE.md.

Any input that does not parse as a golden (a malformed line, a missing
statement line, a repeated name, a header changed on both sides) falls
back to `git merge-file`: git's own text merge, with its exit status.

The driver writes the merged text into OURS, as git requires. Git runs
it from the top of the worktree, so the relative path in the config
line works:
    git config merge.stmtdeps.name 'statement-deps goldens, merged per constant'
    git config merge.stmtdeps.driver 'python3 -I scripts/golden_merge.py %O %A %B'
.gitattributes maps the goldens to it. Without that config, git merges
them as plain text.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

FP_RE = re.compile(r'^[0-9a-f]{64}$')
MARK = 7


class Malformed(Exception):
    pass


def parse(text):
    """(header lines, statement line, {name: line}) of a golden's TEXT,
    or Malformed. A line is NAME KIND FINGERPRINT MODULE; NAME is all but
    the last three fields, so that a name printed with a space still keys
    its line."""
    if text and not text.endswith("\n"):
        raise Malformed("no final newline")
    lines = text.split("\n")[:-1] if text else []
    header = []
    i = 0
    while i < len(lines) and lines[i].startswith("#"):
        header.append(lines[i])
        i += 1
    if not header:
        raise Malformed("no header")
    if i >= len(lines):
        raise Malformed("no statement line")
    body = {}
    stmt = None
    for j in range(i, len(lines)):
        ln = lines[j]
        parts = ln.rsplit(" ", 3)
        if len(parts) != 4 or not parts[0] or not parts[1] or not parts[3] or not FP_RE.match(parts[2]):
            raise Malformed("line %d is not NAME KIND FINGERPRINT MODULE: %r" % (j + 1, ln))
        if j == i:
            if parts[1] != "statement":
                raise Malformed("line %d is not the statement's line" % (j + 1))
            stmt = ln
            continue
        if parts[1] == "statement":
            raise Malformed("line %d: a second statement line" % (j + 1))
        if parts[0] in body:
            raise Malformed("line %d: %s is listed twice" % (j + 1, parts[0]))
        body[parts[0]] = ln
    return header, stmt, body


def pick(b, o, t):
    """The merged value of one key, or None when both sides changed it
    differently; values are lines, or "" for absent."""
    if o == t:
        return o
    if o == b:
        return t
    if t == b:
        return o
    return None


def conflict(o, t):
    out = ["<" * MARK + " ours"]
    if o:
        out.append(o)
    out.append("=" * MARK)
    if t:
        out.append(t)
    out.append(">" * MARK + " theirs")
    return out


def merge_text(base, ours, theirs):
    """(merged text, number of conflicting lines) of three goldens, or
    Malformed when the per-constant merge does not apply."""
    hb, sb, bb = parse(base)
    ho, so, bo = parse(ours)
    ht, st, bt = parse(theirs)
    header = pick(hb, ho, ht)
    if header is None:
        raise Malformed("the header changed on both sides")
    out = list(header)
    conflicts = 0
    s = pick(sb, so, st)
    if s is None:
        out.extend(conflict(so, st))
        conflicts += 1
    else:
        out.append(s)
    for name in sorted(set(bb) | set(bo) | set(bt)):
        b, o, t = bb.get(name, ""), bo.get(name, ""), bt.get(name, "")
        v = pick(b, o, t)
        if v is None:
            out.extend(conflict(o, t))
            conflicts += 1
        elif v:
            out.append(v)
    return "\n".join(out) + "\n", conflicts


def read(path):
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def fallback(base, ours, theirs):
    """git's text merge of the three files, into OURS; its exit status."""
    r = subprocess.run(["git", "merge-file", "-L", "ours", "-L", "base", "-L", "theirs", ours, base, theirs])
    return r.returncode


def drive(base, ours, theirs):
    try:
        texts = [read(base), read(ours), read(theirs)]
    except (OSError, UnicodeDecodeError) as e:
        print("golden_merge: %s; using git merge-file" % e, file=sys.stderr)
        return fallback(base, ours, theirs)
    try:
        merged, n = merge_text(*texts)
    except Malformed as e:
        print("golden_merge: %s: %s; using git merge-file" % (ours, e), file=sys.stderr)
        return fallback(base, ours, theirs)
    with open(ours, "w", encoding="utf-8", newline="") as f:
        f.write(merged)
    if n:
        print("golden_merge: %d constant(s) changed differently on both sides" % n, file=sys.stderr)
        return 1
    return 0


# --- Self-test -------------------------------------------------------------

def golden(stmt_fp, *rows, header=None):
    h = header or ["# Constants the statement of T depends on (scripts/StatementDeps.lean).",
                   "# NAME KIND FINGERPRINT MODULE; the first line is the statement itself (its type).",
                   "# Changes need human review (PLAN.md, *Ground rules*)."]
    lines = list(h) + ["T statement %s M" % (stmt_fp * 64)]
    lines += ["%s %s %s %s" % (n, k, fp * 64, m) for n, k, fp, m in rows]
    return "\n".join(lines) + "\n"


def selftest():
    fails = []
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

    def check(name, ok):
        print(("PASS " if ok else "FAIL ") + "golden_merge: " + name)
        if not ok:
            fails.append(name)

    try:
        tmp = tempfile.mkdtemp(prefix="golden-merge-")
    except OSError as e:
        print("golden_merge: --selftest cannot create its scratch directory: %s" % e, file=sys.stderr)
        return 2
    try:
        def run(base, ours, theirs):
            ps = []
            for n, t in (("O", base), ("A", ours), ("B", theirs)):
                p = os.path.join(tmp, n)
                with open(p, "w", encoding="utf-8", newline="") as f:
                    f.write(t)
                ps.append(p)
            r = subprocess.run([sys.executable, "-I", os.path.abspath(__file__)] + ps,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
            return r.returncode, read(ps[1])

        A = ("a.x", "def", "1", "M")
        B = ("a.y", "def", "2", "M")
        C = ("a.z", "def", "3", "M")
        base = golden("0", A, B, C)
        # Neighbouring lines changed on each side: git's text merge stops.
        ours = golden("0", ("a.x", "def", "4", "M"), B, C)
        theirs = golden("0", A, ("a.y", "def", "5", "M"), C)
        rc, got = run(base, ours, theirs)
        check("adjacent constants changed on each side merge cleanly",
              rc == 0 and got == golden("0", ("a.x", "def", "4", "M"), ("a.y", "def", "5", "M"), C))
        rc, got = run(base, ours, base)
        check("a change on our side only is kept", rc == 0 and got == ours)
        rc, got = run(base, base, theirs)
        check("a change on their side only is taken", rc == 0 and got == theirs)
        rc, got = run(base, ours, ours)
        check("the same change on both sides is taken once", rc == 0 and got == ours)
        # A module column moved, and a kind changed, count as changes too.
        rc, got = run(base, golden("0", ("a.x", "def", "1", "N"), B, C), golden("0", A, B, ("a.z", "thm", "3", "M")))
        check("module and kind changes merge per constant",
              rc == 0 and got == golden("0", ("a.x", "def", "1", "N"), B, ("a.z", "thm", "3", "M")))
        # Additions and removals, each side, keep the sorted order.
        rc, got = run(base, golden("0", ("a.w", "ctor", "6", "M"), A, B, C), golden("0", A, B))
        check("an addition on ours and a removal on theirs merge, in name order",
              rc == 0 and got == golden("0", ("a.w", "ctor", "6", "M"), A, B))
        rc, got = run(base, golden("0", A, C), golden("0", A, B, C, ("b.a", "def", "7", "M")))
        check("a removal on ours and an addition on theirs merge, in name order",
              rc == 0 and got == golden("0", A, C, ("b.a", "def", "7", "M")))
        rc, got = run(base, golden("0", A, C), golden("0", A, C))
        check("the same removal on both sides is taken once", rc == 0 and got == golden("0", A, C))
        rc, got = run(base, golden("0", A, B, C, ("b.a", "def", "7", "M")), golden("0", A, B, C, ("b.a", "def", "7", "M")))
        check("the same addition on both sides is taken once",
              rc == 0 and got == golden("0", A, B, C, ("b.a", "def", "7", "M")))
        # Python's str order is code-point order, as Lean's String.<: "Z" < "a" < "«".
        rc, got = run(golden("0", A), golden("0", ("Z.q", "def", "8", "M"), A), golden("0", A, ("«x y».z", "def", "9", "M")))
        check("names sort by code point, and a name with a space keys its line",
              rc == 0 and got == golden("0", ("Z.q", "def", "8", "M"), A, ("«x y».z", "def", "9", "M")))
        # Both sides changed one constant differently: a conflict on that line only.
        rc, got = run(base, golden("0", ("a.x", "def", "4", "M"), B, ("a.z", "def", "6", "M")),
                      golden("0", ("a.x", "def", "5", "M"), B, C))
        want = golden("0").rstrip("\n").split("\n") + [
            "<<<<<<< ours", "a.x def %s M" % ("4" * 64), "=======", "a.x def %s M" % ("5" * 64), ">>>>>>> theirs",
            "a.y def %s M" % ("2" * 64), "a.z def %s M" % ("6" * 64)]
        check("a constant changed differently on both sides is a conflict on its line only (exit 1)",
              rc == 1 and got == "\n".join(want) + "\n")
        rc, got = run(base, golden("0", A, ("a.y", "def", "4", "M"), C), golden("0", A, C))
        check("a change on one side against a removal on the other is a conflict (exit 1)",
              rc == 1 and "<<<<<<< ours\na.y def %s M\n=======\n>>>>>>> theirs\n" % ("4" * 64) in got)
        rc, got = run(base, golden("1", A, B, C), golden("2", A, B, C))
        check("the statement's line changed differently on both sides is a conflict (exit 1)",
              rc == 1 and got.count("<<<<<<<") == 1 and "T statement %s M" % ("1" * 64) in got)
        rc, got = run(base, golden("1", A, B, C), golden("0", A, ("a.y", "def", "5", "M"), C))
        check("the statement's line changed on one side merges",
              rc == 0 and got == golden("1", A, ("a.y", "def", "5", "M"), C))
        # Headers: one side's change is kept; both sides' changes fall back.
        h2 = ["# Constants the statement of T depend on.", "# NAME KIND FINGERPRINT MODULE", "# x"]
        h3 = ["# Constants of T.", "# NAME KIND FINGERPRINT MODULE", "# y"]
        rc, got = run(base, golden("0", A, B, C, header=h2), theirs)
        check("a header changed on one side is kept",
              rc == 0 and got == golden("0", A, ("a.y", "def", "5", "M"), C, header=h2))
        rc, got = run(base, golden("0", A, B, C, header=h2), golden("0", A, B, C, header=h3))
        check("a header changed on both sides falls back to git merge-file (a text conflict)",
              rc == 1 and "<<<<<<< ours" in got and h2[0] in got and h3[0] in got)
        # Malformed input falls back to git's text merge.
        bad = base.replace("a.y def " + "2" * 64, "a.y def 22")
        rc, got = run(base, bad, base)
        check("a malformed side falls back to git merge-file (its clean result kept)", rc == 0 and got == bad)
        rc, got = run(base, base.replace(" M\n", " M\nnot a golden line\n", 1), theirs)
        check("an unparsable line falls back to git merge-file", "not a golden line" in got)
        rc, got = run(base, golden("0", A, A, B), theirs)
        check("a repeated name falls back to git merge-file", rc in (0, 1) and got.count("a.x def") >= 2)
        rc, got = run(base, base.rstrip("\n"), base)
        check("a missing final newline falls back to git merge-file", rc == 0 and got == base.rstrip("\n"))
        rc, got = run(base, "# only a header\n", base)
        check("a golden without its statement line falls back", rc == 0 and got == "# only a header\n")
        # Every golden of the tree reads back to itself, and merges with
        # itself to itself: the driver's order is the tool's.
        gdir = os.path.join(root, "tests", "statement-deps")
        names = sorted(n for n in os.listdir(gdir) if n.startswith("VerifiedCC.") and n.endswith(".txt"))
        check("the tree has goldens to check (%d)" % len(names), len(names) > 0)
        for n in names:
            t = read(os.path.join(gdir, n))
            try:
                m, c = merge_text(t, t, t)
                ok = c == 0 and m == t
            except Malformed as e:
                ok = False
                print("  %s: %s" % (n, e))
            check("%s is written back byte for byte (its order is the tool's)" % n, ok)
        # .gitattributes sends every golden the theorem lists name to this
        # driver, not elided.txt, and the root import lists to union.
        listed = []
        for lst in ("main-theorems.txt", "main-statements.txt"):  # statement-deps.sh's two lists
            p = os.path.join(root, "scripts", lst)
            if os.path.exists(p):
                for ln in read(p).split("\n"):
                    f = ln.split("#")[0].split()
                    if len(f) >= 2:
                        listed.append("tests/statement-deps/%s.txt" % f[1])
        check("the theorem lists name goldens (%d)" % len(listed), len(listed) > 0)
        want = {p: "stmtdeps" for p in listed + ["tests/statement-deps/" + n for n in names]}
        want["tests/statement-deps/elided.txt"] = "unspecified"
        want["VerifiedCC.lean"] = "union"
        want["TrackerTheorems.lean"] = "union"
        want["VerifiedCCSpec.lean"] = "unspecified"
        r = subprocess.run(["git", "-C", root, "check-attr", "merge", "--"] + sorted(want),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
        got = {}
        for ln in r.stdout.splitlines():
            p, _, v = ln.split(": ")
            got[p] = v
        for p in sorted(want):
            check(".gitattributes: %s merges as %s" % (p, want[p]), r.returncode == 0 and got.get(p) == want[p])
    except OSError as e:
        print("golden_merge: --selftest cannot set up or run a case: %s" % e, file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    print("golden_merge: %d failed" % len(fails))
    return 1 if fails else 0


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    if len(argv) != 3:
        print("usage: golden_merge.py BASE OURS THEIRS | golden_merge.py --selftest", file=sys.stderr)
        return 2
    return drive(*argv)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
