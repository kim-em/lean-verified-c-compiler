#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""golden_merge.py: a git merge driver for the statement-deps goldens.

Usage: python3 -I scripts/golden_merge.py BASE OURS THEIRS [MARKER-SIZE]   (git's %O %A %B %L)
       python3 -I scripts/golden_merge.py --selftest                       (Python 3.7 or later)

A golden file tests/statement-deps/<S>.txt (scripts/statement-deps.sh) is
exactly what scripts/StatementDeps.lean writes:
- its three header lines, which name the statement S;
- the statement's own line, `S statement FINGERPRINT MODULE`;
- one line `NAME KIND FINGERPRINT MODULE` per constant, in strictly
  increasing order of NAME (Lean's `String.<`, code-point order, which is
  Python's `<` on `str`).
Fields are separated by single spaces. A space inside a name's «» quotes
belongs to the name. KIND is one the writer emits, FINGERPRINT is 64 hex
digits, and no other name is S.

Two pull requests that change different constants often touch
neighbouring lines. The Slice checkers, for example, sort together, and
git's text merge then stops on lines that do not conflict at all
(docs/design/MERGE-GATE.md). This driver merges the three versions per
constant instead, keyed by NAME:
- a constant changed, added or removed on one side only is taken from that
  side;
- a constant changed alike on both sides is taken once;
- a constant changed differently on both sides (including a change on one
  side and a removal on the other, or two different additions) is a
  conflict on its line only. Its lines are written between conflict
  markers at its sorted place, and the exit status is 1.
The statement's own line is merged the same way.

The result is advisory. When the merge gate requires statement-deps, it
regenerates the goldens on the merged tree, and the regenerated files must
equal this driver's result. If they differ, the generated listing of the
merged tree is not the union of the two sides' changes, and it needs
review like any golden change. See docs/design/MERGE-GATE.md.

Any input that is not such a golden falls back to `git merge-file`, git's
own text merge, with its exit status. That covers an empty base (an
add/add merge), text that is not UTF-8 or holds a control character, a
header that is not the writer's for the statement line below it, an
unknown kind, an extra or doubled space, rows out of order, and a name
listed twice or equal to the statement's.

The driver writes the merged text into OURS, as git requires, replacing
it only after the whole result is written. Git runs it from the top of
the worktree, so the relative path in the config line works:
    git config merge.stmtdeps.name 'statement-deps goldens, merged per constant'
    git config merge.stmtdeps.driver 'python3 -I scripts/golden_merge.py %O %A %B %L'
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
# scripts/StatementDeps.lean: kindOf, and the "elided" rows.
KINDS = frozenset(("def", "theorem", "opaque", "axiom", "quot", "inductive", "ctor", "rec", "elided"))
BAD_CHAR = re.compile(r'[\x00-\x1f\x7f]')


class Malformed(Exception):
    pass


def header_of(s):
    """The header StatementDeps.lean writes for statement S."""
    return ["# Constants the statement of %s depends on (scripts/StatementDeps.lean)." % s,
            "# NAME KIND FINGERPRINT MODULE; the first line is the statement itself (its type).",
            "# Changes need human review (PLAN.md, *Ground rules*)."]


def fields(line):
    """LINE's space-separated fields; a space inside «» belongs to its field."""
    out, cur, quoted = [], [], False
    for c in line:
        if c == "«" and not quoted:
            quoted = True
        elif c == "»" and quoted:
            quoted = False
        if c == " " and not quoted:
            out.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    if quoted:
        raise Malformed("an unclosed « in %r" % line)
    out.append("".join(cur))
    return out


def row(line, n):
    f = fields(line)
    if len(f) != 4 or not all(f) or not FP_RE.match(f[2]):
        raise Malformed("line %d is not NAME KIND FINGERPRINT MODULE: %r" % (n, line))
    return f


def parse(text):
    """(statement line, {name: line}) of a golden's TEXT, or Malformed."""
    if not text.endswith("\n"):
        raise Malformed("no final newline")
    lines = text.split("\n")[:-1]
    for n, ln in enumerate(lines, 1):
        if BAD_CHAR.search(ln):
            raise Malformed("line %d holds a control character" % n)
    if len(lines) < 4:
        raise Malformed("no statement line")
    s, kind = row(lines[3], 4)[:2]
    if kind != "statement":
        raise Malformed("line 4 is not the statement's line")
    if lines[:3] != header_of(s):
        raise Malformed("the header is not StatementDeps.lean's for %s" % s)
    body, prev = {}, None
    for n in range(4, len(lines)):
        name, kind = row(lines[n], n + 1)[:2]
        if kind not in KINDS:
            raise Malformed("line %d: unknown kind %r" % (n + 1, kind))
        if name == s:
            raise Malformed("line %d: a constant named as the statement" % (n + 1))
        if prev is not None and not prev < name:
            raise Malformed("line %d: %s is not after %s" % (n + 1, name, prev))
        body[name] = lines[n]
        prev = name
    return lines[3], body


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


def conflict(o, t, size):
    out = ["<" * size + " ours"]
    if o:
        out.append(o)
    out.append("=" * size)
    if t:
        out.append(t)
    out.append(">" * size + " theirs")
    return out


def merge_text(base, ours, theirs, size=7):
    """(merged text, number of conflicting keys) of three goldens, or
    Malformed when the per-constant merge does not apply."""
    sb, bb = parse(base)
    so, bo = parse(ours)
    st, bt = parse(theirs)
    stmt = fields(so)[0]
    if fields(sb)[0] != stmt or fields(st)[0] != stmt:
        raise Malformed("the three versions are of different statements")
    out = header_of(stmt)
    conflicts = 0
    s = pick(sb, so, st)
    if s is None:
        out.extend(conflict(so, st, size))
        conflicts += 1
    else:
        out.append(s)
    for name in sorted(set(bb) | set(bo) | set(bt)):
        b, o, t = bb.get(name, ""), bo.get(name, ""), bt.get(name, "")
        v = pick(b, o, t)
        if v is None:
            out.extend(conflict(o, t, size))
            conflicts += 1
        elif v:
            out.append(v)
    return "\n".join(out) + "\n", conflicts


def read(path):
    with open(path, "rb") as f:
        return f.read().decode("utf-8")


def fallback(base, ours, theirs, size):
    """git's text merge of the three files, into OURS; its exit status."""
    r = subprocess.run(["git", "merge-file", "--marker-size=%d" % size,
                        "-L", "ours", "-L", "base", "-L", "theirs", ours, base, theirs])
    return r.returncode


def write(path, text):
    """TEXT into PATH, replacing it only once the whole of TEXT is written."""
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(prefix=".golden-merge-", dir=d)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(text.encode("utf-8"))
        shutil.copymode(path, tmp)
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def drive(base, ours, theirs, size=7):
    try:
        texts = [read(base), read(ours), read(theirs)]
        merged, n = merge_text(*texts, size=size)
    except (OSError, UnicodeDecodeError, Malformed) as e:
        print("golden_merge: %s: %s; using git merge-file" % (ours, e), file=sys.stderr)
        return fallback(base, ours, theirs, size)
    try:
        write(ours, merged)
    except OSError as e:
        print("golden_merge: cannot write %s: %s" % (ours, e), file=sys.stderr)
        return 2
    if n:
        print("golden_merge: %s: %d constant(s) changed differently on both sides" % (ours, n), file=sys.stderr)
        return 1
    return 0


# --- Self-test -------------------------------------------------------------

def golden(stmt_fp, *rows, stmt="T"):
    lines = header_of(stmt) + ["%s statement %s M" % (stmt, stmt_fp * 64)]
    lines += ["%s %s %s %s" % (n, k, fp * 64, m) for n, k, fp, m in rows]
    return "\n".join(lines) + "\n"


def selftest():
    fails = []
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    me = os.path.abspath(__file__)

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
        def put(name, text):
            p = os.path.join(tmp, name)
            with open(p, "wb") as f:
                f.write(text.encode("utf-8") if isinstance(text, str) else text)
            return p

        def get(p):
            with open(p, "rb") as f:
                return f.read()

        def run(base, ours, theirs, extra=()):
            ps = [put("O", base), put("A", ours), put("B", theirs)]
            r = subprocess.run([sys.executable, "-I", me] + ps + list(extra),
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
            return r.returncode, get(ps[1]).decode("utf-8", "replace"), r.stderr

        def text_merge(base, ours, theirs, size=7):
            ps = [put("tO", base), put("tA", ours), put("tB", theirs)]
            r = subprocess.run(["git", "merge-file", "--marker-size=%d" % size, "-L", "ours", "-L", "base", "-L", "theirs",
                                ps[1], ps[0], ps[2]], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            return r.returncode, get(ps[1]).decode("utf-8", "replace")

        def falls_back(name, base, ours, theirs):
            """The driver takes git merge-file's path: its status and bytes
            exactly, with the fallback said on stderr."""
            rc, got, err = run(base, ours, theirs)
            trc, want = text_merge(base, ours, theirs)
            check(name + " falls back to git merge-file (status %d, its exact result)" % trc,
                  rc == trc and got == want and "using git merge-file" in err)

        A = ("a.x", "def", "1", "M")
        B = ("a.y", "def", "2", "M")
        C = ("a.z", "def", "3", "M")
        base = golden("0", A, B, C)
        x4 = ("a.x", "def", "4", "M")
        y5 = ("a.y", "def", "5", "M")
        ours = golden("0", x4, B, C)
        theirs = golden("0", A, y5, C)
        trc, _ = text_merge(base, ours, theirs)
        rc, got, _ = run(base, ours, theirs)
        check("adjacent constants changed on each side merge cleanly (git's text merge stops: %d)" % trc,
              trc != 0 and rc == 0 and got == golden("0", x4, y5, C))
        rc, got, _ = run(base, ours, base)
        check("a change on our side only is kept", rc == 0 and got == ours)
        rc, got, _ = run(base, base, theirs)
        check("a change on their side only is taken", rc == 0 and got == theirs)
        rc, got, _ = run(base, ours, ours)
        check("the same change on both sides is taken once", rc == 0 and got == ours)
        rc, got, _ = run(base, golden("0", ("a.x", "def", "1", "N"), B, C), golden("0", A, B, ("a.z", "theorem", "3", "M")))
        check("module and kind changes merge per constant",
              rc == 0 and got == golden("0", ("a.x", "def", "1", "N"), B, ("a.z", "theorem", "3", "M")))
        w6 = ("a.w", "ctor", "6", "M")
        b7 = ("b.a", "def", "7", "M")
        rc, got, _ = run(base, golden("0", w6, A, B, C), golden("0", A, B))
        check("an addition on ours and a removal on theirs merge, in name order",
              rc == 0 and got == golden("0", w6, A, B))
        rc, got, _ = run(base, golden("0", A, C), golden("0", A, B, C, b7))
        check("a removal on ours and an addition on theirs merge, in name order",
              rc == 0 and got == golden("0", A, C, b7))
        rc, got, _ = run(base, golden("0", A, C), golden("0", A, C))
        check("the same removal on both sides is taken once", rc == 0 and got == golden("0", A, C))
        rc, got, _ = run(base, golden("0", A, B, C, b7), golden("0", A, B, C, b7))
        check("the same addition on both sides is taken once", rc == 0 and got == golden("0", A, B, C, b7))
        # Code-point order ("Z" < "a" < "«"), and «» names with spaces, two
        # of which differ only after the space, one changed on each side.
        q1, q2 = ("«x w».z", "def", "8", "M"), ("«x y».z", "def", "9", "M")
        qb = golden("0", A, q1, q2)
        rc, got, _ = run(qb, golden("0", ("Z.q", "def", "8", "M"), A, ("«x w».z", "def", "a", "M"), q2),
                         golden("0", A, q1, ("«x y».z", "def", "b", "«M N»")))
        check("names sort by code point, and names with spaces in «» key their own lines",
              rc == 0 and got == golden("0", ("Z.q", "def", "8", "M"), A, ("«x w».z", "def", "a", "M"),
                                        ("«x y».z", "def", "b", "«M N»")))

        def lines(*ls):
            return "\n".join(header_of("T") + list(ls)) + "\n"
        S0 = "T statement %s M" % ("0" * 64)

        def r(n, k, fp, m="M"):
            return "%s %s %s %s" % (n, k, fp * 64, m)
        rc, got, _ = run(base, golden("0", x4, B, ("a.z", "def", "6", "M")), golden("0", ("a.x", "def", "5", "M"), B, C))
        check("a constant changed differently on both sides is a conflict on its line only (exit 1)",
              rc == 1 and got == lines(S0, "<<<<<<< ours", r("a.x", "def", "4"), "=======", r("a.x", "def", "5"),
                                       ">>>>>>> theirs", r("a.y", "def", "2"), r("a.z", "def", "6")))
        rc, got, _ = run(base, golden("0", A, ("a.y", "def", "4", "M"), C), golden("0", A, C))
        check("a change on ours against a removal on theirs is a conflict (exit 1)",
              rc == 1 and got == lines(S0, r("a.x", "def", "1"), "<<<<<<< ours", r("a.y", "def", "4"), "=======",
                                       ">>>>>>> theirs", r("a.z", "def", "3")))
        rc, got, _ = run(base, golden("0", A, C), golden("0", A, ("a.y", "def", "4", "M"), C))
        check("a removal on ours against a change on theirs is a conflict (exit 1)",
              rc == 1 and got == lines(S0, r("a.x", "def", "1"), "<<<<<<< ours", "=======", r("a.y", "def", "4"),
                                       ">>>>>>> theirs", r("a.z", "def", "3")))
        rc, got, _ = run(base, golden("0", A, B, C, b7), golden("0", A, B, C, ("b.a", "def", "8", "M")))
        check("two different additions of one name are a conflict (exit 1)",
              rc == 1 and got == lines(S0, r("a.x", "def", "1"), r("a.y", "def", "2"), r("a.z", "def", "3"),
                                       "<<<<<<< ours", r("b.a", "def", "7"), "=======", r("b.a", "def", "8"),
                                       ">>>>>>> theirs"))
        rc, got, _ = run(base, golden("1", A, B, C), golden("2", A, y5, C))
        check("the statement's line changed differently on both sides is a conflict, the rest merged (exit 1)",
              rc == 1 and got == lines("<<<<<<< ours", "T statement %s M" % ("1" * 64), "=======",
                                       "T statement %s M" % ("2" * 64), ">>>>>>> theirs",
                                       r("a.x", "def", "1"), r("a.y", "def", "5"), r("a.z", "def", "3")))
        rc, got, _ = run(base, golden("1", A, B, C), golden("0", A, y5, C))
        check("the statement's line changed on one side merges", rc == 0 and got == golden("1", A, y5, C))
        rc, got, _ = run(base, ours, golden("0", ("a.x", "def", "5", "M"), B, C), ["11"])
        check("the marker size git passes (%L) sizes the markers",
              rc == 1 and got == lines(S0, "<" * 11 + " ours", r("a.x", "def", "4"), "=" * 11, r("a.x", "def", "5"),
                                       ">" * 11 + " theirs", r("a.y", "def", "2"), r("a.z", "def", "3")))
        trc, want = text_merge(base, base.replace("(its type)", "(edited)"), base.replace("(its type)", "(changed)"), 11)
        rc, got, _ = run(base, base.replace("(its type)", "(edited)"), base.replace("(its type)", "(changed)"), ["11"])
        check("the marker size reaches git merge-file on a fallback", rc == trc and got == want and "=" * 11 + "\n" in got)
        # Inputs that are not the writer's: git's text merge, exactly.
        falls_back("a fingerprint that is not 64 hex digits",
                   base, base.replace("a.y def " + "2" * 64, "a.y def 22"), golden("0", A, B, ("a.z", "def", "6", "M")))
        falls_back("an unknown kind", base, golden("0", ("a.x", "deff", "1", "M"), B, C), golden("0", A, y5, C))
        falls_back("a doubled space", base, base.replace("a.x def", "a.x  def"), golden("0", A, y5, C))
        falls_back("a tab in a field", base, base.replace(" M\n", " \t\n", 2), golden("0", A, y5, C))
        falls_back("a NUL in a field", base, base.replace("a.x def", "a.x\x00 def"), golden("0", A, y5, C))
        falls_back("a fifth field", base, base.replace("a.x def " + "1" * 64 + " M", "a.x def " + "1" * 64 + " M extra"),
                   golden("0", A, y5, C))
        falls_back("rows out of order", base, golden("0", B, A, C), golden("0", A, B, ("a.z", "def", "6", "M")))
        falls_back("a name listed twice", base, golden("0", A, A, B, C), golden("0", A, B, ("a.z", "def", "6", "M")))
        falls_back("a constant named as the statement", base, golden("0", A, B, C, ("T", "def", "5", "M")),
                   golden("0", A, y5, C))
        falls_back("a header that is not the writer's", base, base.replace("(its type)", "(its type, edited)"),
                   golden("0", A, y5, C))
        falls_back("a header line missing", base, base.replace("# Changes need human review (PLAN.md, *Ground rules*).\n", ""),
                   golden("1", A, B, C))
        falls_back("a statement line that is not the header's statement", base,
                   base.replace("T statement", "U statement"), golden("0", A, y5, C))
        falls_back("a missing final newline", base, base.rstrip("\n"), golden("0", A, B, ("a.z", "def", "6", "M")))
        falls_back("no statement line", base, "\n".join(header_of("T")) + "\n", golden("0", A, y5, C))
        falls_back("an empty base (an add/add merge)", "", ours, theirs)
        falls_back("text that is not UTF-8", base, base.encode("utf-8") + b"\xff\n", golden("0", A, y5, C))
        falls_back("an unclosed «", base, golden("0", ("«a.x", "def", "1", "M"), B, C), golden("0", A, y5, C))
        # Every golden of the tree reads back to itself, and merges with
        # itself to itself: the driver's order is the tool's.
        gdir = os.path.join(root, "tests", "statement-deps")
        names = sorted(n for n in os.listdir(gdir) if n.endswith(".txt") and n != "elided.txt")
        check("the tree has goldens to check (%d)" % len(names), len(names) > 0)
        for n in names:
            t = read(os.path.join(gdir, n))
            try:
                m, c = merge_text(t, t, t)
                ok = c == 0 and m == t and n == fields(parse(t)[0])[0] + ".txt"
            except Malformed as e:
                ok = False
                print("  %s: %s" % (n, e))
            check("%s is written back byte for byte (its order is the tool's)" % n, ok)
        # .gitattributes sends every golden statement-deps.sh writes (its
        # two lists, read by its own parser) to this driver, elided.txt and
        # other paths near the pattern not, and the root import lists to union.
        sh = ('cd "$1" && . scripts/main-theorems.sh && a=("${mt_names[@]}") && '
              'mt_list=scripts/main-statements.txt && . scripts/main-theorems.sh && '
              'printf "%s\\n" "${#a[@]}" "${#mt_names[@]}" "${a[@]}" "${mt_names[@]}"')
        r_ = subprocess.run(["bash", "-c", sh, "sh", root], stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            universal_newlines=True)
        out = r_.stdout.split("\n")
        ok = r_.returncode == 0 and len(out) > 2 and out[0].isdigit() and out[1].isdigit()
        na, ns = (int(out[0]), int(out[1])) if ok else (0, 0)
        listed = out[2:2 + na + ns] if ok else []
        check("main-theorems.txt and main-statements.txt each list theorems (%d, %d)" % (na, ns),
              ok and na > 0 and ns > 0 and len(listed) == na + ns)
        want = {"tests/statement-deps/%s.txt" % n: "stmtdeps" for n in listed}
        want.update({"tests/statement-deps/" + n: "stmtdeps" for n in names})
        want["tests/statement-deps/VerifiedCC.Main.\u03c0Statement.txt"] = "stmtdeps"
        want["tests/statement-deps/Other.Main.SomeStatement.txt"] = "stmtdeps"
        want["tests/statement-deps/elided.txt"] = "text"
        want["tests/statement-deps/x.csv"] = "unspecified"
        want["tests/statement-deps/sub/VerifiedCC.A.txt"] = "unspecified"
        want["tests/VerifiedCC.A.txt"] = "unspecified"
        want["VerifiedCC.lean"] = "union"
        want["TrackerTheorems.lean"] = "union"
        want["VerifiedCCSpec.lean"] = "unspecified"
        want["VerifiedCC/VerifiedCC.lean"] = "unspecified"
        r_ = subprocess.run(["git", "-C", root, "check-attr", "-z", "merge", "--"] + sorted(want),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        parts = r_.stdout.decode("utf-8").split("\0")
        got = {parts[i]: parts[i + 2] for i in range(0, len(parts) - 2, 3)}
        for p in sorted(want):
            check(".gitattributes: %s merges as %s" % (p, want[p]), r_.returncode == 0 and got.get(p) == want[p])
        # End to end: a scratch repository with the documented config, a
        # clean merge and a conflicting one through git itself, run from a
        # subdirectory (git runs the driver from the worktree's top).
        rep = os.path.join(tmp, "repo")
        os.makedirs(os.path.join(rep, "scripts"))
        os.makedirs(os.path.join(rep, "tests", "statement-deps"))
        os.makedirs(os.path.join(rep, "sub"))
        shutil.copy(me, os.path.join(rep, "scripts", "golden_merge.py"))
        shutil.copy(os.path.join(root, ".gitattributes"), os.path.join(rep, ".gitattributes"))
        g = os.path.join(rep, "tests", "statement-deps", "T.txt")

        def git(*a, cwd=rep):
            return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"] + list(a),
                                  cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
        steps = [git("init", "-q", "-b", "m"),
                 git("config", "merge.stmtdeps.driver", "python3 -I scripts/golden_merge.py %O %A %B %L")]
        put_g = lambda t: open(g, "w", encoding="utf-8").write(t)
        put_g(base)
        steps += [git("add", "-A"), git("commit", "-qm", "base"), git("checkout", "-qb", "side")]
        put_g(theirs)
        steps += [git("commit", "-qam", "side"), git("checkout", "-qb", "side2", "m")]
        put_g(golden("0", ("a.x", "def", "5", "M"), B, C))
        steps += [git("commit", "-qam", "side2"), git("checkout", "-q", "m")]
        put_g(ours)
        steps += [git("commit", "-qam", "ours")]
        ok = all(s.returncode == 0 for s in steps)
        m1 = git("merge", "-q", "--no-edit", "side", cwd=os.path.join(rep, "sub"))
        check("through git: adjacent changes merge cleanly with the documented config",
              ok and m1.returncode == 0 and read(g) == golden("0", x4, y5, C))
        m2 = git("merge", "-q", "--no-edit", "side2", cwd=os.path.join(rep, "sub"))
        u = git("diff", "--name-only", "--diff-filter=U")
        check("through git: a constant changed differently on both sides is a conflict on its line",
              ok and m2.returncode != 0 and u.stdout.strip() == "tests/statement-deps/T.txt"
              and read(g) == lines(S0, "<<<<<<< ours", r("a.x", "def", "4"), "=======", r("a.x", "def", "5"),
                                   ">>>>>>> theirs", r("a.y", "def", "5"), r("a.z", "def", "3")))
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
    if len(argv) not in (3, 4) or (len(argv) == 4 and not argv[3].isdigit()):
        print("usage: golden_merge.py BASE OURS THEIRS [MARKER-SIZE] | golden_merge.py --selftest", file=sys.stderr)
        return 2
    return drive(argv[0], argv[1], argv[2], int(argv[3]) if len(argv) == 4 else 7)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
