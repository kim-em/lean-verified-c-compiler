#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""golden_merge.py: a git merge driver for the statement-deps goldens.

Usage: python3 -I scripts/golden_merge.py BASE OURS THEIRS [MARKER-SIZE]   (git's %O %A %B %L)
       python3 -I scripts/golden_merge.py --selftest                       (Python 3.7 or later)

A golden file tests/statement-deps/<S>.txt (scripts/statement-deps.sh) is
exactly what scripts/StatementDeps.lean writes:
- its three header lines, which name the statement S as its list spells
  it (the file's name; «» quotes may differ from line 4's);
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
regenerates the goldens on the merged tree and compares them with this
driver's result. Any difference is a golden change of the merged tree
itself, and it needs review like any golden change. See docs/design/MERGE-GATE.md.

Any input that is not such a golden falls back to `git merge-file`, git's
own text merge, with its exit status (or, when git merge-file refuses
the input as binary, as it can a NUL byte, OURS as it is and status 1). That covers an empty base (an
add/add merge), text that is not UTF-8 or holds a control character
(C0, DEL or C1), a
header that is not the writer's for the statement line below it, a
kind the writer does not emit (theorem among them), an extra or doubled space, rows out of order, and a name
listed twice or equal to the statement's.

The driver writes the merged text into OURS, as git requires, replacing
it only after the whole result is written. Git runs it from the top of
the worktree, so the relative path in the config line works:
    git config merge.stmtdeps.name 'statement-deps goldens, merged per constant'
    git config merge.stmtdeps.driver 'python3 -I scripts/golden_merge.py %O %A %B %L'
.gitattributes maps the goldens to it. Without that config, git merges
them as plain text.
"""

import io
import os
import re
import shutil
import subprocess
import sys
import tempfile

FP_RE = re.compile(r'^[0-9a-f]{64}$')
# scripts/StatementDeps.lean: kindOf, less "theorem" (depsOf skips theorems), and "elided".
KINDS = frozenset(("def", "opaque", "axiom", "quot", "inductive", "ctor", "rec", "elided"))
# C0, DEL and C1 (U+0080 to U+009F).
BAD_CHAR = re.compile(r'[\x00-\x1f\x7f-\x9f]')


class Malformed(Exception):
    pass


def header_of(s):
    """The header StatementDeps.lean writes for statement S."""
    return ["# Constants the statement of %s depends on (scripts/StatementDeps.lean)." % s,
            "# NAME KIND FINGERPRINT MODULE; the first line is the statement itself (its type).",
            "# Changes need human review (PLAN.md, *Ground rules*)."]


HEADER1 = re.compile(r"^# Constants the statement of (.+) depends on \(scripts/StatementDeps\.lean\)\.$")


def unquote(name):
    return name.replace("«", "").replace("»", "")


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
    """(header lines, statement line, {name: line}) of a golden's TEXT, or
    Malformed."""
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
    # The header names the statement as its list spells it (the file's
    # name), line 4 as Lean prints it: «» quotes may differ.
    m = HEADER1.match(lines[0])
    if not m or lines[:3] != header_of(m.group(1)) or unquote(m.group(1)) != unquote(s):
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
    return lines[:3], lines[3], body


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
    hb, sb, bb = parse(base)
    ho, so, bo = parse(ours)
    ht, st, bt = parse(theirs)
    stmt = fields(so)[0]
    if fields(sb)[0] != stmt or fields(st)[0] != stmt:
        raise Malformed("the three versions' statement lines spell the statement differently")
    if hb != ho or ht != ho:
        raise Malformed("the three versions' headers differ")
    out = list(ho)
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
    """git's text merge of the three files, into OURS. Its status when it
    merges (0, or the number of conflicts, which git caps at 127); when it cannot (`git
    merge-file` refuses binary input, or does not run), OURS is left as it
    is and the status is 1, a conflict for git to report, not a failure of
    the whole merge."""
    try:
        r = subprocess.run(["git", "merge-file", "-p", "--marker-size=%d" % size,
                            "-L", "ours", "-L", "base", "-L", "theirs", "--", ours, base, theirs],
                           stdout=subprocess.PIPE)
    except OSError as e:
        print("golden_merge: cannot run git merge-file: %s; %s left as ours" % (e, ours), file=sys.stderr)
        return 1
    if not 0 <= r.returncode <= 127:
        print("golden_merge: git merge-file cannot merge %s (exit %d); left as ours" % (ours, r.returncode),
              file=sys.stderr)
        return 1
    try:
        write(ours, r.stdout)
    except OSError as e:
        print("golden_merge: cannot write %s: %s" % (ours, e), file=sys.stderr)
        return 1
    return r.returncode


def write(path, data):
    """DATA (bytes) into PATH, replacing it only once all of DATA is written."""
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(prefix=".golden-merge-", dir=d)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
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
        write(ours, merged.encode("utf-8"))
    except OSError as e:
        print("golden_merge: cannot write %s: %s" % (ours, e), file=sys.stderr)
        return 1
    if n:
        print("golden_merge: %s: %d line(s), the statement's or constants', changed differently on both sides"
              % (ours, n), file=sys.stderr)
        return 1
    return 0


# --- Self-test -------------------------------------------------------------

def golden(stmt_fp, *rows, stmt="T", listed=None):
    lines = header_of(listed or stmt) + ["%s statement %s M" % (stmt, stmt_fp * 64)]
    lines += ["%s %s %s %s" % (n, k, fp * 64, m) for n, k, fp, m in rows]
    return "\n".join(lines) + "\n"


def clean_git_env(home):
    """An environment for the self-test's own git commands: no repository
    variables a caller (a hook, say) may have set, no system, global or
    user config or attributes, and no templates."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(HOME=home, XDG_CONFIG_HOME=os.path.join(home, ".config"), GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_ATTR_NOSYSTEM="1", GIT_TEMPLATE_DIR="",
               GIT_CEILING_DIRECTORIES=os.path.dirname(home))
    return env


def selftest():
    # The labels hold «» and π: UTF-8 whatever the locale.
    out_ = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8", errors="strict", line_buffering=True)
    fails = []
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    me = os.path.abspath(__file__)

    def check(name, ok):
        out_.write(("PASS " if ok else "FAIL ") + "golden_merge: " + name + "\n")
        if not ok:
            fails.append(name)

    try:
        tmp = tempfile.mkdtemp(prefix="golden-merge-")
    except OSError as e:
        print("golden_merge: --selftest cannot create its scratch directory: %s" % e, file=sys.stderr)
        return 2
    try:
        env = clean_git_env(tmp)

        def put(name, text):
            p = os.path.join(tmp, name)
            with open(p, "wb") as f:
                f.write(text.encode("utf-8") if isinstance(text, str) else text)
            return p

        def get(p):
            with open(p, "rb") as f:
                return f.read()

        last_err = [""]

        def run(base, ours, theirs, extra=()):
            """The driver's status, its result (bytes), and whether it said it fell back."""
            ps = [put("O", base), put("A", ours), put("B", theirs)]
            r = subprocess.run([sys.executable, "-I", me] + ps + list(extra), env=env, cwd=tmp,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
            last_err[0] = r.stderr
            return r.returncode, get(ps[1]), "using git merge-file" in r.stderr

        def text_merge(base, ours, theirs, size=7):
            ps = [put("tO", base), put("tA", ours), put("tB", theirs)]
            r = subprocess.run(["git", "merge-file", "-p", "--marker-size=%d" % size, "-L", "ours", "-L", "base",
                                "-L", "theirs", "--", ps[1], ps[0], ps[2]], env=env, cwd=tmp,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            return r.returncode, r.stdout

        def b(t):
            return t.encode("utf-8")

        def merges(name, base, ours, theirs, rc_want, want, extra=()):
            """The driver merges per constant (it does not fall back): status
            and bytes exactly."""
            rc, got, fell = run(base, ours, theirs, extra)
            check(name, rc == rc_want and got == b(want) and not fell)

        def falls_back(name, base, ours, theirs):
            """The driver takes git merge-file's path: its status and bytes
            exactly, with the fallback said on stderr."""
            rc, got, fell = run(base, ours, theirs)
            trc, want = text_merge(base, ours, theirs)
            check(name + " falls back to git merge-file (status %d, its exact result)" % trc,
                  0 <= trc <= 127 and rc == trc and got == want and fell)

        A = ("a.x", "def", "1", "M")
        B = ("a.y", "def", "2", "M")
        C = ("a.z", "def", "3", "M")
        base = golden("0", A, B, C)
        x4 = ("a.x", "def", "4", "M")
        x5 = ("a.x", "def", "5", "M")
        y5 = ("a.y", "def", "5", "M")
        z6 = ("a.z", "def", "6", "M")
        ours = golden("0", x4, B, C)
        theirs = golden("0", A, y5, C)

        def lines(*ls):
            return "\n".join(header_of("T") + list(ls)) + "\n"
        S0 = "T statement %s M" % ("0" * 64)

        def r(n, k, fp, m="M"):
            return "%s %s %s %s" % (n, k, fp * 64, m)

        trc, tout = text_merge(base, ours, theirs)
        check("git's text merge stops on adjacent changes (the case the driver is for: status %d)" % trc,
              trc == 1 and tout.count(b"<<<<<<< ours\n") == 1)
        merges("adjacent constants changed on each side merge cleanly", base, ours, theirs, 0, golden("0", x4, y5, C))
        merges("a change on our side only is kept", base, ours, base, 0, ours)
        merges("a change on their side only is taken", base, base, theirs, 0, theirs)
        merges("the same change on both sides is taken once", base, ours, ours, 0, ours)
        merges("module and kind changes merge per constant", base, golden("0", ("a.x", "def", "1", "N"), B, C),
               golden("0", A, B, ("a.z", "opaque", "3", "M")),
               0, golden("0", ("a.x", "def", "1", "N"), B, ("a.z", "opaque", "3", "M")))
        w6 = ("a.w", "ctor", "6", "M")
        b7 = ("b.a", "def", "7", "M")
        merges("an addition on ours and a removal on theirs merge, in name order",
               base, golden("0", w6, A, B, C), golden("0", A, B), 0, golden("0", w6, A, B))
        merges("a removal on ours and an addition on theirs merge, in name order",
               base, golden("0", A, C), golden("0", A, B, C, b7), 0, golden("0", A, C, b7))
        merges("the same removal on both sides is taken once", base, golden("0", A, C), golden("0", A, C), 0, golden("0", A, C))
        merges("the same addition on both sides is taken once",
               base, golden("0", A, B, C, b7), golden("0", A, B, C, b7), 0, golden("0", A, B, C, b7))
        # Code-point order ("Z" < "a" < "«"), and «» names with spaces, two
        # of which differ only after the space, one changed on each side.
        q1, q2 = ("«x w».z", "def", "8", "M"), ("«x y».z", "def", "9", "M")
        merges("names sort by code point, and names with spaces in «» key their own lines",
               golden("0", A, q1, q2), golden("0", ("Z.q", "def", "8", "M"), A, ("«x w».z", "def", "a", "M"), q2),
               golden("0", A, q1, ("«x y».z", "def", "b", "«M N»")),
               0, golden("0", ("Z.q", "def", "8", "M"), A, ("«x w».z", "def", "a", "M"), ("«x y».z", "def", "b", "«M N»")))
        merges("a constant changed differently on both sides is a conflict on its line only (exit 1)",
               base, golden("0", x4, B, z6), golden("0", x5, B, C), 1,
               lines(S0, "<<<<<<< ours", r("a.x", "def", "4"), "=======", r("a.x", "def", "5"), ">>>>>>> theirs",
                     r("a.y", "def", "2"), r("a.z", "def", "6")))
        merges("a change on ours against a removal on theirs is a conflict (exit 1)",
               base, golden("0", A, ("a.y", "def", "4", "M"), C), golden("0", A, C), 1,
               lines(S0, r("a.x", "def", "1"), "<<<<<<< ours", r("a.y", "def", "4"), "=======", ">>>>>>> theirs",
                     r("a.z", "def", "3")))
        merges("a removal on ours against a change on theirs is a conflict (exit 1)",
               base, golden("0", A, C), golden("0", A, ("a.y", "def", "4", "M"), C), 1,
               lines(S0, r("a.x", "def", "1"), "<<<<<<< ours", "=======", r("a.y", "def", "4"), ">>>>>>> theirs",
                     r("a.z", "def", "3")))
        merges("two different additions of one name are a conflict (exit 1)",
               base, golden("0", A, B, C, b7), golden("0", A, B, C, ("b.a", "def", "8", "M")), 1,
               lines(S0, r("a.x", "def", "1"), r("a.y", "def", "2"), r("a.z", "def", "3"),
                     "<<<<<<< ours", r("b.a", "def", "7"), "=======", r("b.a", "def", "8"), ">>>>>>> theirs"))
        merges("the statement's line changed differently on both sides is a conflict, the rest merged (exit 1)",
               base, golden("1", A, B, C), golden("2", A, y5, C), 1,
               lines("<<<<<<< ours", "T statement %s M" % ("1" * 64), "=======", "T statement %s M" % ("2" * 64),
                     ">>>>>>> theirs", r("a.x", "def", "1"), r("a.y", "def", "5"), r("a.z", "def", "3")))
        merges("the statement's line changed on one side merges", base, golden("1", A, B, C), theirs, 0, golden("1", A, y5, C))
        merges("a golden with no constants merges (a statement change on one side)",
               golden("0"), golden("1"), golden("0"), 0, golden("1"))
        merges("a header spelling the statement with «» quotes, as its list may, merges",
               golden("0", A, B, C, listed="«T»"), golden("0", x4, B, C, listed="«T»"),
               golden("0", A, y5, C, listed="«T»"), 0, golden("0", x4, y5, C, listed="«T»"))
        merges("the marker size git passes (%L) sizes the markers", base, ours, golden("0", x5, B, C), 1,
               lines(S0, "<" * 11 + " ours", r("a.x", "def", "4"), "=" * 11, r("a.x", "def", "5"), ">" * 11 + " theirs",
                     r("a.y", "def", "2"), r("a.z", "def", "3")), ["11"])
        merges("a marker size past 9999, which git accepts, is used", base, ours, golden("0", x5, B, C), 1,
               lines(S0, "<" * 10000 + " ours", r("a.x", "def", "4"), "=" * 10000, r("a.x", "def", "5"),
                     ">" * 10000 + " theirs", r("a.y", "def", "2"), r("a.z", "def", "3")), ["10000"])
        merges("several conflicts are each written, with the clean edits between and after them (exit 1)",
               golden("0", A, B, C, b7), golden("1", A, B, z6, b7), golden("2", A, y5, ("a.z", "def", "7", "M"),
                                                                       ("b.a", "def", "9", "M")), 1,
               lines("<<<<<<< ours", "T statement %s M" % ("1" * 64), "=======", "T statement %s M" % ("2" * 64),
                     ">>>>>>> theirs", r("a.x", "def", "1"), r("a.y", "def", "5"), "<<<<<<< ours", r("a.z", "def", "6"),
                     "=======", r("a.z", "def", "7"), ">>>>>>> theirs", r("b.a", "def", "9")))
        check("their count is said on stderr (2 lines, the statement's and a constant's)",
              "2 line(s), the statement's or constants', changed differently" in last_err[0])
        e1, e2 = base.replace("(its type)", "(edited)"), base.replace("(its type)", "(changed)")
        trc, want = text_merge(base, e1, e2, 11)
        rc, got, fell = run(base, e1, e2, ["11"])
        check("the marker size reaches git merge-file on a fallback",
              trc == 1 and rc == 1 and got == want and fell and b"=" * 11 + b"\n" in got)
        # Inputs that are not the writer's: git's text merge, exactly. Each
        # fixture breaks one rule and is otherwise a golden.
        falls_back("a fingerprint that is not 64 hex digits",
                   base, base.replace("a.y def " + "2" * 64, "a.y def 22"), golden("0", A, B, z6))
        falls_back("a 65-digit fingerprint",
                   base, base.replace("a.y def " + "2" * 64, "a.y def " + "2" * 65), golden("0", A, B, z6))
        falls_back("a fingerprint with an upper-case hex digit",
                   base, base.replace("a.y def " + "2" * 64, "a.y def " + "2" * 63 + "A"), golden("0", A, B, z6))
        falls_back("a 64-character fingerprint that is not hex",
                   base, base.replace("a.y def " + "2" * 64, "a.y def " + "g" * 64), golden("0", A, B, z6))
        falls_back("a theorem row (the writer skips theorems)", base, golden("0", ("a.x", "theorem", "1", "M"), B, C),
                   golden("0", A, y5, C))
        falls_back("an unknown kind", base, golden("0", ("a.x", "deff", "1", "M"), B, C), golden("0", A, y5, C))
        falls_back("a doubled space", base, base.replace("a.x def", "a.x  def"), golden("0", A, y5, C))
        falls_back("an empty last field", base, base.replace(" M\na.y", " \na.y"), golden("0", A, B, z6))
        falls_back("a C1 control character (U+0085) in the statement line's module field", base,
                   base.replace("0" * 64 + " M\n", "0" * 64 + " M\x85\n", 1), golden("0", A, y5, C))
        falls_back("a tab in a row's module field", base, base.replace("1" * 64 + " M\n", "1" * 64 + " M\t\n"),
                   golden("0", A, y5, C))
        falls_back("a fifth field", base, base.replace("a.x def " + "1" * 64 + " M", "a.x def " + "1" * 64 + " M extra"),
                   golden("0", A, y5, C))
        falls_back("rows out of order", base, golden("0", B, A, C), golden("0", A, B, z6))
        falls_back("a name listed twice", base, golden("0", A, A, B, C), golden("0", A, B, z6))
        # "Q" < "T" < "a": the row named as the statement is in order.
        falls_back("a constant named as the statement", golden("0", ("Q", "def", "9", "M"), A, B, C),
                   golden("0", ("Q", "def", "9", "M"), ("T", "def", "5", "M"), A, B, C),
                   golden("0", ("Q", "def", "9", "M"), A, y5, C))
        # The writer's header, broken alike in all three versions (each
        # keeps its own edit), so that each file's own check rejects it.
        def all3(name, f):
            falls_back(name + ", in all three versions", f(base), f(ours), f(theirs))
        all3("the first header line's text changed",
             lambda t: t.replace("(scripts/StatementDeps.lean)", "(scripts/Other.lean)"))
        all3("the second header line's text changed", lambda t: t.replace("(its type)", "(its type, edited)"))
        all3("the third header line's text changed", lambda t: t.replace("*Ground rules*", "*Ground rule*"))
        all3("a header line missing", lambda t: t.replace("# Changes need human review (PLAN.md, *Ground rules*).\n", ""))
        all3("a header naming another statement than line 4",
             lambda t: t.replace("statement of T depends", "statement of U depends"))
        all3("a fourth line that is not of kind statement", lambda t: t.replace("T statement", "T def"))
        # Each version is a golden of T, and one comparison across them
        # fails: a header, or a statement line, spells T as «T» in base
        # only or in theirs only (ours is the reference).
        falls_back("base's header spelling the statement «T», the others T",
                   golden("0", A, B, C, listed="«T»"), ours, theirs)
        falls_back("theirs' header spelling the statement «T», the others T",
                   base, ours, golden("0", A, y5, C, listed="«T»"))
        falls_back("base's statement line spelling it «T», the others T",
                   golden("0", A, B, C, stmt="«T»", listed="T"), ours, theirs)
        falls_back("theirs' statement line spelling it «T», the others T",
                   base, ours, golden("0", A, y5, C, stmt="«T»", listed="T"))
        falls_back("a missing final newline", base, base.rstrip("\n"), golden("0", A, B, z6))
        # Two separated text conflicts: git merge-file's count (2) is the status.
        fill = tuple(("f.%d" % i, "def", "c", "M") for i in range(8))
        g7 = ("g.a", "def", "7", "M")
        mb = golden("0", A, *fill, g7).replace("(its type)", "(base)")
        bad_o = golden("0", A, *fill, g7).replace("(its type)", "(edited)").replace("g.a def " + "7" * 64, "g.a def " + "8" * 64)
        bad_t = golden("0", A, *fill, g7).replace("(its type)", "(changed)").replace("g.a def " + "7" * 64, "g.a def " + "9" * 64)
        rc2, got2, fell2 = run(mb, bad_o, bad_t)
        trc2, want2 = text_merge(mb, bad_o, bad_t)
        check("a fallback with several text conflicts keeps git merge-file's count as its status (%d)" % trc2,
              trc2 >= 2 and rc2 == trc2 and got2 == want2 and fell2)
        falls_back("no statement line", base, "\n".join(header_of("T")) + "\n", golden("0", A, y5, C))
        falls_back("an empty base (an add/add merge)", "", ours, theirs)
        falls_back("text that is not UTF-8 (in a module field of a valid row)", base,
                   b(base).replace(b"3" * 64 + b" M\n", b"3" * 64 + b" M\xff\n"), golden("0", A, y5, C))
        falls_back("an unclosed « (in the module field: the four fields stay)", base,
                   golden("0", ("a.x", "def", "1", "«M"), B, C), golden("0", A, y5, C))
        # git merge-file refuses a NUL near a file's start as binary (exit
        # 255): ours is kept,
        # and the status is a conflict (1), not a failure of the merge.
        nul = base.replace("a.x def", "a.x\x00 def")
        rc, got, fell = run(base, nul, golden("0", A, y5, C))
        trc, _ = text_merge(base, nul, golden("0", A, y5, C))
        check("a NUL, which git merge-file refuses (exit %d), leaves ours as it is, a conflict (exit 1)" % trc,
              not 0 <= trc <= 127 and rc == 1 and got == b(nul) and fell)
        # A write that fails leaves ours as it was, a conflict (exit 1), on
        # the per-constant path and on the fallback: drive() is called here,
        # with a write() that raises in place of the real one.
        def no_write(path, data):
            raise OSError("injected write failure")
        g_ = globals()
        for what, o_ in (("a per-constant merge", ours), ("a fallback", ours.replace("(its type)", "(edited)"))):
            po, pa, pb = put("O", base), put("A", o_), put("B", theirs)
            real_write, real_err, err_ = g_["write"], sys.stderr, io.StringIO()
            # The fallback's git merge-file runs with the self-test's git
            # environment, in its scratch directory.
            real_env, real_cwd = dict(os.environ), os.getcwd()
            try:
                g_["write"], sys.stderr = no_write, err_
                os.environ.clear()
                os.environ.update(env)
                os.chdir(tmp)
                rc_ = drive(po, pa, pb)
            finally:
                os.chdir(real_cwd)
                os.environ.clear()
                os.environ.update(real_env)
                g_["write"], sys.stderr = real_write, real_err
            check("a result that cannot be written leaves ours as it is, a conflict (exit 1), on %s" % what,
                  rc_ == 1 and get(pa) == b(o_) and "injected write failure" in err_.getvalue()
                  and ("using git merge-file" in err_.getvalue()) == (what == "a fallback"))
        # write() itself: a failure after the result is written but before
        # it replaces the file keeps the file as it was, and removes the
        # temporary file.
        wd = os.path.join(tmp, "w")
        os.makedirs(wd)
        pw = put(os.path.join("w", "A"), "old\n")

        def no_replace(src_, dst_):
            raise OSError("injected replace failure")
        real_replace = os.replace
        try:
            os.replace = no_replace
            write(pw, b"new\n")
            raised = False
        except OSError:
            raised = True
        finally:
            os.replace = real_replace
        check("write(): a replacement that fails keeps the file as it was and leaves no temporary file",
              raised and get(pw) == b"old\n" and os.listdir(wd) == ["A"])
        # Every golden of the tree, merged with itself, is itself, and its
        # header names its file. One the driver parses is merged per
        # constant, which also shows that its order is the tool's. One it
        # does not parse (the writer can emit a control character in a «»
        # name, or an unquoted name with a space, as `#two words`) goes
        # through the driver itself and must take the fallback.
        gdir = os.path.join(root, "tests", "statement-deps")
        names = sorted(n for n in os.listdir(gdir) if n.endswith(".txt") and n != "elided.txt")
        check("the tree has goldens to check (%d)" % len(names), len(names) > 0)
        # The header the self-test's fixtures share with the driver is the
        # one in the writer's source.
        h_ = header_of("{s}")
        src = read(os.path.join(root, "scripts", "StatementDeps.lean"))
        check("the header is StatementDeps.lean's, as its source spells it",
              ('s!"%s\\n\\\n        %s\\n\\\n        %s\\n"' % tuple(h_)) in src)
        parsed = 0
        for n in names:
            try:
                t = read(os.path.join(gdir, n))
            except (UnicodeDecodeError, OSError) as e:
                check("%s reads as UTF-8 (%s)" % (n, e), False)
                continue
            h = HEADER1.match(t.split("\n")[0])
            named = h is not None and n == h.group(1) + ".txt"
            try:
                m, c = merge_text(t, t, t)
                check("%s parses, merges with itself to itself byte for byte, and its header names its file" % n,
                      named and c == 0 and m == t)
                parsed += 1
            except Malformed as e:
                # git merge-file merges it with itself to itself (exit 0), or
                # refuses it as binary (a NUL near its start), and the driver
                # then keeps ours as it is (exit 1).
                rc, got, fell = run(t, t, t)
                trc, _ = text_merge(t, t, t)
                rc_want = 0 if trc == 0 else 1 if not 0 <= trc <= 127 else None
                check("%s does not parse (%s); the driver falls back on it and gives it back byte for byte "
                      "(exit %s), and its header names its file" % (n, e, rc_want),
                      named and rc_want is not None and rc == rc_want and got == b(t) and fell)
        check("the driver parses goldens of the tree (%d of %d)" % (parsed, len(names)), parsed > 0)
        # The goldens statement-deps.sh writes: its two lists, read by its
        # own parser, each with mt_list set explicitly.
        sh = ('cd "$1" && mt_stmt=0 && mt_list=scripts/main-theorems.txt && . scripts/main-theorems.sh && a=("${mt_names[@]}") && '
              'mt_list=scripts/main-statements.txt && . scripts/main-theorems.sh && '
              'printf "%s\\n" "${#a[@]}" "${#mt_names[@]}" "${a[@]}" "${mt_names[@]}"')
        r_ = subprocess.run(["bash", "-c", sh, "sh", root], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out = r_.stdout.decode("utf-8").split("\n")
        ok = r_.returncode == 0 and len(out) > 2 and re.match(r"^[0-9]+$", out[0]) and re.match(r"^[0-9]+$", out[1])
        na, ns = (int(out[0]), int(out[1])) if ok else (0, 0)
        listed = out[2:2 + na + ns] if ok else []
        check("main-theorems.txt and main-statements.txt each give names, as statement-deps.sh parses them (%d, %d)" % (na, ns),
              bool(ok) and na > 0 and ns > 0 and len(listed) == na + ns and not set(listed[:na]) & set(listed[na:]))
        # A scratch repository with this tree's .gitattributes and no other
        # attribute source, and a git with no config of the caller's.
        rep = os.path.join(tmp, "repo")
        os.makedirs(os.path.join(rep, "scripts"))
        os.makedirs(os.path.join(rep, "tests", "statement-deps"))
        os.makedirs(os.path.join(rep, "sub"))
        shutil.copy(me, os.path.join(rep, "scripts", "golden_merge.py"))
        shutil.copy(os.path.join(root, ".gitattributes"), os.path.join(rep, ".gitattributes"))

        def git(*a, cwd=rep):
            return subprocess.run(["git"] + list(a), cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  universal_newlines=True)

        def do(*steps):
            """STEPS in order (git argument tuples, or functions that write
            a file): None, or the first git command that failed."""
            for s_ in steps:
                if callable(s_):
                    s_()
                    continue
                r_ = git(*s_)
                if r_.returncode:
                    return "git %s: exit %d: %s" % (" ".join(s_), r_.returncode, r_.stderr.strip())
            return None
        err = do(("init", "-q"), ("config", "user.name", "t"), ("config", "user.email", "t@t"),
                 ("config", "commit.gpgsign", "false"), ("config", "core.hooksPath", os.devnull),
                 ("config", "merge.stmtdeps.driver", "python3 -I scripts/golden_merge.py %O %A %B %L"))
        check("the scratch repository is set up" + ("" if err is None else " (%s)" % err), err is None)
        if err is None:
            # .gitattributes routes every golden statement-deps.sh writes,
            # and only the goldens; the root import lists merge by union.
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
            want["TrackerTheorems/TrackerTheorems.lean"] = "unspecified"
            want["VerifiedCCSpec.lean"] = "unspecified"
            want["VerifiedCC/VerifiedCC.lean"] = "unspecified"
            r_ = subprocess.run([b"git", b"check-attr", b"-z", b"merge", b"--"] + [p.encode("utf-8") for p in sorted(want)],
                                cwd=rep, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            parts = r_.stdout.decode("utf-8").split("\0")
            got = {parts[i]: parts[i + 2] for i in range(0, len(parts) - 2, 3)}
            for p in sorted(want):
                check(".gitattributes: %s merges as %s" % (p, want[p]), r_.returncode == 0 and got.get(p) == want[p])
            # Through git itself, from a subdirectory (git runs the driver
            # from the worktree's top), with the documented config: a clean
            # merge, and a conflicting one with a marker size from
            # .gitattributes (%L).
            with open(os.path.join(rep, ".gitattributes"), "a", encoding="utf-8") as f:
                f.write("/tests/statement-deps/T.txt conflict-marker-size=11\n")
            g = os.path.join(rep, "tests", "statement-deps", "T.txt")

            def put_g(t):
                with open(g, "w", encoding="utf-8") as f:
                    f.write(t)
            err = do(lambda: put_g(base), ("add", "-A"), ("commit", "-qm", "base"), ("branch", "base"))
            for br, t in (("side", theirs), ("side2", golden("0", x5, B, C)), ("ours", ours)):
                err = err or do(("checkout", "-qb", br, "base"), lambda t=t: put_g(t), ("commit", "-qam", br))
            check("the scratch branches are set up" + ("" if err is None else " (%s)" % err), err is None)
            if err is None:
                m1 = git("merge", "-q", "--no-edit", "side", cwd=os.path.join(rep, "sub"))
                check("through git: adjacent changes merge cleanly with the documented config",
                      m1.returncode == 0 and read(g) == golden("0", x4, y5, C))
                m2 = git("merge", "-q", "--no-edit", "side2", cwd=os.path.join(rep, "sub"))
                u = git("diff", "--name-only", "--diff-filter=U")
                check("through git: a constant changed differently on both sides is a conflict on its line, with %L's markers",
                      m2.returncode == 1 and u.returncode == 0 and u.stdout.strip() == "tests/statement-deps/T.txt"
                      and read(g) == lines(S0, "<" * 11 + " ours", r("a.x", "def", "4"), "=" * 11, r("a.x", "def", "5"),
                                           ">" * 11 + " theirs", r("a.y", "def", "5"), r("a.z", "def", "3")))
                # An add/add merge: the driver's fallback, with its labels,
                # and the conflict reaches the index.
                gu = os.path.join(rep, "tests", "statement-deps", "U.txt")
                u1, u2 = golden("0", A, stmt="U"), golden("0", x4, stmt="U")

                def put_u(t):
                    with open(gu, "w", encoding="utf-8") as f:
                        f.write(t)
                err = do(("merge", "--abort"),
                         ("checkout", "-qb", "add1", "base"), lambda: put_u(u1), ("add", "-A"), ("commit", "-qm", "add1"),
                         ("checkout", "-qb", "add2", "base"), lambda: put_u(u2), ("add", "-A"), ("commit", "-qm", "add2"))
                m3 = git("merge", "-q", "--no-edit", "add1") if err is None else None
                u = git("diff", "--name-only", "--diff-filter=U")
                _, want3 = text_merge("", u2, u1)
                check("through git: an add/add of a golden is the driver's text merge, a conflict in the index"
                      + ("" if err is None else " (%s)" % err),
                      err is None and m3.returncode == 1 and u.returncode == 0
                      and u.stdout.strip() == "tests/statement-deps/U.txt" and get(gu) == want3)
    except OSError as e:
        print("golden_merge: --selftest cannot set up or run a case: %s" % e, file=sys.stderr)
        return 2
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    out_.write("golden_merge: %d failed\n" % len(fails))
    out_.flush()
    return 1 if fails else 0


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    size = 7
    # git's marker sizes are positive C ints.
    if len(argv) == 4 and re.fullmatch(r"[1-9][0-9]{0,9}", argv[3]) and int(argv[3]) <= 2147483647:
        size = int(argv[3])
    elif len(argv) != 3:
        print("usage: golden_merge.py BASE OURS THEIRS [MARKER-SIZE] | golden_merge.py --selftest", file=sys.stderr)
        return 2
    return drive(argv[0], argv[1], argv[2], size)

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
