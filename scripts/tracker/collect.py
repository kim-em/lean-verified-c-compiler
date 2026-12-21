# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/collect.py: compile the tracker's programs with lean-cc,
gcc and clang and record what happened (docs/TRACKER.md).

For each program of scripts/tracker/programs.toml and each optimisation
level, every source is compiled separately with -c by each compiler, and
timed. Where every unit compiles and the program links, it is linked; a
row with `run = true` (a classic, or a package row such as sqlite3-shell)
is also run, and its output is compared with gcc -O1's. lean-cc's
diagnostics at -O1 (the "... [CODE]" error lines, and the driver's
own refusals under their driver.* codes, a refused option as driver.option)
are recorded, with
their locations relative to the program's record, to this repository or,
for a file under the generation directory, as generated/FILE (system headers keep their path). The fetched
inputs come from bench/fetch.sh's cache ($BENCH_CACHE, default
.cache/bench), which is verified (bench/fetch.sh --verify-only) before
anything is compiled; a row may also use this repository's files, what
its generation step writes, and (the Lean rows) the toolchain's lean.h
and runtime archives.

Run with python3 -I. Usage:
  collect.py --lean-cc PATH --out FILE [--gcc gcc] [--clang auto|none|PATH]
             [--levels=-O0,-O1,-O2,-O3,-Os] [--reps N] [--only a,b]
"""
import argparse
import datetime
import errno
import hashlib
import importlib.util
import json
import os
import platform
import re
import shlex
import shutil
import signal
import stat
import statistics
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I omits it
import procgroup  # noqa: E402
import theoremunits  # noqa: E402
import tomlsubset  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
SCHEMA = "lvcc-tracker-results/3"
LEVELS = ["-O0", "-O1", "-O2", "-O3", "-Os"]
DIAG_LEVEL = "-O1"
TIMEOUT = 900
# The dialect every compiler is given, lean-cc's default (GNU C17), so that
# every compiler sees the same language whatever its own default (GCC 15
# and later default to GNU C23).
STD = "-std=gnu17"
# A diagnostic line: "FILE:LINE:COL: error: MESSAGE [CODE]", or without a
# location "error: MESSAGE [CODE]" or "TOOL: error: MESSAGE [CODE]" (the
# frontend's form, "lean-cfront: error: ...", LeanCFrontend/Diagnostic.lean).
DIAG_RE = re.compile(r"^(?:(?P<file>.*?):(?P<line>\d+):(?P<col>\d+): |[A-Za-z][\w-]*: )?error: "
                     r"(?P<msg>.*?)\s*\[(?P<code>[a-z][a-z0-9-]*(?:\.[a-z0-9-]+)+)\]\s*$")
DIAG_CODE = re.compile(r"\[(?P<code>[a-z][a-z0-9-]*(?:\.[a-z0-9-]+)+)\]\s*$")
DIAG_HEAD = re.compile(r"(?:(?P<file>.*?):(?P<line>\d+):(?P<col>\d+): |[A-Za-z][\w-]*: )?error: ")


class _DiagMatch:
    """DIAG.match's result: the groups of DIAG_RE's match."""

    def __init__(self, groups):
        self._groups = groups

    def group(self, name):
        return self._groups[name]

    def groupdict(self):
        return dict(self._groups)


class _Diag:
    """DIAG_RE's match (`DIAG.match(x)`, its groups), in linear time: its
    trailing code is found first, and a line whose text before it (but for
    the whitespace there, which `\\s*` may take) holds a newline, which
    neither the file nor the message may cross, has none. Otherwise the
    head (DIAG_HEAD, each candidate file ending at its first `:LINE:COL: `)
    is matched against the text before the code, and the message is the
    rest of that text less its trailing whitespace (str.rstrip strips what
    `\\s` matches), so no position is read more than a fixed number of
    times (DIAG_RE would rescan the line from each candidate file, and an
    interior run of whitespace from each of its positions)."""

    @staticmethod
    def match(x):
        m = DIAG_CODE.search(x)
        if m is None:
            return None
        head = x[:m.start()]
        if "\n" in head.rstrip():
            return None
        h = DIAG_HEAD.match(head)
        if h is None:
            return None
        return _DiagMatch(dict(file=h.group("file"), line=h.group("line"), col=h.group("col"),
                               msg=head[h.end():].rstrip(), code=m.group("code")))


DIAG = _Diag()
MAX_DIAGS = 50000
# The driver's summaries after the diagnostics they count
# (Driver/Frontend.lean); every other "lean-cc: ..." line is a message of
# its own and is kept.
SUMMARY = re.compile(r"^lean-cc: .*(: outside the slice \(\d+ reasons? above\)|: rejected by lean-c-frontend"
                     r"|: violates a constraint \(C17 6\.8\.5p3\) that the elaborated program no longer shows)$",
                     re.S)  # also one that join_refusals put back together
MAX_OTHER = 20
# How the driver reports a failure and a rejection, as
# scripts/codegen-baseline.sh reads them (its `bug` and `rejected`
# patterns, and its rule for a missing include; keep them in step). A
# failure is a bug of lean-cc, a failure of its infrastructure (the host
# preprocessor, a probe), one of its implementation limits (C17 5.2.4.1),
# or a missing include (the tracker's configuration, not the program):
# never a refusal, whatever else the output says. A rejection is the
# driver's own refusal of the program, the last line of its output.
# Each pattern is matched from the line's end first (BUG_CODE, its
# trailing code; BUG_DRIVER's endings), and only then is `: error: `
# looked for before it, so that a long line holding many `: error: `
# (a `#error` diagnostic quoting them) is read in linear time.
BUG_CODE = re.compile(
    r"\[(cpp\.(failed|probe|target|compiler|dialect|external-unavailable|file-not-found|"
    r"diagnostic-limit|output-limit|expansion-limit|expansion-depth|include-depth|if-depth|include-not-found)|"
    r"parse\.too-deeply-nested|init\.too-deep|unsupported\.(init-size|json-depth)|"
    r"decl\.(array-too-large|type-too-large)|bounds\.size|internal\.[a-z0-9.-]+)\]$")
BUG_MEMBER = ": error: a member at an offset of 2^62 bytes or more is outside the slice [slice.member]"
BUG_DRIVER = re.compile(
    r"^lean-cc: .*(; this is a bug in lean-c-frontend|; this is a bug in lean-cc.s intake)$"
    r"|^lean-cc: the host gcc failed to answer .* \(exit status -?[0-9]+\)$")
BUG_LEAN_CC = "(a bug in lean-cc: "
BUG_PROBE = re.compile(r"\[[a-z0-9.-]+\]$")
BUG_PROBE_TEXT = re.compile(r": the frontend.s preprocessor probe failed: ")


class _Bug:
    """The failure lines (`BUG.search(x)`, true or false): `...: error:
    ...[CODE]` with a failure code, the slice.member refusal at 2^62 bytes,
    and the driver's bug and infrastructure messages, each on one line (as
    a regular expression whose `.` does not cross a newline, and whose `$`
    also matches before a final one)."""

    @staticmethod
    def coded(x):
        """Whether X is a failure by its diagnostic code (`...: error:
        ...[CODE]`, or the slice.member refusal), rather than a driver
        message: a frontend or intake error, which lean-cc reports only
        before it reaches its located refusals."""
        one = x[:-1] if x.endswith("\n") else x
        m = BUG_CODE.search(x)
        if m and x.find(": error: ", x.rfind("\n", 0, m.start()) + 1, m.start()) >= 0:
            return True
        return one.endswith(BUG_MEMBER)

    @staticmethod
    def search(x):
        one = x[:-1] if x.endswith("\n") else x
        m = BUG_CODE.search(x)
        if m and x.find(": error: ", x.rfind("\n", 0, m.start()) + 1, m.start()) >= 0:
            return True
        if one.endswith(BUG_MEMBER):
            return True
        if not one.startswith("lean-cc: "):
            return False
        # `^lean-cc: .*\(a bug in lean-cc: [^)]*\)$`: the opening after
        # the `)` before the last, on the first line (`[^)]*` may cross
        # newlines, `.*` may not).
        if one.endswith(")"):
            k = one.find(BUG_LEAN_CC, max(one.rfind(")", 0, len(one) - 1) + 1, len("lean-cc: ")))
            if k >= 0 and "\n" not in one[:k]:
                return True
        if "\n" in one:
            return False
        if BUG_DRIVER.search(one):
            return True
        m, k = BUG_PROBE.search(one), BUG_PROBE_TEXT.search(one, len("lean-cc: "))
        return bool(m and k and k.end() <= m.start())


BUG = _Bug()
# A Lean panic or uncaught exception is a failure even when lean-cc then
# exits 0, unless the line is a rendered diagnostic (a `#line` directive
# can name a file `PANIC at ...`), as in scripts/codegen-baseline.sh.
# Lean's own formats: `PANIC at [DECL ]MODULE:LINE:COL: MESSAGE`
# (mkPanicMessageWithDecl, mkPanicMessage) and
# `uncaught exception: MESSAGE`. Matched in full, so that a fragment of a
# diagnostic split over lines by a newline in a #line name (C17 6.10.4)
# that merely begins `PANIC at ` is not one; a name crafted to reproduce
# the whole format still would be (as in codegen-baseline.sh, looser).
# The runtime's own panics, which may also return a default value and
# let lean-cc go on to exit 0: `INTERNAL PANIC: MESSAGE`, `PANIC: MESSAGE`
# (lean_internal_panic, the promise's), and the messages of its bounds
# checks, matched in full (`Error: index out of bounds`, lean_array_get_panic
# and lean_array_set_panic; String.get!'s).
PANIC = re.compile(r"^((INTERNAL )?PANIC at (\S+ )?\S+:\d+:\d+: |uncaught exception: |INTERNAL PANIC: |PANIC: "
                   r"|Error: index out of bounds$|Error: invalid `String\.Pos` at `String\.get!`$)")
DIAGLINE_RE = re.compile(r":[0-9]+:[0-9]+: ((warning|error|fatal error): .*\[[^]]+\]|note: .*)$")
DIAGLINE_NOTE = re.compile(r":[0-9]+:[0-9]+: note: ")
DIAGLINE_HEAD = re.compile(r":[0-9]+:[0-9]+: (?:warning|error|fatal error): ")
BRACKET_OR_NEWLINE = re.compile(r"[\[\n]")


class _DiagLine:
    """Whether DIAGLINE_RE matches (`DIAGLINE.search(x)`, true or false),
    in linear time. Its `.` does not cross a newline and its `$` also
    matches before a final one, so: a `:LINE:COL: note: ` on the last
    line; or a `]` at the end, and between the `]` before it and that end
    (`[^]]+`, which may cross newlines) a `[` with at least one character
    after it, after a `:LINE:COL: warning: ` (or `error: `, `fatal
    error: `) on the same line. Each such head and each `[` and newline
    is read once, where the regular expression rescans the line from each
    head."""

    @staticmethod
    def search(x):
        one = x[:-1] if x.endswith("\n") else x
        if DIAGLINE_NOTE.search(one, one.rfind("\n") + 1):
            return True
        if not one.endswith("]"):
            return False
        r = len(one) - 1
        q = one.rfind("]", 0, r)
        ends = [h.end() for h in DIAGLINE_HEAD.finditer(one, 0, r - 1)]
        line_start = one.rfind("\n", 0, q + 1) + 1
        k, best = 0, -1
        for b in BRACKET_OR_NEWLINE.finditer(one, q + 1, r - 1):
            p = b.start()
            while k < len(ends) and ends[k] <= p:
                best, k = ends[k], k + 1
            if one[p] == "\n":
                line_start = p + 1
            elif best >= line_start:
                return True
        return False


DIAGLINE = _DiagLine()


def failure_line(x):
    return bool(BUG.search(x)) or (bool(PANIC.match(x)) and not DIAGLINE.search(x))


def failure_in(lines):
    return any(failure_line(x) for x in lines)


# The codes of the driver's own refusals that say "outside the verified
# subset" (Driver/Frontend.lean,
# Driver/CUnit.lean: "lean-cc: FILE[:LINE:COL]: MESSAGE [driver.CODE]";
# each built by Driver.subsetRefusal, Driver/Refusal.lean, whose codes
# tests/tracker_test.py checks are these).
DRIVER_REFUSAL_CODES = ("overflow", "overflow-check", "folded-rem", "bool-init", "visibility",
                        "hidden-library", "hidden-sysdef", "alignof-function", "alignof-assign",
                        "stmt-expr-decl", "stmt-expr-attr", "alignof-comma")
DRIVER_CODED = r" \[(?P<dcode>driver\.(?:" + "|".join(DRIVER_REFUSAL_CODES) + r"))\]"
DRIVER_CODED_LINE = re.compile(r"^lean-cc: .*" + DRIVER_CODED + r"$", re.S)
REJECTED = re.compile(
    r"^lean-cc: .*(: outside the slice \([0-9]+ reasons? above\)|: rejected by lean-c-frontend|"
    r": violates a constraint \(C17 6\.8\.5p3\) that the elaborated program no longer shows|"
    + DRIVER_CODED + r")$",
    re.S)  # `.` crosses the newlines of a refusal join_refusals put back together
# REJECTED's ending alone, which the last line of a split refusal holds
# (the newlines are in the `#line` name, before the message).
assert REJECTED.pattern.startswith("^lean-cc: .*")
REJECTED_END = re.compile(REJECTED.pattern[len("^lean-cc: .*"):])
# The opening of the driver's one refusal whose `#line` name comes after
# its known text: the folded constant expression's position (` at
# NAME:LINE:COL`, Driver/Frontend.lean). Up to the last line with its
# ending (OPEN_REFUSAL_END; the refusal is the driver's last output),
# every line after it is its name's, even one that begins `lean-cc: ` or
# looks like a failure.
OPEN_REFUSAL = re.compile(r"^lean-cc: .*: a constant expression overflows \(C11 6\.6p4\) at ")
OPEN_REFUSAL_END = re.compile(r"; the frontend folded it, so it is outside the verified subset "
                              r"\(checked in system headers too\) \[driver\.overflow\]$")


# The endings only the driver's located refusals have (the folded '%',
# the _Bool initialiser and the GNU folds of issues #980 and #997, Driver/Frontend.lean): a line with one but no
# located start before it is a fragment of a `#line` name
# (`part (as of sizeof), which is discarded [driver.folded-rem]\nlean-cc:
# other.c`), not a
# whole refusal.
LOCATED_ONLY_END = re.compile(r"(\(as of sizeof\), which is discarded \[driver\.folded-rem\]"
                              r"|as another integer object's\) \[driver\.bool-init\]"
                              r"|\(issue #980; refused until lean-c-frontend fixes it\) "
                              r"\[driver\.(?:alignof-function|alignof-assign|stmt-expr-decl)\]"
                              r"|\(issue #997; refused until lean-c-frontend fixes it\) \[driver\.stmt-expr-attr\])$")


# The known start of the driver's located refusals (DRIVER_LOCATED), after
# the presumed name and its position: on the record's last line, since
# their message holds no newline.
LOCATED_REFUSAL_TAIL = re.compile(r":\d+:\d+: (?:a '%' \(or '%='\) that the program|this token of the initialiser "
                                  r"|this __alignof__ of an (?:expression that may|indirection through)"
                                  r"|this statement expression, whose last block item[ ,])")


def join_refusals(lines, src=None):
    """LINES with each driver rejection that a newline in a `#line` name
    (C17 6.10.4: an escaped `\\n` in the string literal) split over lines
    put back together. Other lines are kept as they are. A record starts
    at a `lean-cc: ` line and runs to the last line of it that completes
    a rejection (the longest wins: a `#line` name may itself hold
    `: rejected by lean-c-frontend` before one of its newlines):
      - after an OPEN_REFUSAL opening, to the last line with its ending,
        whatever the lines between hold;
      - after any other `lean-cc: ` line, to the last line with REJECTED's
        ending before the next `lean-cc: ` line or failure;
      - but after a line that is incomplete (no rejection, no diagnostic,
        no failure; a line with only a located refusal's ending,
        LOCATED_ONLY_END, and no located start counts as none: it may be
        the start of a name, such as `lean-cc:
        chapter` of `chapter\\nlean-cc: part.c`), across `lean-cc: `
        lines to a located refusal (LOCATED_REFUSAL_TAIL, whose name is
        the presumed one), if it ends the record so read: to the last line
        with REJECTED's ending before the first failure or `lean-cc: `
        diagnostic, or before the first `lean-cc: ` line after a line with
        that ending; when that last line does not begin `lean-cc: ` (it
        can only continue a name), past `lean-cc: ` diagnostics too, and
        past failure-shaped lines after the record's last `lean-cc: `
        line (`chapter\nPANIC: filename\nexample.c`), but not past a
        failure before it (a real panic). A separate message (`lean-cc: DEPENDENCIES_OUTPUT is
        set`) before a summary or a file-only refusal (which names the
        unit as given, not a presumed name) stays separate.
    Given SRC, the unit as lean-cc was given it, a rejection with no
    located start ends a record only if it names SRC (`lean-cc: SRC: `):
    the driver's summaries and file-only refusals do, on one line, so
    `lean-cc: chapter: rejected by lean-c-frontend` before a located
    refusal is the start of its name, not a summary.
    (From a `lean-cc: ` line to a line with that ending is a REJECTED
    match, so no join need be tested.) Linear: each record's end is read
    from tables of the next and last such lines."""
    n = len(lines)
    lcc = [x.startswith("lean-cc: ") for x in lines]
    # A rendered diagnostic, an error or a warning or a note (DIAG,
    # DIAGLINE), ends a record too: a `#line` name may begin `lean-cc: `.
    rendered = [bool(DIAG.match(x)) or bool(DIAGLINE.search(x)) for x in lines]
    loc = [bool(LOCATED_REFUSAL_TAIL.search(x)) for x in lines]
    # A line with REJECTED's ending; but one with only a located refusal's
    # ending and no located start is a fragment of a name, not an end
    # (`first\npart (as of sizeof), which is discarded [driver.folded-rem]\nlean-cc:
    # other.c`).
    # And given the unit SRC as lean-cc was given it, a line with that
    # ending and no located start must name SRC: every such refusal of the
    # driver (its summaries, the file-only folded constant) is
    # `lean-cc: SRC: ...` on one line, so any other is a name's fragment
    # (`chapter: rejected by lean-c-frontend\nlean-cc: part.c`).
    named = (lambda x: True) if src is None or "\n" in src else (lambda x: x.startswith(f"lean-cc: {src}: "))
    rend = [bool(REJECTED_END.search(x)) and not (bool(LOCATED_ONLY_END.search(x)) and not loc[j])
            and (loc[j] or named(x))
            for j, x in enumerate(lines)]
    # A located refusal's last line (its known start and ending) is the end
    # of a refusal, not a failure, whatever its first part (a fragment of
    # the name, `PANIC: example.c` of `chapter\nPANIC: example.c`) looks like.
    fail = [failure_line(x) and not (loc[j] and rend[j]) for j, x in enumerate(lines)]
    # A coded failure (a frontend or intake error) cannot come before one of
    # the driver's located refusals, which it makes only once the frontend
    # has accepted the unit and returns at once: before a record's located
    # end, such a line is a name's fragment (`a: error: b [cpp.failed]\n
    # lean-cc: part.c`). Any other failure (a panic, a driver bug message)
    # is a hard one, a barrier everywhere.
    cfail = [fail[j] and not PANIC.match(x) and BUG.coded(x) for j, x in enumerate(lines)]
    hfail = [fail[j] and not cfail[j] for j in range(n)]
    # A rendered `lean-cc: ` diagnostic stops a record, but not a located
    # refusal's last line, whatever its first part looks like (the note of
    # `chapter\nlean-cc: example.c:2:3: note: tail.c`).
    ldiag = [lcc[j] and rendered[j] and not (loc[j] and rend[j]) for j in range(n)]
    # next_*[j]: the first index >= j with the property (n if none);
    # last_rend[j]: the last index <= j with REJECTED's ending (-1 if none).
    next_lcc, next_fail, next_rend, next_ldiag, next_hfail = ([n] * (n + 1) for _ in range(5))
    for j in range(n - 1, -1, -1):
        next_lcc[j] = j if lcc[j] else next_lcc[j + 1]
        next_ldiag[j] = j if ldiag[j] else next_ldiag[j + 1]
        next_fail[j] = j if fail[j] else next_fail[j + 1]
        next_hfail[j] = j if hfail[j] else next_hfail[j + 1]
        next_rend[j] = j if rend[j] else next_rend[j + 1]
    last_rend, last_lcc, k, k2 = [-1] * n, [-1] * n, -1, -1
    for j in range(n):
        k = j if rend[j] else k
        k2 = j if lcc[j] else k2
        last_rend[j], last_lcc[j] = k, k2
    last_open_end = max((j for j in range(n) if OPEN_REFUSAL_END.search(lines[j])), default=-1)
    out, i = [], 0
    while i < n:
        x, end = lines[i], None
        if lcc[i]:
            # A rejection or a failure; a rendered diagnostic is complete
            # too, but may also begin a name (below).
            strict = ((bool(REJECTED.search(x)) and not (LOCATED_ONLY_END.search(x) and not loc[i])
                       and (loc[i] or named(x)))
                      or hfail[i])
            complete = strict or rendered[i] or cfail[i]
            if OPEN_REFUSAL.match(x) and not REJECTED.search(x):
                end = last_open_end if last_open_end > i else None
            else:
                stop = min(next_lcc[i + 1], next_fail[i + 1])
                e = last_rend[stop - 1] if stop - 1 > i else -1
                if not strict and not rendered[i]:
                    # Across `lean-cc: ` lines, to a located refusal only
                    # (and across coded failures, which cannot precede it).
                    stop2 = min(next_hfail[i + 1], next_ldiag[i + 1])
                    first = next_rend[i + 1]
                    if first < stop2:
                        stop2 = min(stop2, next_lcc[first + 1])
                    e2 = last_rend[stop2 - 1] if stop2 - 1 > i else -1
                    if e2 > e and loc[e2]:
                        e = e2
                if not strict:
                    # Past rendered `lean-cc: ` diagnostics too, when the
                    # located refusal's last line does not begin
                    # `lean-cc: `: the driver begins every line it writes
                    # so, so that line can only end a name split over
                    # lines, which the apparent diagnostics are part of
                    # (`chapter\nlean-cc: example.c:17:2: note: x\nfile.c`).
                    # Past failure-shaped lines too, when they all come
                    # after the record's last `lean-cc: ` line: between it
                    # and that last line, which continues the name it
                    # began, every line is the name's
                    # (`chapter\nPANIC: filename\nexample.c`), while a
                    # failure before it (a real panic) is not. So also
                    # after a rendered diagnostic, which may itself be the
                    # name's first part
                    # (`report.c:2:3: note: section\nPANIC: label\nfile.c`).
                    stop3 = next_hfail[i + 1]
                    first = next_rend[i + 1]
                    stop4 = next_lcc[first + 1] if first < n else n
                    stop3 = min(stop3, stop4)
                    for stop in (stop3, stop4):
                        e3 = last_rend[stop - 1] if stop - 1 > i else -1
                        if (e3 > e and loc[e3] and not lcc[e3]
                                and (stop == stop3 or next_hfail[i + 1] > last_lcc[e3])):
                            e = e3
                end = e if e > i else None
        if end is None:
            out.append(x)
            i += 1
        else:
            out.append("\n".join(lines[i:end + 1]))
            i = end + 1
    return out


# driver_refusal's code for a rejection line without a driver code (a
# fallback: every rejection REJECTED takes that is not a summary has one).
DRIVER_CODE = "driver.refusal"
# The driver's or backend's refusal of a requested option or setting
# (`lean-cc: '-fcommon' is not supported: WHY`), as the unit's last line:
# the program's build needs it, so the unit is refused, with this code.
# The driver quotes the whole argument, which may hold spaces or quotes
# (`-fprofile-generate=/a b`), so the line is matched against the
# arguments the unit was compiled with, not a pattern for one.
# (scripts/codegen-baseline.sh, which passes no such option, has no such
# case.)
OPTION_CODE = "driver.option"


# The verified backend's refusal (Driver/Build.lean, verifiedRefusal)
# names the code-generation setting in its canonical spelling, not the
# argument that chose it: `-g` for -g2, -ggdb or -gdwarf-4, `-gN` for
# another level, `-fvisibility=X`. Such a refusal counts when the unit was
# given an option of that setting's family.
# The source's path is the unit's own (an argument), newlines and all.
BACKEND_REFUSAL = re.compile(
    r"lean-cc: '(-g[0-9]?|-fvisibility=[a-z]+|-ffunction-sections|-fdata-sections|-fno-omit-frame-pointer"
    r"|-funwind-tables|-fasynchronous-unwind-tables|-fexceptions|-fno-plt)' is not supported: "
    r"the verified backend that compiles '(?P<path>.+)' does not implement it "
    r"\(docs/DRIVER\.md, Code-generation settings\)", re.S)


# The spellings the driver rewrites before it quotes them in a refusal
# (Driver/Args.lean, Driver/Frontend.lean): an alias (`--pedantic-errors`
# is `-pedantic-errors`) and an option whose operand is the next argument
# (`-D N` is quoted as '-D N', `--sysroot V` as '--sysroot=V'). A row of
# programs.toml gives an option in the spelling the driver quotes, joined
# (`-DN`, `--sysroot=V`, `-Wp,X` for `-Xpreprocessor X`), so that a
# refusal names one of the row's arguments as written; the collector
# refuses the others rather than modelling the driver's rewriting.
# The aliases, with the spelling the driver quotes them in.
OPTION_ALIASES = {"--pedantic-errors": "-pedantic-errors", "--pedantic": "-pedantic"}
REWRITTEN_OPTIONS = frozenset([
    *OPTION_ALIASES, "-D", "-U", "-I", "-include", "-imacros", "-isystem", "-iquote",
    "-idirafter", "-iprefix", "-iwithprefix", "-iwithprefixbefore", "-isysroot", "-imultilib",
    "-Xpreprocessor", "-Xassembler", "-Xlinker", "--sysroot", "-B", "-MF", "-MT", "-MQ", "-T", "-u",
    "-z", "-o", "-x", "--param"])


def terminal_option_refusal(lines, argv):
    """The driver's refusal of one of ARGV's options as the last of LINES
    (trailing blank lines aside), over as many lines as that option has:
    (the refusal's text, its lines), or None."""
    while lines and not lines[-1].strip():
        lines = lines[:-1]
    for n in sorted({a.count("\n") + 1 for a in argv}):
        if n <= len(lines) and option_refusal("\n".join(lines[-n:]), argv):
            return "\n".join(lines[-n:]), lines[-n:]
    return None


def option_refusal(line, argv):
    """Whether LINE is the driver's refusal of one of ARGV's options: by
    its own spelling, or (the verified backend's) by its setting's."""
    for a in argv:
        head = f"lean-cc: '{a}' is not supported"
        # LINE spans lines only as far as the argument does (a path with a
        # newline); the reason after it is one line. The reason follows
        # `: `, or, for C input (Driver/Frontend.lean), ` with C input: `,
        # ` with C input yet (` or ` with C input by `.
        rest = line[len(head):] if line.startswith(head) else None
        if a.startswith("-") and rest is not None and "\n" not in rest \
                and re.match(r"(: | with C input(: | yet \(| by ))\S", rest):
            return True
        # The other form (Driver/Flags.lean, Driver/Args.lean), for an
        # option the driver does not know to be harmless.
        if a.startswith("-") and line == f"lean-cc: unsupported option '{a}' (rejected because it may change semantics)":
            return True
    m = BACKEND_REFUSAL.fullmatch(line)
    if m and m.group("path") in argv:
        flag = m.group(1)
        family = "-g" if flag.startswith("-g") else "-fvisibility=" if flag.startswith("-fvisibility=") else None
        return any(a.startswith(family) for a in argv) if family else flag in argv
    return False


def load_bench_run():
    """bench/run.py as a module, for its workload table."""
    spec = importlib.util.spec_from_file_location("bench_run", os.path.join(REPO, "bench", "run.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def parse_manifest(path):
    """{record: {key: value}} of tests/MANIFEST (single-valued keys only)."""
    recs, cur = {}, None
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            m = re.match(r"^\[([a-z0-9-]+)\]$", line)
            if m:
                cur = recs.setdefault(m.group(1), {})
                continue
            m = re.match(r"^([a-z-]+):\s*(.*)$", line)
            if m and cur is not None and m.group(1) in ("kind", "upstream", "revision", "licence"):
                cur.setdefault(m.group(1), m.group(2))
    return recs


# A located line first: the file is the shortest prefix followed by
# `:LINE:COL: `, so a file name may contain colons and spaces (`#line 7
# "part: example.c"`); else the file is the prefix before the first `: `.
DRIVER_LINE = re.compile(r"^lean-cc: (?P<file>.*?):(?P<line>\d+):(?P<col>\d+): (?P<msg>.*)$", re.S)
# The driver's located refusals (Driver/Frontend.lean, `{pos}`), matched
# against the known start of their message, so that the file (a `#line`
# name may hold `:12:3: ` itself) is everything before the last location.
DRIVER_LOCATED = re.compile(r"^lean-cc: (?P<file>.*):(?P<line>\d+):(?P<col>\d+): "
                            r"(?P<msg>(?:a '%' \(or '%='\) that the program|this token of the initialiser "
                            r"|this __alignof__ of an (?:expression that may|indirection through)"
                            r"|this statement expression, whose last block item[ ,]).*)$", re.S)
DRIVER_FILE_LINE = re.compile(r"^lean-cc: (?P<file>.+?): (?P<msg>.*)$", re.S)


def driver_refusal(line, src=None):
    """A diagnostic for one of the driver's rejection lines (REJECTED),
    "lean-cc: FILE[:LINE:COL]: MESSAGE [driver.CODE]", with that code (the
    message without it), or DRIVER_CODE for a rejection without one. A line
    naming the unit SRC as given, then `: `, is file-only whatever its
    message holds (the driver's overflow-check refusal embeds another
    diagnostic, coordinates and all: Driver/Frontend.lean), unless it is
    one of the driver's located refusals (DRIVER_LOCATED), whose `#line`
    name may itself begin with SRC and `: `."""
    c = re.search(DRIVER_CODED + "$", line)
    code = c.group("dcode") if c else DRIVER_CODE
    if c:
        line = line[:c.start()]
    m = DRIVER_LOCATED.match(line)
    if m is None and src is not None and line.startswith(f"lean-cc: {src}: "):
        return dict(code=code, message=line[len(f"lean-cc: {src}: "):], file=src)
    m = m or DRIVER_LINE.match(line)
    if m:
        return dict(code=code, message=m.group("msg"), file=m.group("file"),
                    line=int(m.group("line")), col=int(m.group("col")))
    m = DRIVER_FILE_LINE.match(line)
    if not m:
        return dict(code=code, message=line)
    return dict(code=code, message=m.group("msg"), file=m.group("file"))


def lines_of(text):
    """TEXT's lines, split on newlines only, as scripts/codegen-baseline.sh
    reads them: a #line name may hold a vertical tab or form feed (`\\v`),
    which str.splitlines would also split on."""
    return text.split("\n")


def parse_diagnostics(text, lean=False, lines=None):
    """The diagnostics in lean-cc's stderr TEXT, and the other lines: for
    LEAN, with each refusal split over lines put back together first
    (join_refusals, on the lines as written, blank ones too), unless the
    caller gives the LINES to read."""
    diags, other = [], []
    if lines is None:
        lines = join_refusals(lines_of(text)) if lean else lines_of(text)
    for line in lines:
        # A driver refusal ends in its own code, and one may quote a
        # located diagnostic (the overflow check's `rejected (x.h:3:4:
        # error: ...)`): it is the driver's refusal (driver_refusal), not
        # that diagnostic under the driver's code.
        m = None if lean and DRIVER_CODED_LINE.match(line) else DIAG.match(line)
        if m:
            d = dict(code=m.group("code"), message=m.group("msg"))
            if m.group("file") is not None:
                d.update(file=m.group("file"), line=int(m.group("line")), col=int(m.group("col")))
            diags.append(d)
        elif line.strip() and not SUMMARY.match(line):
            other.append(line)
    return diags, other


def file_sha256(path):
    """The SHA-256 of the file at `path`, or None if it is no file."""
    if not os.path.isfile(path):
        return None
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def display_path(path, roots):
    """PATH as shown on the page: relative to the first of ROOTS
    ([(prefix, label)]) that contains it; system headers as they are;
    anything else by its base name, so no host path is published."""
    if path == "":
        return ""  # an empty presumed name (`#line 20 ""`), not the current directory
    p = os.path.normpath(path)
    for prefix, label in roots:
        prefix = os.path.normpath(prefix)
        if p == prefix or p.startswith(prefix + os.sep):
            rel = os.path.relpath(p, prefix)
            return f"{label}/{rel}" if label else rel
    if p.startswith("/usr/include/") or p.startswith("/usr/lib/gcc/"):
        return p
    return os.path.basename(p)


LOCATED = re.compile(r"^(?P<file>[^:\s][^:]*):(?P<rest>\d+:\d+: .*)$")


def sanitise(line, roots):
    """LINE (a message that is not a coded diagnostic) with its leading
    location shown as display_path shows it, and every other occurrence of
    a root, or of any absolute path, reduced as display_path reduces it."""
    m = LOCATED.match(line)
    if m:
        line = display_path(m.group("file"), roots) + ":" + m.group("rest")
    return strip_paths(line, roots)


# A message that is an absolute path and why it could not be opened (the
# host preprocessor's missing include, `PATH: No such file or directory`):
# the path is everything before that reason, colons and all.
OPEN_ERROR = re.compile(r"^(/[^\n]*): (?:" + "|".join(
    re.escape(os.strerror(e)) for e in (errno.ENOENT, errno.ENOTDIR, errno.EACCES, errno.EISDIR,
                                        errno.ELOOP, errno.ENAMETOOLONG)) + r")$")


# The options a path operand may be joined to (`-I/x`, `-isystem/x`,
# `-MF/x`): any one-letter option, and the longer ones GCC's driver and
# preprocessor take a joined path after.
JOINED_PATH_OPTION = (r"-(?:isystem|iquote|idirafter|imacros|include|iprefix|iwithprefixbefore|iwithprefix"
                      r"|isysroot|imultilib|MF|MT|MQ|[A-Za-z])")


def redact_arg(a, roots):
    """Argument A as published: an absolute path operand in it (the `/`
    that begins the argument or its operand: after `=`, a space or a
    comma, or an option it is joined to, JOINED_PATH_OPTION,
    `-fprofile-generate=/a b/c`, `-I/x`, `-isystem/x`, `-D N=/x`) shown as
    display_path shows it, whole, spaces and all, which strip_paths, not
    knowing where the operand ends, could not do. A relative operand
    (`-fprofile-generate=logs/current`, `-Ilogs/x`) is no host path and
    stays as it is."""
    j = re.match(JOINED_PATH_OPTION + "(?=/)", a)
    m = re.search(r"(?:^|(?<=[= ,]))/", a)
    i = j.end() if j else m.start() if m else None
    return a if i is None else a[:i] + display_path(a[i:], roots)


def redact_args(text, argv, roots):
    """TEXT with each of ARGV's arguments quoted in it ('A') redacted."""
    for a in sorted(set(argv), key=len, reverse=True):
        if a.startswith("-") and "/" in a:
            text = text.replace(f"'{a}'", f"'{redact_arg(a, roots)}'")
    return text


def publish_option_refusal(text, argv, roots):
    """The driver's refusal TEXT of one of ARGV's options as published,
    without `lean-cc: `: the verified backend's quoted source path
    (BACKEND_REFUSAL's, the unit's own, quotes, newlines and all) shown
    whole as display_path shows it, the options' path operands redacted
    (redact_args), then any other path (strip_paths)."""
    m = BACKEND_REFUSAL.fullmatch(text)
    if m:
        text = text[:m.start("path")] + display_path(m.group("path"), roots) + text[m.end("path"):]
    return strip_paths(redact_args(text[len("lean-cc: "):], argv, roots), roots)


def strip_paths(text, roots):
    """TEXT with every absolute path in it shown as display_path shows it:
    first a path that begins the message: up to the reason it could not
    be opened (OPEN_ERROR: the frontend's `PATH: No such file or directory
    [cpp.include-not-found]` gives it unquoted, spaces and colons and all),
    else up to its first `: `; then quoted ones, which may contain spaces,
    then the rest."""
    m = OPEN_ERROR.match(text)
    if m:
        text = display_path(m.group(1), roots) + text[m.end(1):]
    else:
        text = re.sub(r"^(/[^:\n]+)(?=: )", lambda t: display_path(t.group(1), roots), text)
    text = re.sub(r"(['\"])(/(?:(?!\1)[^\n])+)\1",
                  lambda t: t.group(1) + display_path(t.group(2), roots) + t.group(1), text)
    # A path joined to an option (`-isystem/x`), which the next pattern,
    # not taking a path inside a word, leaves.
    text = re.sub(r"(?<![\w.-])(" + JOINED_PATH_OPTION + r")(/[^\s:'\"]+)",
                  lambda t: t.group(1) + display_path(t.group(2), roots), text)
    return re.sub(r"(?<![\w.])/[^\s:'\"]+", lambda t: display_path(t.group(0), roots), text)


def program_path(p):
    """P as the builds (which run in their own directories) must name it:
    absolute if given as a path, else as found on PATH (P itself if not
    found, so that its version probe fails)."""
    if "/" in p:
        return os.path.abspath(p)
    return shutil.which(p) or p


# The Clang driver names of its GCC-compatible mode (generate.py's
# CLANG_GCC_MODE_NAME, which labels bench results the same way).
CLANG_GCC_MODE_NAME = re.compile(r"(?:[A-Za-z0-9_.+]+-)*clang(?:-[0-9]+(?:\.[0-9]+)*)?")


def clang_config_flags(path, version):
    """(the flags that keep Clang at PATH from loading a configuration file
    its command does not name, which could set another -O level or
    dialect, or None; why it cannot be used, or None). Clang 16 and later
    load one under any driver name unless given --no-default-config;
    Clang 15 and earlier (which reject that option) only for a
    target-prefixed driver name, so there the plain name `clang` or
    `clang-N` is required (generate.py's clang_config_ruled_out)."""
    m = re.search(r"\bclang version (\d+)\.", version or "")
    if not m:
        return None, "clang's version could not be read, so an implicit configuration file cannot be ruled out"
    if not CLANG_GCC_MODE_NAME.fullmatch(os.path.basename(path)):
        return None, (f"{os.path.basename(path)}: a driver name that selects another of Clang's modes "
                      "(clang-cl's CL mode ignores -std= and -O3 and reads -O1 as optimise-for-size), not its GCC-compatible one")
    if int(m.group(1)) >= 16:
        return ["--no-default-config"], None
    if re.fullmatch(r"clang(-[0-9]+)?", os.path.basename(path)):
        return [], None
    return None, (f"{os.path.basename(path)}: a target-prefixed Clang 15 or earlier may load an implicit "
                  "configuration file, which cannot be turned off")


VERSION_TIMEOUT = 60


def compiler_version(cc, flags=()):
    """CC's first --version line, or None if the probe fails, exits
    non-zero, times out or prints a first line that is not text. Its
    output is read as bytes, and only a successful probe's first line is
    decoded, so that undecodable output (on stderr, or from a failed
    probe) is a failed probe, not an exception."""
    try:
        out = subprocess.run([cc, *flags, "--version"], capture_output=True, timeout=VERSION_TIMEOUT)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if out.returncode != 0:
        return None
    first = out.stdout.splitlines()[:1]
    try:
        return first[0].decode().strip() if first else None
    except UnicodeDecodeError:
        return None


def clang_version(path):
    """Clang at PATH's version banner. Probed with
    --no-default-config first, as every build of a Clang 16 or later runs:
    those load their default configuration file for --version too, and one
    that adds an option such as -dumpmachine replaces the banner. Clang 15
    and earlier reject that option; for them the plain probe is the one
    clang_config_flags judges (under a plain driver name they load no
    configuration file). A plain banner of a Clang 16 or later whose
    config-free probe failed is refused. (the banner or None, why it is
    unusable or None)"""
    v = compiler_version(path, ["--no-default-config"])
    m = re.search(r"\bclang version (\d+)\.", v or "")
    if m and int(m.group(1)) >= 16:
        return v, None
    v = compiler_version(path)
    if v is None and os.path.isfile(path) and os.access(path, os.X_OK):
        # Found, but neither probe answered: not a missing Clang.
        return None, (f"{os.path.basename(path)}: found, but its version could not be read "
                      "(--version failed or timed out, with and without --no-default-config)")
    m = re.search(r"\bclang version (\d+)\.", v or "")
    if m and int(m.group(1)) >= 16:
        # A Clang 16 or later whose config-free probe failed: it cannot be
        # run with --no-default-config, which every build of it needs.
        return None, f"{v}: it does not run with --no-default-config, so an implicit configuration file cannot be ruled out"
    return v, None


def run_timed(cmd, cwd, stdin=subprocess.DEVNULL, env=None):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(cmd, cwd=cwd, stdin=stdin, env=env, capture_output=True, timeout=TIMEOUT)
        rc, out, err = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        rc, out, err = "timeout", e.stdout or b"", e.stderr or b""
    return rc, time.perf_counter() - t0, out, err.decode("utf-8", "replace")


class Program:
    def __init__(self, spec, br, cache):
        self.name = spec["name"]
        self.spec = spec
        self.cache = cache
        self.gendir = None
        if "bench" in spec:
            ws = {w["name"]: w for w in br.WORKLOADS}
            builds = {br.build_id(ws[b]) for b in spec["bench"]}
            if len(builds) != 1:
                raise SystemExit(f"collect: {self.name}: its workloads have different builds")
            w = ws[spec["bench"][0]]
            self.record = w["record"]
            self.srcs = [br.resolve(s) for s in w["srcs"]]
            self.incs = [br.resolve(i) for i in w.get("incs", [])]
            self.defs = list(w.get("defs", []))
            self.flags_str = bool(w.get("flags_str"))
            self.libs = list(w.get("libs", []))
            # A classic that is also a workload (fib, hanoi) is still run
            # and checked as a classic; its build is the workload's.
            self.link, self.run = True, bool(spec.get("run", False))
            self.args = list(spec.get("args", []))
            self.stdin = os.path.join(REPO, spec["stdin"]) if spec.get("stdin") else None
            self.unset_env = list(spec.get("unset_env", []))
            self.gen, self.gen_srcs, self.gen_inputs = [], [], []
            self.roots = ([(REPO, "")] if self.record == "repo" else
                          [(os.path.join(cache, self.record), self.record), (REPO, "")])
        else:
            self.record = spec["record"]
            base = REPO if self.record == "repo" else cache
            root = os.path.join(base, spec["root"])
            self.root = root
            # The record's sources, then this repository's (a driver, glue).
            self.srcs = ([os.path.join(root, s) for s in spec.get("srcs", [])] +
                         [os.path.join(REPO, s) for s in spec.get("repo_srcs", [])])
            self.incs = ([os.path.join(REPO, i) for i in spec.get("repo_incs", [])] +
                         [os.path.join(root, i) for i in spec.get("incs", [])])
            self.gen = list(spec.get("gen", []))
            self.gen_srcs = list(spec.get("gen_srcs", []))
            # A row with no unit (a missing or misspelt `srcs`) would
            # compile nothing and still count as compiling.
            if not self.srcs and not (self.gen and self.gen_srcs):
                raise SystemExit(f"collect: {self.name}: no translation unit (srcs, repo_srcs or gen_srcs)")
            # Generated units with no step to write them (a missing or
            # misspelt `gen`) would be silently left out.
            if self.gen_srcs and not self.gen:
                raise SystemExit(f"collect: {self.name}: gen_srcs without a generation step (gen)")
            self.defs = list(spec.get("defs", []))
            bad = [d for d in self.defs if d in REWRITTEN_OPTIONS]
            if bad and bad[0] in OPTION_ALIASES:
                raise SystemExit(f"collect: {self.name}: give '{OPTION_ALIASES[bad[0]]}', the spelling lean-cc "
                                 f"quotes, not its alias '{bad[0]}' (REWRITTEN_OPTIONS)")
            if bad:
                raise SystemExit(f"collect: {self.name}: give '{bad[0]}' joined to its operand, in the spelling "
                                 "lean-cc quotes (-DN, --sysroot=V, -Wp,X; REWRITTEN_OPTIONS)")
            # A level in defs comes after the column's and overrides it: the
            # results would be shown under a level they were not built at.
            lv = [d for d in self.defs if re.fullmatch(r"-O.*", d)]
            if lv:
                raise SystemExit(f"collect: {self.name}: defs give the optimisation level '{lv[0]}', which would"
                                 " override the level each result is shown under")
            self.flags_str = False
            self.libs = list(spec.get("libs", []))
            self.link = bool(spec.get("link", False))
            self.run = bool(spec.get("run", False))
            self.args = list(spec.get("args", []))
            self.unset_env = list(spec.get("unset_env", []))
            self.stdin = os.path.join(REPO, spec["stdin"]) if spec.get("stdin") else None
            self.roots = ([(REPO, "")] if self.record == "repo" else
                          [(root, self.record), (REPO, "")])
            # The files the generation step reads (relative to root),
            # linked on the program page.
            self.gen_inputs = [os.path.join(root, s) for s in spec.get("gen_inputs", [])]
        # What is measured (docs/TRACKER.md, What the runtimes measure): the
        # repository's files a run reads or a driver embeds as data
        # (`inputs`), and, for a row run through a driver of ours
        # (repo_srcs), what that driver calls and how many times.
        self.inputs = list(spec.get("inputs", []))
        self.driver_calls = spec.get("driver_calls")
        # The generation step's inputs in this repository (lean-toolchain,
        # tests/MANIFEST), linked beside its record inputs.
        self.gen_repo_inputs = list(spec.get("gen_repo_inputs", []))
        if self.run and spec.get("repo_srcs") and not (isinstance(self.driver_calls, str)
                                                         and self.driver_calls.strip()):
            raise SystemExit(f"collect: {self.name}: a row run through a driver (repo_srcs) needs driver_calls, "
                             "a nonblank string")

    def generate(self, tmp, gcc):
        """Run the program's generation step, if it has one (`gen`: a
        script of this repository and its arguments), as
        `bash SCRIPT ROOT GENDIR ARGS...` from the repository, with CC set
        to the host gcc: it writes into GENDIR, a fresh directory, the
        sources `gen_srcs` names, any headers the units include (GENDIR is
        searched after repo_incs) and, optionally, `link-args`, link
        arguments one per line. The same generated files serve every
        compiler. None, or why it failed."""
        if not self.gen:
            return None
        gendir = os.path.join(tmp, self.name + "-generated")
        os.makedirs(gendir)
        self.gendir = gendir
        env = dict(os.environ, CC=gcc)
        # Without job control (an inherited SHELLOPTS of `monitor`): Bash
        # would put each job in a process group of its own, out of the
        # reach of the step's group kill.
        if "SHELLOPTS" in env:
            env["SHELLOPTS"] = ":".join(o for o in env["SHELLOPTS"].split(":") if o != "monitor")
        g = os.path.join(REPO, self.gen[0])
        # Published (results.json, the program page): the step's path in
        # this repository, or its basename, never a host path.
        shown = os.path.relpath(g, REPO) if os.path.realpath(g).startswith(os.path.realpath(REPO) + os.sep) \
            else os.path.basename(g)
        cmd = ["bash", g, self.root, gendir] + self.gen[1:]
        # procgroup.run_group: in a process group (session) of its own,
        # which is killed and reaped, every member (the leader, then an
        # attempt at the rest, for up to procgroup.REAP_BOUND), when the
        # step exits, times out or
        # is cancelled, so that no compiler or generator it started keeps
        # running (or writing into GENDIR) after it. Its
        # output goes to files, not pipes, so the wait is for the step
        # itself: a child left holding the output open cannot hold it up.
        # A SIGTERM, SIGHUP or SIGINT (_terminate) not blocked by the
        # caller is blocked from the launch on and taken in its wait, so
        # the step's group is killed before the collection exits; one that
        # arrives while the group is killed and reaped goes to _terminate
        # when the mask is restored, after.
        try:
            r = procgroup.run_group(cmd, TIMEOUT, cwd=REPO, env=env, input=subprocess.DEVNULL, keep=4000,
                                    taken={signal.SIGTERM, signal.SIGHUP, signal.SIGINT}, tmpdir=tmp)
        except subprocess.TimeoutExpired:
            return f"{shown}: TimeoutExpired"
        except OSError as e:
            return f"{shown}: {type(e).__name__}"
        if r.returncode != 0:
            # Only the tails are read: a verbose log is not loaded whole.
            for b in (r.stdout, r.stderr):
                sys.stderr.write(b.decode("utf-8", "replace"))
            return f"{shown} exited with status {r.returncode}"
        absent = [s for s in self.gen_srcs if not os.path.isfile(os.path.join(gendir, s))]
        if absent:
            return f"{shown} did not write {', '.join(absent)}"
        self.incs.insert(len(self.spec.get("repo_incs", [])), gendir)
        self.srcs += [os.path.join(gendir, s) for s in self.gen_srcs]
        la = os.path.join(gendir, "link-args")
        if os.path.lexists(la):
            # A link-args file that cannot be read or decoded fails this
            # row, not the collection; so does one that is not a regular
            # file (a FIFO would block the read, past the step's timeout).
            if not stat.S_ISREG(os.lstat(la).st_mode):
                return f"{shown} wrote a link-args that is not a regular file"
            try:
                with open(la, encoding="utf-8") as f:
                    largs = [x for x in f.read().split("\n") if x]
            except (OSError, UnicodeDecodeError) as e:
                return f"{shown} wrote a link-args that cannot be read ({type(e).__name__})"
            # A NUL cannot be in an argument (it would end the linker's
            # launch with a ValueError): this row fails, not the collection.
            if any("\0" in x for x in largs):
                return f"{shown} wrote a link-args with a NUL byte"
            self.libs += largs
        self.roots.insert(0, (gendir, "generated"))
        return None

    def source(self, path):
        """PATH as the program page links it: {"repo": P} for this
        repository's file P, {"record": R, "path": P} for P under the
        cache directory of the tests/MANIFEST record R, {"generated": P}
        for what the generation step wrote, else {"other": basename}."""
        p = os.path.normpath(path)
        # The innermost of the cache and the repository first (the
        # default cache is inside the repository; another may contain it).
        outer = sorted(((self.cache, "record"), (REPO, "repo")), key=lambda x: -len(os.path.normpath(x[0] or "")))
        for base, kind in [(self.gendir, "generated")] + outer:
            base = base and os.path.normpath(base)
            if base and (p == base or p.startswith(base + os.sep)):
                rel = os.path.relpath(p, base)
                rel = "" if rel == "." else rel
                if kind != "record":
                    return {kind: rel}
                rec, _, sub = rel.partition(os.sep)
                return dict(record=rec, path=sub)
        return dict(other=os.path.basename(p))

    def describe(self):
        """The build and run as published (results.json `build`), with no
        host path: files as source() gives them, every other argument
        as given but for an absolute path operand (redact_arg).
        libs are the link arguments as given, the generation step's
        link-args included (a toolchain path by its base name)."""
        changed = []

        def pub(a):
            p = pub1(a)
            if p != a:
                changed.append(p)
            return p

        def pub1(a):
            # An absolute path operand (the archive a generation step's
            # link-args names, or a host path given in the row) is shown as
            # display_path shows it, so no host path is published; every
            # other argument as given (redact_arg, not strip_paths, which
            # would take `https://h/a` for a path).
            # Only an operand that is a host path (its first component a
            # directory of this host, /home or /var) is redacted: a slash in
            # literal text (`-DN=(100 /20)`, `101 / 20`) is left as it is.
            j = re.match(JOINED_PATH_OPTION + "(?=/)", a)
            m = re.search(r"(?:^|(?<=[= ,]))/", a)
            i = j.end() if j else m.start() if m else None
            def hosted(p):
                # Its first nonempty component (`//var/x` is /var/x) a
                # directory of this host.
                top = next((c for c in p.split("/") if c), "")
                return top not in ("", ".", "..") and os.path.isdir("/" + top)

            def short(p):
                # display_path, with a system path it keeps whole (a
                # toolchain file, /usr/include/...) by its base name.
                d = display_path(p, self.roots)
                return os.path.basename(d) if d.startswith("/") else d
            if i is not None and hosted(a[i:]):
                a = a[:i] + short(a[i:])
            # A quoted one (-DDATA="/home/x/data") too, quotes kept, by the
            # same rule (`-DAPI="/v1/items"` is kept).
            return re.sub(r"(?<=[= ,])([\"'])(/[^\"']*)\1",
                          lambda t: t.group(1) + (short(t.group(2)) if hosted(t.group(2)) else t.group(2)) + t.group(1),
                          a)
        def repo(path):
            return self.source(os.path.join(REPO, path))
        return dict(sources=[dict(self.source(s), unit=display_path(s, self.roots)) for s in self.srcs],
                    incs=[self.source(i) for i in self.incs], defs=[pub(d) for d in self.defs],
                    flags_str=self.flags_str, libs=[pub(x) for x in self.libs],
                    gen=[repo(self.gen[0])] + [pub(x) for x in self.gen[1:]] if self.gen else [],
                    gen_root=self.source(self.root) if self.gen else None,
                    gen_inputs=[self.source(s) for s in self.gen_inputs]
                    + [repo(x) for x in self.gen_repo_inputs],
                    link=self.link, run=self.run, args=[pub(x) for x in self.args],
                    stdin=self.source(self.stdin) if self.stdin else None, unset_env=list(self.unset_env),
                    inputs=[repo(x) for x in self.inputs], driver_calls=self.driver_calls,
                    driver=[repo(x) for x in self.spec.get("repo_srcs", [])] if self.driver_calls else [],
                    # The published arguments a host path was shortened in
                    # (so not runnable as shown).
                    redacted=changed)

    def compile_cmd(self, cc, level, src, obj, cc_flags=(), incs=None):
        cmd = [cc, *cc_flags, level, STD] + ["-I" + i for i in (self.incs if incs is None else incs)] + self.defs
        if self.flags_str:
            cmd.append(f'-DFLAGS_STR="{level}"')
        return cmd + ["-c", "-x", "c", src, "-o", obj]

    def fixed_path(self, path):
        """PATH spelled relative to the repository's root, as the recording
        compile gives it (docs/design/TRACKER-THEOREMS.md section 3.6,
        requirement 1): this repository's file by its path in it, a fetched
        record's file as `.cache/bench/RECORD/...`, which only a cache that
        is (or is linked from) the repository's `.cache/bench` can spell;
        else None (a generated unit, a cache elsewhere)."""
        p = os.path.normpath(path)
        fixed_cache = os.path.join(REPO, ".cache", "bench")
        cache = os.path.normpath(self.cache) if self.cache else None
        if cache and (p == cache or p.startswith(cache + os.sep)):
            if os.path.realpath(cache) != os.path.realpath(fixed_cache):
                return None
            return os.path.join(".cache", "bench", os.path.relpath(p, cache))
        if self.gendir and p.startswith(os.path.normpath(self.gendir) + os.sep):
            return None
        if p == os.path.normpath(REPO):
            return "."
        if p.startswith(os.path.normpath(REPO) + os.sep):
            rel = os.path.relpath(p, REPO)
            # The cache's own spelling only (a record's file reached
            # through the repository is no fixed path of its own).
            return None if rel.split(os.sep)[0] == ".cache" else rel
        return None

    def unfixed(self, path):
        """The file a path relative to the repository's root names, as the
        build names it: under the cache for `.cache/bench/...` (fixed_path)."""
        if os.path.isabs(path):
            return path
        parts = os.path.normpath(path).split(os.sep)
        if parts[:2] == [".cache", "bench"] and self.cache:
            return os.path.join(self.cache, *parts[2:])
        return os.path.join(REPO, path)

    def fixed_compile_cmd(self, cc, level, src, obj):
        """compile_cmd for SRC with every path fixed (fixed_path), to be
        run from the repository's root; None if one has no fixed spelling."""
        s = self.fixed_path(src)
        incs = [self.fixed_path(i) for i in self.incs]
        if s is None or None in incs:
            return None
        return self.compile_cmd(cc, level, s, obj, incs=incs)


# The frontend's own header cache (lean-c-frontend's `include-VERSION-HASH`
# under `$XDG_CACHE_HOME/cfrontend` or `$HOME/.cache/cfrontend`), whose
# directory depends on the host: a file in it is named
# `<cfrontend-include>/NAME`, as the frontend's own records name it.
FRONTEND_INCLUDE = re.compile(r"^/.*/cfrontend/include-[^/]+/(.+)$")
FRONTEND_PREFIX = "<cfrontend-include>/"


def read_name(path):
    """A file a unit's preprocessing read, as the theorem evidence names
    it: as lean-cc's record names it (relative to the repository's root,
    or an absolute system path), but the frontend's own headers as
    `<cfrontend-include>/NAME`."""
    m = FRONTEND_INCLUDE.match(path)
    return FRONTEND_PREFIX + m.group(1) if m else path


# The absolute paths theorem evidence may name (published, and compared
# across hosts): the system's own directories. Any other absolute path (a
# home directory, the checkout reached by an absolute include path) is
# private or host-specific, and the record gives no evidence.
SYSTEM_PREFIXES = ("/usr/",)


def evidence_name(name):
    """Whether NAME (read_name's) is of a class theorem evidence may
    publish: a path relative to the repository's root inside it (a fetched
    record's under `.cache/bench/`), the frontend's own header, or a file
    under the system's directories (SYSTEM_PREFIXES)."""
    if name.startswith(FRONTEND_PREFIX):
        return True
    if os.path.isabs(name):
        return os.path.normpath(name) == name and name.startswith(SYSTEM_PREFIXES)
    parts = name.split("/")
    return (os.path.normpath(name) == name and ".." not in parts
            and (parts[0] != ".cache" or parts[:2] == [".cache", "bench"]))


class Sampler:
    """The digests of files a row's evidence depends on, sampled again at
    each check(): a file whose digest at a sample is not its first makes
    the evidence unstable (docs/design/TRACKER-THEOREMS.md section 3.6,
    requirement 4). A change made and undone wholly between two samples is
    not seen."""

    def __init__(self):
        self.first, self.stable = {}, True

    def add(self, paths):
        for q in paths:
            if q not in self.first:
                self.first[q] = file_sha256(q)
                if self.first[q] is None:
                    self.stable = False

    def add_known(self, digests):
        """Files whose digests were just sampled ({path: sha256}): the
        first sample of a new file, compared with an earlier one's; so the
        published digests are the sampler's own."""
        for q, h in digests.items():
            if q not in self.first:
                self.first[q] = h
            if h is None or self.first[q] != h:
                self.stable = False

    def check(self):
        for q, h in self.first.items():
            if h is None or file_sha256(q) != h:
                self.stable = False


# The effective settings a theorem's recording must have: the statements
# quantify over C17 (Common.UnitOpts) and are about the -O1 column.
RECORD_STD = "c17"
RECORD_OPT = "O1"


def unit_record(j, src):
    """From the AST record `j` of a recording compile of the fixed-path
    source `src` (relative to the repository's root), the unit's evidence:
    {"document_sha256", "reads", "headers"}, each read and system header
    as "SHA-256  NAME" (read_name), sorted by name, with the absolute paths
    read and the digests published (`digests`, {path: sha256}, not
    published; the sampler's first samples). ValueError, and why, if the
    record does not give them: its effective profile is not C17's
    (`config.profile.std`, RECORD_STD) or its level not -O1's
    (`config.codegen.optLevel`, RECORD_OPT), `CPATH` or `C_INCLUDE_PATH`
    reached its preprocessing (`source.cpath`, `source.cIncludePath`), or a
    file it names is not of a class the evidence may publish
    (evidence_name; the reason names no path, since it is published). A
    later read of the source itself (a source that includes itself, C17
    6.10.2) is the source's own evidence, not a read."""
    try:
        doc, dsha = j["unit"]["document"], j["unit"]["sha256"]
        reads, sysf = j["source"]["reads"], j["intakeInputs"]["systemFiles"]
        prof, cg = j["config"]["profile"], j["config"]["codegen"]
        cpath, cinc = j["source"]["cpath"], j["source"]["cIncludePath"]
    except (KeyError, TypeError) as e:
        raise ValueError(f"the record has no {e}") from e
    if not isinstance(doc, str) or hashlib.sha256(doc.encode("utf-8")).hexdigest() != dsha:
        raise ValueError("the record's unit document does not have the record's digest")
    if not isinstance(prof, dict) or prof.get("std") != RECORD_STD:
        raise ValueError(f"the record's effective profile is not {RECORD_STD}'s (config.profile.std)")
    if not isinstance(cg, dict) or cg.get("optLevel") != RECORD_OPT:
        raise ValueError(f"the record's effective level is not -{RECORD_OPT} (config.codegen.optLevel)")
    if cpath != "" or cinc != "":
        raise ValueError("CPATH or C_INCLUDE_PATH reached the preprocessing (source.cpath, source.cIncludePath)")
    if not isinstance(reads, list) or not all(isinstance(x, str) for x in reads):
        raise ValueError("the record does not name the files its preprocessing read")
    own = os.path.realpath(os.path.join(REPO, src))
    named, digests = {}, {}
    for x in reads:
        q = x if os.path.isabs(x) else os.path.join(REPO, x)
        if not evidence_name(read_name(x)):
            raise ValueError("the record names a read file outside the repository, the bench cache, the"
                             " frontend's headers and the system's directories (not published)")
        if not os.path.isfile(q):
            raise ValueError("the record names a read file that is no existing file")
        if os.path.realpath(q) == own:
            continue
        named[read_name(x)] = q
    hdrs = []
    for h in sysf if isinstance(sysf, list) else [None]:
        q = h if isinstance(h, str) and os.path.isabs(h) else named.get(h)
        if q is None or not os.path.isfile(q) or not evidence_name(read_name(h)):
            raise ValueError("the record names a system file that is neither an absolute system file nor read")
        hdrs.append((read_name(h), q))
    for q in list(named.values()) + [q for _, q in hdrs]:
        if q not in digests:
            digests[q] = file_sha256(q)
            if digests[q] is None:
                raise ValueError("a file the record names was removed before its digest was taken")
    return dict(document_sha256=dsha,
                reads=[f"{digests[named[n]]}  {n}" for n in sorted(named)],
                headers=[f"{digests[q]}  {n}" for n, q in sorted(set(hdrs))],
                digests=digests)


# The settled refusal of this revision (TRACKER-THEOREMS PR 2): a source
# of this repository that includes a fetched record's file is not
# replayed (its AST would reproduce third-party code under a committed
# path's evidence), so it has no theorem evidence.
FETCHED_HEADER = ("a source of this repository that includes a fetched record's file is not supported for a"
                  " theorem's program yet")
CACHE_PREFIX = ".cache/bench/"


def fetched_header(src, reads):
    """Whether the unit SRC (its fixed path) is a source of this repository
    and one of READS ("SHA-256  NAME" lines) is a fetched record's file."""
    return not src.startswith(CACHE_PREFIX) and any(x.split("  ", 1)[1].startswith(CACHE_PREFIX) for x in reads)


def recording_compile(lean_cc, argv, tmp):
    """lean-cc with the fixed-path arguments ARGV (Program.fixed_compile_cmd's,
    without the compiler) and an AST record, run from the repository's
    root, untimed: (exit status, output, record or None, object path). The
    object is written into TMP."""
    rec = os.path.join(tmp, "unit.rec.json")
    for q in (rec, argv[-1]):
        if os.path.lexists(q):
            os.unlink(q)
    try:
        r = subprocess.run([lean_cc, *argv, "-fvcc-ast-record=" + rec], cwd=REPO, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=TIMEOUT)
    except (OSError, subprocess.TimeoutExpired) as e:
        return None, type(e).__name__, None, argv[-1]
    out = r.stdout.decode("utf-8", "replace")
    try:
        with open(rec, encoding="utf-8") as f:
            j = json.load(f)
    except (OSError, ValueError):
        j = None
    return r.returncode, out, j, argv[-1]


def record_unit(prog, lean_cc, src, bdir, sampler):
    """The theorem evidence of the unit SRC of PROG (docs/design/TRACKER-
    THEOREMS.md section 3.6, requirements 1 and 4): the recording compile,
    with the timed compile's arguments at -O1 through fixed paths
    (Program.fixed_compile_cmd), gives the unit document's digest, the files
    its preprocessing read and its system headers, each with its digest
    (unit_record), the record's validated profile and level (`profile`,
    `opt_level`), the SHA-256 of the command as the manifest records it
    (`command_sha256`: the command holds the row's defines as given, which
    may name a private path, so only its digest is published), and the
    recording's object's digest (`object`, compared with the timed
    attempts' by build). The digests of its read files are SAMPLER's
    samples of them (Sampler.add_known). {"none": why} if there is no
    evidence."""
    rdir = os.path.join(bdir, "record")
    os.makedirs(rdir, exist_ok=True)
    cmd = prog.fixed_compile_cmd("lean-cc", DIAG_LEVEL, src, os.path.join(rdir, "unit.o"))
    if cmd is None:
        return {"none": "a path of the unit has no fixed spelling (a generated unit, or a cache that is not "
                        "the repository's .cache/bench)"}
    rc, out, j, obj = recording_compile(lean_cc, cmd[1:], rdir)
    if rc != 0 or j is None or failure_in(join_refusals(lines_of(out), cmd[-3])) or not os.path.isfile(obj):
        return {"none": "the recording compile did not compile the unit with a record (an object, no bug line or"
                        " panic)"}
    try:
        ev = unit_record(j, cmd[-3])
    except ValueError as e:
        return {"none": str(e)}
    if fetched_header(cmd[-3], ev["reads"]):
        return {"none": FETCHED_HEADER}
    sampler.add_known(ev.pop("digests"))
    ev["profile"], ev["opt_level"] = RECORD_STD, RECORD_OPT
    ev["command_sha256"] = hashlib.sha256(shlex.join(cmd[:-2]).encode("utf-8")).hexdigest()
    ev["object"] = file_sha256(obj)
    return ev


def make_names(text):
    r"""The prerequisites of a Make rule as GCC and Clang write it with
    `-M` (the target, a colon, then the names, lines continued by a
    backslash), each name decoded from Make's escapes (`\ ` for a space,
    `\#` for `#`, `$$` for `$`); None if a name holds a sequence the
    reader does not decode (a backslash before anything else, or a lone
    `$`), rather than a name that is no file."""
    body = text.replace("\\\n", " ").partition(":")[2]
    out = []
    for raw in re.findall(r"(?:\\.|[^\s\\])+", body):
        name, i = [], 0
        while i < len(raw):
            c = raw[i]
            if c == "\\":
                if raw[i + 1] not in " #":
                    return None
                name.append(raw[i + 1])
                i += 2
            elif c == "$":
                if raw[i + 1:i + 2] != "$":
                    return None
                name.append("$")
                i += 2
            else:
                name.append(c)
                i += 1
        out.append("".join(name))
    return out


def dep_files(cc, prog, level, src, bdir, cc_flags=()):
    """The files CC's own preprocessing of SRC reads (`-M`, untimed, with
    the timed compile's arguments, from BDIR as the timed compile runs),
    or None if it does not say. Each call writes its own dependency file,
    so one that writes none does not inherit another's. For GCC and
    Clang (lean-cc's `-M` is the host GCC's: lean_reads)."""
    fd, dep = tempfile.mkstemp(dir=bdir, prefix="deps-", suffix=".d")
    os.close(fd)
    os.unlink(dep)
    cmd = prog.compile_cmd(cc, level, src, os.devnull, cc_flags)[:-6] + ["-M", "-MF", dep, "-x", "c", src]
    try:
        r = subprocess.run(cmd, cwd=bdir, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, timeout=TIMEOUT)
        with open(dep, encoding="utf-8") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError, subprocess.TimeoutExpired):
        return None
    finally:
        if os.path.lexists(dep):
            os.unlink(dep)
    if r.returncode != 0:
        return None
    names = make_names(text)
    if names is None:
        return None
    return [n if os.path.isabs(n) else os.path.join(bdir, n) for n in names]


def lean_reads(prog, lean_cc, level, src, bdir):
    """The files lean-cc's own frontend reads compiling SRC at LEVEL: a
    recording compile with the timed compile's fixed arguments, from the
    repository's root as the timed compile runs, its record's
    `source.reads` (absolute paths); None if it does not say. (lean-cc's
    `-M` delegates to the host GCC, which reads other headers.)"""
    rdir = os.path.join(bdir, "inventory")
    os.makedirs(rdir, exist_ok=True)
    cmd = prog.fixed_compile_cmd(lean_cc, level, src, os.path.join(rdir, "unit.o"))
    if cmd is None:
        return None
    rc, out, j, obj = recording_compile(lean_cc, cmd[1:], rdir)
    try:
        reads = j["source"]["reads"]
    except (KeyError, TypeError):
        return None
    # Only a compile that wrote its object, with no bug line or panic, says
    # what it read.
    if rc != 0 or not os.path.isfile(obj) or failure_in(join_refusals(lines_of(out), cmd[-3])):
        return None
    if not isinstance(reads, list) or not all(isinstance(x, str) for x in reads):
        return None
    return [x if os.path.isabs(x) else os.path.join(REPO, x) for x in reads]


def build(prog, cc, level, bdir, reps, keep_diags, lean=False, cc_flags=(), around=lambda: None, evidence=None):
    """Compile (and link) PROG with CC at LEVEL in BDIR, calling AROUND
    immediately before and after each compiler invocation (each compile
    attempt and the link). With EVIDENCE (a theorem row's: {"sampler":
    Sampler, "units": list}), each unit's input files are sampled
    (Sampler): for lean-cc at -O1, each unit's recording compile comes
    first (record_unit), its evidence appended to EVIDENCE["units"] with
    `object_same`, whether every timed attempt wrote the recording's
    object, and a second recording after the last attempt must give the
    same evidence (the inventory at both ends: a header newly selected in
    between, by `__has_include` say, makes the evidence unstable); for any
    other compiler or level, the files its preprocessing reads (GCC's and
    Clang's `-M`, dep_files; lean-cc's own frontend at that level,
    lean_reads), learnt before each attempt and after the last, each
    inventory of the unit the same set as its first (a header selected
    in between, by `__has_include` say, makes the evidence unstable). A
    compile that exits 0 and writes no object is an error."""
    res = dict(units={}, compile_seconds=0.0)
    objs, diags, other, ok = [], [], [], True
    recording = evidence is not None and lean and level == DIAG_LEVEL

    def inventory(src, seen):
        fs = lean_reads(prog, cc, level, src, bdir) if lean else dep_files(cc, prog, level, src, bdir, cc_flags)
        if fs is None:
            evidence["sampler"].stable = False
            return
        evidence["sampler"].add(fs)
        if seen and set(fs) != seen[0]:
            evidence["sampler"].stable = False
        seen[:1] = seen[:1] or [set(fs)]
    for k, src in enumerate(prog.srcs):
        obj = os.path.join(bdir, f"{k:02d}-{os.path.basename(src)}.o")
        unit = display_path(src, prog.roots)
        ev, objects = None, []
        if recording:
            around()
            ev = record_unit(prog, cc, src, bdir, evidence["sampler"])
            around()
            evidence["units"].append(ev)
        # The attempts' objects are hashed only when a recording can use them.
        hashing = ev is not None and "none" not in ev
        seen = []
        best, rc, err = None, None, ""
        # A failure (a BUG line, a panic) in any of lean-cc's attempts, not
        # only the last, makes the unit an error, whatever its exit status
        # (scripts/codegen-baseline.sh).
        failed, fail_err = False, None
        # Each attempt's failures are read from its refusals put back
        # together, so that a fragment of a `#line` name in a refusal
        # split over lines is not taken for a failure line.
        cmd = prog.compile_cmd(cc, level, src, obj, cc_flags)
        # A theorem row's lean-cc compiles are run from the repository's
        # root through the recording compile's fixed paths, since lean-cc
        # records the source and the command line in the object: so its
        # object can be the recording's (requirement 2). Its diagnostics'
        # relative locations are taken from the repository's root.
        cwd, said = bdir, src
        fixed = prog.fixed_compile_cmd(cc, level, src, obj) if evidence is not None and lean else None
        if fixed is not None:
            cmd, cwd, said = fixed, REPO, fixed[-3]

        def split(text):
            """lean-cc's lines with its refusals put back together, a
            terminal option refusal taken out first, from the lines as
            written (its lines quote an argument, which may hold anything:
            a failure-like line, or one join_refusals would join)."""
            ls = lines_of(text)
            opt = terminal_option_refusal(ls, cmd)
            if opt:
                while ls and not ls[-1].strip():
                    ls = ls[:-1]
                ls = ls[:-len(opt[1])]
            return join_refusals(ls, said), opt

        # A compile that exits 0 and writes no object has not compiled: each
        # attempt writes its own object (a later attempt does not inherit an
        # earlier one's), checked as soon as it exits, so an objectless
        # attempt makes the unit an error whatever the attempts after it do.
        no_object = False
        for _ in range(max(1, reps)):
            if evidence is not None and not recording:
                inventory(src, seen)
            # Each attempt writes its own object: a successful attempt that
            # wrote none does not inherit the one before.
            if os.path.lexists(obj):
                os.unlink(obj)
            around()
            rc, sec, _, err = run_timed(cmd, cwd)
            around()
            if hashing:
                objects.append(file_sha256(obj) if rc == 0 else None)
            best = sec if best is None else min(best, sec)
            if lean and failure_in(split(err)[0]):
                failed = True
                fail_err = fail_err if fail_err is not None else err
            if rc != 0:
                break
            if not os.path.isfile(obj):
                no_object = True
                break
        if fail_err is not None and not failure_in(split(err)[0]):
            err = fail_err  # publish the attempt that failed, not a later clean one
        lines, opt = split(err) if lean else (lines_of(err), None)
        d, o = parse_diagnostics(err, lean, lines)
        # A refusal is lean-cc's exit status 1 whose last line is one of the
        # driver's rejections, with no failure; anything else that fails is
        # an error.
        last = [x for x in lines if x.strip()][-1:]
        # An option refusal counts only as the unit's last line or lines
        # (the refusal itself, over as many lines as the argument it
        # quotes; split took it out); an option-shaped line before it
        # stays an other error.
        rejected = bool(opt) or (bool(last) and bool(REJECTED.search(last[0])))
        refused_unit = lean and rc == 1 and rejected and not failed
        if lean:
            for x in o:
                if REJECTED.search(x) and not SUMMARY.match(x):
                    d.append(driver_refusal(x, said))
            if opt:
                d.append(dict(code=OPTION_CODE, message=publish_option_refusal(opt[0], cmd, prog.roots)))
            o = [x for x in o if not (REJECTED.search(x) and not SUMMARY.match(x))]
        if no_object:
            o = o + ["the compile exited 0 but wrote no object"]
        res["units"][unit] = dict(rc=rc, seconds=round(best, 4), refused=refused_unit, failed=failed)
        if no_object:
            res["units"][unit]["object"] = False
        if evidence is not None and not recording:
            inventory(src, seen)
        if hashing:
            # The recording's object is every timed attempt's (requirement 2),
            # and a recording after the last attempt gives the same evidence.
            around()
            again = record_unit(prog, cc, src, bdir, evidence["sampler"])
            around()
            if again != ev:
                evidence["sampler"].stable = False
            ev["object_same"] = (rc == 0 and not failed and ev["object"] is not None
                                 and all(h == ev["object"] for h in objects))
        if lean:
            # Whether one of the unit's own reasons has a code, recorded
            # before the program's diagnostics are deduplicated: a unit
            # refused without one gives its program an unknown reason
            # (generate.py, reasons).
            res["units"][unit]["coded"] = any(x.get("code") for x in d)
        res["compile_seconds"] += best
        if rc != 0 or failed or no_object:
            ok = False
        if keep_diags:
            for x in d:
                if BUG.search(f": error: {x['message']} [{x['code']}]"):
                    x["failure"] = True
                if "file" in x:
                    x["file"] = display_path(x["file"] if fixed is None else prog.unfixed(x["file"]), prog.roots)
                x["message"] = strip_paths(x["message"], prog.roots)
                x["unit"] = unit
            diags += d
            # With each line's failure flag, from the line as lean-cc
            # wrote it: a unit's displayed name may hold `: ` itself.
            other += [(failure_line(line), f"{unit}: {sanitise(line, prog.roots)}") for line in o]
        objs.append(obj)
    res["compile_seconds"] = round(res["compile_seconds"], 4)
    units = list(res["units"].values())
    if ok:
        res["status"] = "ok"
    elif lean and all((u["rc"] == 0 and not u["failed"] and u.get("object", True)) or u["refused"] for u in units):
        res["status"] = "refused"
    else:
        res["status"] = "error"
    exe = None
    if ok and prog.link:
        exe = os.path.join(bdir, prog.name)
        around()
        rc, sec, _, err = run_timed([cc, *cc_flags, level, STD] + objs + ["-o", exe] + prog.libs, bdir)
        around()
        # A link that exits 0 but writes no executable has not linked, and
        # nor has a lean-cc link that reports a failure (a panic) on the way.
        written = rc == 0 and os.path.isfile(exe)
        if rc == 0 and not written:
            err += "the link exited 0 but wrote no executable\n"
        if lean and failure_in(lines_of(err)):
            written = False
        res["link"] = "ok" if written else "failed"
        res["link_seconds"] = round(sec, 4)
        if not written:
            exe = None
            res["status"] = "link-failed"
            if keep_diags:
                other += [(failure_line(line), f"link: {sanitise(line, prog.roots)}")
                          for line in lines_of(err) if line.strip()]
    return res, exe, diags, other


def changed_paths(paths):
    """This checkout's paths under PATHS (repository-relative) that differ
    from HEAD: modified, staged, untracked or ignored (git status), or None
    if git cannot say."""
    r = subprocess.run(["git", "-C", REPO, "status", "--porcelain=v1", "-z", "--untracked-files=all",
                        "--ignored=matching", "--"] + [":(literal)" + p for p in paths], capture_output=True)
    if r.returncode != 0:
        return None
    out, items = [], r.stdout.decode("utf-8", "replace").split("\0")
    i = 0
    while i < len(items):
        e = items[i]
        i += 1
        if len(e) < 4:
            continue
        out.append(e[3:].rstrip("/"))
        if e[0] in "RC" or e[1] in "RC":  # a rename's or copy's source follows
            out.append(items[i].rstrip("/"))
            i += 1
    return sorted(set(out))


def clean_at(commit, paths):
    """The PATHS (repository-relative files or directories) that this
    checkout has as they are at COMMIT, which must still be its HEAD: each
    is in COMMIT, and git status shows nothing under it (modified, staged,
    untracked or ignored). Only these are linked at the revision
    (results.json `verified`, and each row's build `verified`); none if
    git cannot say."""
    paths = sorted({p for p in paths if isinstance(p, str) and p and "\n" not in p})
    if not commit or not paths:
        return set()
    head = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    changed = changed_paths(paths)
    if head.returncode != 0 or head.stdout.strip() != commit or changed is None:
        return set()
    r = subprocess.run(["git", "-C", REPO, "cat-file", "--batch-check"], capture_output=True, text=True,
                       input="".join(f"{commit}:{p}\n" for p in paths))
    lines = r.stdout.splitlines()
    if r.returncode != 0 or len(lines) != len(paths):
        return set()
    return {p for p, line in zip(paths, lines)
            if len(line.split()) == 3 and line.split()[1] in ("blob", "tree")
            and not any(m == p or m.startswith(p + "/") for m in changed)}


def repo_paths(x):
    """Every repository path ({"repo": P}) in the build description X."""
    if isinstance(x, dict):
        return ([x["repo"]] if isinstance(x.get("repo"), str) else []) + [p for v in x.values() for p in repo_paths(v)]
    if isinstance(x, list):
        return [p for v in x for p in repo_paths(v)]
    return []


def input_fingerprints(br):
    """bench/run.py's input fingerprints (the manifest's sha256 and each
    REPO_INPUTS file's), with None for a file that cannot be read: a
    missing benchmark input does not stop a collection of other rows."""
    def fp(path):
        try:
            return br.sha256_file(path)
        except OSError:
            return None
    return dict(manifest_sha256=fp(br.manifest_path()),
                repo={p: fp(os.path.join(REPO, p)) for p in br.REPO_INPUTS})


def method_paths(br, programs_file):
    """The repository files and directories the pages link for every row:
    the collector, its configuration, the protocol's runner, document,
    expected values and workload inputs, and the index's directories."""
    out = ["scripts/tracker/collect.py", "bench/run.py", "docs/BENCHMARKS.md", "bench/expected.tsv",
           "bench/embench", "bench/lua", "scripts/tracker/classics"] + list(br.REPO_INPUTS)
    out += [programs_file] if programs_file else []
    for w in br.WORKLOADS + [br.target_mode(w) for w in br.WORKLOADS]:
        out += [rel for root, rel in list(w.get("srcs", [])) + list(w.get("incs", [])) if root == "repo"]
        out += [x[1] for x in w.get("args", []) if not isinstance(x, str) and x[0] == "repo"]
    return out


def workload_table(br):
    """bench/run.py's WORKLOADS as JSON: each workload's smoke-mode and
    target-mode build and run, with their build ids and recorded args."""
    def recipe(w):
        keep = ("srcs", "incs", "defs", "libs", "flags_str", "args", "reference", "validate")
        return dict({k: w[k] for k in keep if k in w}, build_id=br.build_id(w), recorded_args=br.recorded_args(w))
    return {w["name"]: dict(smoke=recipe(w), target=recipe(br.target_mode(w))) for w in br.WORKLOADS}


def run_verdict(ref, got):
    """How the run GOT ((status, stdout)) compares with gcc's REF (None if
    gcc's run did not complete): a timeout is never agreement."""
    why = run_failure(got[0])
    if why:
        return why
    if ref is None:
        return "no reference"
    return "same" if got == ref else "differs"


def time_runs(exe, args, cwd, stdin_path, reps, expect, unset=(), around=lambda: None):
    """The median wall-clock seconds of REPS runs of EXE (after the checked
    run, which serves as the warm-up), with every sample; None as the median,
    and why, if any run's (status, output) is not EXPECT, the checked run's.
    AROUND is called immediately before and after each launch (the inputs
    sampled at each use, docs/design/TRACKER-THEOREMS.md section 3.6,
    requirement 4). These are timings on the collection host, not the
    benchmark protocol (docs/BENCHMARKS.md)."""
    samples = []
    for _ in range(reps):
        around()
        rc, out, sec = run_exe(exe, args, cwd, stdin_path, unset)
        around()
        if (rc, out) != tuple(expect):
            why = run_failure(rc) or "differs"
            return dict(median=None, samples=[round(x, 6) for x in samples], failed=why)
        samples.append(sec)
    return dict(median=round(statistics.median(samples), 6), samples=[round(x, 6) for x in samples])


def run_exe(exe, args, cwd, stdin_path, unset=()):
    """One run of EXE: (status, stdout, seconds). The status is the exit
    status, "timeout", or "not started" if the executable cannot be
    launched (OSError: a linker that wrote no valid executable), which
    is recorded as the run's verdict rather than ending the collection.
    UNSET: environment variables removed for the run (the row's
    `unset_env`)."""
    env = {k: v for k, v in os.environ.items() if k not in unset} if unset else None
    try:
        if stdin_path is None:
            rc, sec, out, _ = run_timed([exe] + args, cwd, env=env)
        else:
            with open(stdin_path, "rb") as f:
                rc, sec, out, _ = run_timed([exe] + args, cwd, stdin=f, env=env)
    except OSError:
        return "not started", b"", 0.0
    return rc, out, sec


def run_failure(rc):
    """Why a run with status RC did not complete, or None if it did."""
    if rc in ("timeout", "not started"):
        return rc
    return "crashed" if rc < 0 else None


def main(argv=None):
    """The collection (_collect), with SIGCHLD at SIG_DFL throughout if it
    was inherited ignored, then restored. Ignored, the kernel would reap
    every child at exit, and subprocess would report each compile and
    run that it could not wait for as exiting 0; and every child,
    generation steps too, would inherit it, so a step's own tools would
    lose their statuses the same way.

    The collection owns this process's children while it runs: a caller
    that runs it in process must have no children of its own then (one
    that exits stays a zombie until the caller reaps it, and a generation
    step's subreaper may adopt one's orphans). collect.py's own command
    line has none."""
    old_chld = signal.getsignal(signal.SIGCHLD)
    try:
        if old_chld == signal.SIG_IGN:
            signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        return _collect(argv)
    finally:
        if old_chld == signal.SIG_IGN:
            signal.signal(signal.SIGCHLD, signal.SIG_IGN)


def _collect(argv):
    ap = argparse.ArgumentParser(prog="collect.py", allow_abbrev=False)
    ap.add_argument("--lean-cc", required=True)
    ap.add_argument("--gcc", default="gcc")
    ap.add_argument("--clang", default="auto", help="auto (clang on PATH, if any), none, or a path")
    ap.add_argument("--levels", default=",".join(LEVELS))
    ap.add_argument("--reps", type=int, default=1, help="compiles per unit; the fastest is kept")
    ap.add_argument("--run-reps", type=int, default=5,
                    help="timed runs of each row with run = true that runs correctly; the median is kept (0: none)")
    ap.add_argument("--only", help="comma-separated program names")
    ap.add_argument("--programs", default=os.path.join(HERE, "programs.toml"))
    ap.add_argument("--theorems", default=os.path.join(HERE, "theorems.toml"),
                    help="the sample theorems' table: its rows' programs get theorem evidence")
    ap.add_argument("--no-verify", action="store_true",
                    help="testing only: do not run bench/fetch.sh --verify-only")
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    if a.run_reps < 0:
        ap.error("--run-reps must be 0 or more")
    # The configuration and the protocol's runner, checked before they are
    # read (clean_at); a path that fails here is not linked even if it is
    # clean by the end. An empty BENCH_MANIFEST is the default, as
    # bench/fetch.sh takes it. Any other is resolved once (symlinks before
    # "..", as the filesystem does), so the manifest that is parsed and
    # hashed is the one bench/fetch.sh verifies against.
    if os.environ.get("BENCH_MANIFEST") == "":
        del os.environ["BENCH_MANIFEST"]
    elif os.path.exists(os.environ.get("BENCH_MANIFEST", "")):  # (a path the kernel refuses stays refused)
        os.environ["BENCH_MANIFEST"] = os.path.realpath(os.environ["BENCH_MANIFEST"])
    git = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True)
    commit = git.stdout.strip() if git.returncode == 0 else None
    # The configuration's path in this repository, or None (a --programs
    # file elsewhere, which the pages cannot link).
    pf = os.path.realpath(a.programs)
    programs_file = (os.path.relpath(pf, os.path.realpath(REPO))
                     if pf.startswith(os.path.realpath(REPO) + os.sep) else None)
    config = {"scripts/tracker/collect.py", "bench/run.py"} | ({programs_file} if programs_file else set())
    unchecked = config - clean_at(commit, config)
    levels = [x for x in a.levels.split(",") if x]
    for lv in levels:
        if lv not in LEVELS:
            ap.error(f"unknown level {lv}")
    if DIAG_LEVEL not in levels:
        ap.error(f"--levels must include {DIAG_LEVEL}")
    # An empty BENCH_CACHE is unset, as bench/fetch.sh takes it.
    cache = os.path.realpath(os.environ.get("BENCH_CACHE") or os.path.join(REPO, ".cache", "bench"))
    os.environ["BENCH_CACHE"] = cache
    br = load_bench_run()
    # As bench/run.py does: no variable that changes a compiler's options
    # behind its command line (Clang's CCC_OVERRIDE_OPTIONS; CL and _CL_ in
    # its CL mode) reaches the
    # compilers, so each level is the level its results are shown under.
    for v in br.UNSET_ENV:
        os.environ.pop(v, None)
    # The file checked and published (its real path), not a symlink to it.
    specs = tomlsubset.load(pf)["program"]
    # A row's name names its build directories and its page (p/NAME.html):
    # lower-case letters, digits and dashes, one row each.
    seen = set()
    for s in specs:
        n = s.get("name")
        if not isinstance(n, str) or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", n):
            ap.error(f"program name {n!r}: lower-case letters, digits and dashes only")
        if n in seen:
            ap.error(f"program name {n!r} is used by more than one row")
        seen.add(n)
    if a.only:
        names = set(a.only.split(","))
        unknown = names - {s["name"] for s in specs}
        if unknown:
            ap.error(f"unknown programs: {', '.join(sorted(unknown))}")
        specs = [s for s in specs if s["name"] in names]
    progs = [Program(s, br, cache) for s in specs]
    # The programs a sample theorem is about, whose builds record the
    # evidence the page attaches it by (docs/design/TRACKER-THEOREMS.md
    # section 3.6); a table that cannot be read names none.
    try:
        theorem_names = {r.get("program") for r in tomlsubset.load(a.theorems).get("theorem", [])
                         if isinstance(r, dict)}
    except (OSError, UnicodeDecodeError, ValueError):
        theorem_names = set()
    # The manifest the inputs are verified against and fingerprinted (its
    # fingerprint now, before it is read, checked again after the checks).
    manifest_sha = input_fingerprints(br)["manifest_sha256"]
    try:
        manifest = parse_manifest(br.manifest_path())
    except (OSError, UnicodeDecodeError):
        # A repository-only collection does not need it; one with cached
        # inputs fails their verification instead.
        manifest = {}
    records = sorted({p.record for p in progs if p.record != "repo"})
    verifying = bool(records) and not a.no_verify
    if verifying:
        v = subprocess.run(["bash", os.path.join(REPO, "bench", "fetch.sh"), "--verify-only"] + records)
        if v.returncode != 0:
            print("collect: the cached inputs do not verify; run bench/fetch.sh " + " ".join(records),
                  file=sys.stderr)
            return 1

    lean_cc = os.path.abspath(a.lean_cc)
    gcc = program_path(a.gcc)
    clang = None
    if a.clang == "auto":
        clang = shutil.which("clang")
    elif a.clang != "none":
        clang = program_path(a.clang)
    compilers = {"lean-cc": dict(path=lean_cc, version=compiler_version(lean_cc),
                                  available=os.access(lean_cc, os.X_OK)),
                 "gcc": dict(path=gcc, version=compiler_version(gcc), available=True),
                 "clang": dict(path=clang, version=None, available=clang is not None)}
    clang_why = None
    if clang:
        compilers["clang"]["version"], clang_why = clang_version(clang)
    if not compilers["lean-cc"]["available"]:
        print(f"collect: {lean_cc} is not executable", file=sys.stderr)
        return 1
    if compilers["gcc"]["version"] is None:
        print(f"collect: cannot run {a.gcc}", file=sys.stderr)
        return 1
    if clang_why:
        compilers["clang"].update(available=False, note=clang_why)
    elif clang and compilers["clang"]["version"] is None:
        compilers["clang"]["available"] = False
    if clang_why:
        pass
    elif not compilers["clang"]["available"]:
        compilers["clang"]["note"] = "no clang on the host that collected these results"
    else:
        flags, why = clang_config_flags(clang, compilers["clang"]["version"])
        if why:
            compilers["clang"].update(available=False, note=why)
        else:
            compilers["clang"]["flags"] = flags

    methods = method_paths(br, programs_file)
    verified = clean_at(commit, methods) - unchecked
    fingerprints = input_fingerprints(br)
    if verifying and fingerprints["manifest_sha256"] != manifest_sha:
        print("collect: the manifest changed while the cached inputs were verified against it", file=sys.stderr)
        return 1
    out = dict(schema=SCHEMA,
               date=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
               commit=commit,
               levels=levels, diag_level=DIAG_LEVEL, reps=a.reps, run_reps=a.run_reps,
               programs_file=programs_file,
               # Whether bench/fetch.sh checked the rows' cached inputs
               # against the manifest's checksums before the builds (false
               # with --no-verify, or with no record row to check).
               inputs_checked=verifying,
               # The benchmark protocol's input fingerprints at this
               # revision: a results file with the same ones measured the
               # files this revision has (generate.py links them).
               inputs=fingerprints,
               # Of the paths the pages link for every row, those the
               # checkout had as at `commit` at the start and the end of
               # the collection (clean_at); each row's build has its own.
               verified=[],
               # bench/run.py's workload table at this revision, which
               # the program pages describe the protocol runs by.
               workloads=workload_table(br), repo_inputs=list(br.REPO_INPUTS),
               compilers={k: {kk: vv for kk, vv in v.items() if kk != "path"} for k, v in compilers.items()},
               host=dict(machine=platform.machine(), kernel=platform.release(),
                         os=os_name(), cpu_model=cpu_model()),
               programs=[])
    tmp = tempfile.mkdtemp(prefix="lvcc-tracker-", dir=os.environ.get("TMPDIR", "/var/tmp"))
    try:
        for prog in progs:
            print(f"== {prog.name}", flush=True)
            rec = manifest.get(prog.record, {})
            entry = dict(name=prog.name, title=prog.spec["title"], kind=prog.spec["kind"],
                         record=prog.record, bench=list(prog.spec.get("bench", [])),
                         upstream=rec.get("upstream"), revision=rec.get("revision"),
                         licence=rec.get("licence"),
                         units=[display_path(s, prog.roots) for s in prog.srcs],
                         results={}, diagnostics=[], other_errors=[])
            # What the build was made from, beyond the names: the defines and
            # each source's SHA-256 (the page attaches a sample theorem only to
            # a build of the source and defines its program module records).
            entry["defs"] = [redact_arg(d, prog.roots) for d in prog.defs]  # no host path published
            entry["unit_sha256"] = [file_sha256(s) for s in prog.srcs]
            if "witness" in prog.spec:
                entry["witness"] = prog.spec["witness"]
            missing = [s for s in prog.srcs if not os.path.isfile(s)]
            if missing:
                entry["missing"] = [display_path(s, prog.roots) for s in missing]
                out["programs"].append(entry)
                print(f"  missing inputs; run bench/fetch.sh {prog.record}", flush=True)
                continue
            # The row's repository files, as at the revision before its
            # generation step and builds and still after them (clean_at).
            row_paths = repo_paths(prog.describe()) + ["scripts/tracker/collect.py"] \
                + ([programs_file] if programs_file else []) + (["bench/run.py"] if prog.spec.get("bench") else [])
            before = clean_at(commit, row_paths) - unchecked
            why = prog.generate(tmp, gcc)
            if why:
                entry["missing"] = [f"generated inputs ({why})"]
                # The configured units, the ones it would have generated too.
                entry["units"] += [f"generated/{s}" for s in prog.gen_srcs]
                out["programs"].append(entry)
                print(f"  generation failed: {why}", flush=True)
                continue
            entry["units"] = [display_path(s, prog.roots) for s in prog.srcs]
            # The generated units' digests too, before the first build
            # (requirement 7): the digest list follows the units.
            entry["unit_sha256"] += [file_sha256(s) for s in prog.srcs[len(entry["unit_sha256"]):]]
            entry["build"] = prog.describe()
            evidence = None
            if prog.name in theorem_names:
                evidence = dict(sampler=Sampler(), units=[])
                if prog.stdin:
                    evidence["sampler"].add([prog.stdin])
            ref_out = None
            order = ["gcc", "clang", "lean-cc"]
            for cname in order:
                c = compilers[cname]
                if not c["available"]:
                    continue
                entry["results"][cname] = {}
                # -O1 first: gcc's -O1 run is the reference every other run
                # is checked against.
                for lv in sorted(levels, key=lambda x: x != "-O1"):
                    bdir = os.path.join(tmp, prog.name, cname, lv.lstrip("-"))
                    os.makedirs(bdir)
                    keep = cname == "lean-cc" and lv == DIAG_LEVEL
                    def around(prog=prog, entry=entry):
                        # Each compiler invocation is bracketed by digests:
                        # a source that differs, before or after any of
                        # them, from its first digest has none recorded (an
                        # edit made and reverted inside a single compiler
                        # run is not seen).
                        entry["unit_sha256"] = [h if h is not None and file_sha256(s) == h else None
                                                for s, h in zip(prog.srcs, entry["unit_sha256"])]
                        if evidence is not None:
                            evidence["sampler"].check()
                    res, exe, diags, other = build(prog, c["path"], lv, bdir, a.reps, keep,
                                                   lean=cname == "lean-cc", cc_flags=c.get("flags", ()),
                                                   around=around, evidence=evidence)
                    if keep:
                        entry["diagnostics"] = dedupe(diags)
                        entry["diagnostics_total"] = sum(x["repeats"] for x in entry["diagnostics"])
                        # The failures first, so no truncation can hide the
                        # cause of an error.
                        entry["diagnostics"].sort(key=lambda x: not x.get("failure"))
                        entry["diagnostics"] = entry["diagnostics"][:MAX_DIAGS]
                        # Failure lines first, so the cap cannot drop the cause.
                        other.sort(key=lambda x: not x[0])
                        entry["other_errors"] = [x[1] for x in other[:MAX_OTHER]]
                    if prog.run and exe:
                        around()  # the stdin file, sampled at each use (requirement 4)
                        got = run_exe(exe, prog.args, bdir, prog.stdin, prog.unset_env)[:2]
                        around()
                        if cname == "gcc" and lv == "-O1":
                            # Only a run that exits 0 is a reference (every
                            # program run exits 0 on success): two launches
                            # that fail alike are no agreement.
                            ref_out = None if run_failure(got[0]) or got[0] != 0 else got
                            res["run"] = ("reference" if ref_out else
                                          run_failure(got[0]) or f"exit status {got[0]}")
                        else:
                            res["run"] = run_verdict(ref_out, got)
                        if res["run"] in ("reference", "same") and a.run_reps > 0:
                            res["runtime"] = time_runs(exe, prog.args, bdir, prog.stdin, a.run_reps, got, prog.unset_env,
                                                       around=around)
                            if res["run"] == "reference" and res["runtime"]["median"] is None:
                                # gcc -O1 disagreed with itself: no reference.
                                ref_out = None
                                res["run"] = "unstable"
                    entry["results"][cname][lv] = res
                    shutil.rmtree(bdir, ignore_errors=True)
                    print(f"  {cname} {lv}: {res['status']} {res['compile_seconds']:.3f}s", flush=True)
            entry["build"]["verified"] = sorted(before & clean_at(commit, repo_paths(entry["build"]) + row_paths))
            if evidence is not None:
                entry["theorem_inputs"] = theorem_inputs(prog, entry, evidence)
            out["programs"].append(entry)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    out["verified"] = sorted(verified & clean_at(commit, methods))
    # The cached inputs again, after the builds (a shared cache can be
    # refreshed by another checkout meanwhile): checked only if they still
    # verify against the same manifest.
    if verifying:
        again = subprocess.run(["bash", os.path.join(REPO, "bench", "fetch.sh"), "--verify-only"] + records,
                               stdout=subprocess.DEVNULL)
        if again.returncode != 0 or input_fingerprints(br)["manifest_sha256"] != manifest_sha:
            print("collect: the cached inputs no longer verify after the builds; published as not checked",
                  file=sys.stderr)
            out["inputs_checked"] = False
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    with open(a.out, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
        f.write("\n")
    print(f"collect: wrote {a.out}")
    return 0


def theorem_inputs(prog, entry, evidence):
    """What a theorem row's build was made from, as the page attaches its
    theorem by (docs/design/TRACKER-THEOREMS.md section 3.6, requirements
    1 to 4): lean-cc -O1's evidence of each unit (record_unit; none without
    a lean-cc -O1 build), whether every sampled input kept its digest
    (`stable`: the units, the files each compiler's preprocessing read, the
    stdin file), and the SHA-256s (theoremunits.value_sha256) of the row's
    defines, its arguments (absent kept apart from empty) and its resolved
    link arguments, as given, before any redaction, and of its stdin file
    (None for none)."""
    units = []
    for ev in evidence["units"]:
        units.append({k: v for k, v in ev.items() if k != "object"})
    return dict(units=units if len(units) == len(prog.srcs) else None,
                stable=evidence["sampler"].stable and None not in entry["unit_sha256"],
                defs_sha256=theoremunits.value_sha256(prog.defs),
                args_sha256=theoremunits.value_sha256(prog.spec.get("args")),
                libs_sha256=theoremunits.value_sha256(prog.libs),
                stdin_sha256=evidence["sampler"].first.get(prog.stdin) if prog.stdin else None)


def dedupe(diags):
    """DIAGS without repeats (a header's diagnostic recurs in every unit
    that includes it), in their first order; `repeats` is the number of
    distinct units that report it."""
    seen, out = {}, []
    for d in diags:
        key = (d["code"], d["message"], d.get("file"), d.get("line"), d.get("col"))
        if key in seen:
            seen[key][1].add(d.get("unit"))
            continue
        e = {k: v for k, v in d.items() if k != "unit"}
        seen[key] = (e, {d.get("unit")})
        out.append(e)
    for e, units in seen.values():
        e["repeats"] = len(units)
    return out


def os_name():
    try:
        with open("/etc/os-release", encoding="utf-8") as f:
            for line in f:
                if line.startswith("PRETTY_NAME="):
                    return line.split("=", 1)[1].strip().strip('"')
    except OSError:
        pass
    return platform.system()


def cpu_model():
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    return line.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor() or None


def _terminate(signum, _frame):
    """SIGTERM, SIGHUP or SIGINT: unwind as an exit, so that every `finally` runs
    (the scratch directory is removed). While a generation step runs,
    procgroup.run_group blocks these signals from the launch on and runs
    this in its wait as it takes one (its SystemExit going on through the
    cleanup), or as the mask is restored if one arrives while the group is
    killed and reaped: either way the step's process group is killed, and
    reaped (the leader, then an attempt at the rest for up to 60 s), before the exit
    goes on."""
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, _terminate)
    signal.signal(signal.SIGHUP, _terminate)
    # Ctrl-C too, so that it is taken in a step's wait like the others.
    signal.signal(signal.SIGINT, _terminate)
    sys.exit(main())
