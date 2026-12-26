# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""Unit tests of the software tracker (scripts/tracker, docs/TRACKER.md;
run by tests/run.sh): collect.py's diagnostic parsing, path display and
deduplication; generate.py's classification, escaping and output; the
checked-in tables (programs.toml, unblockers.toml, which must have a rule
for every intake diagnostic code in the Lean sources); and the deploy
workflow's triggers, permissions and action pins; and, with a built lean-cc
(VCC_TRACKER_LEAN_CC, or .lake/build/bin/lean-cc, as tests/run.sh
requires), that every only-blocker demo is refused for its witness alone.
Needs no fetched inputs. Prints one PASS/FAIL line per test; exits non-zero if
any fails.
Usage: python3 -I tests/tracker_test.py"""
import contextlib
import errno
import glob
import hashlib
import html
import io
import json
import os
import random
import re
import shlex
import shutil
import select
import signal
import subprocess
import sys
import tempfile
import threading
import types
import urllib.parse
import time
from html.parser import HTMLParser

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(ROOT, "scripts", "tracker", "classics", "fib.c"), "rb") as _f:
    FIB_SHA = hashlib.sha256(_f.read()).hexdigest()
sys.path.insert(0, os.path.join(ROOT, "scripts", "tracker"))
import collect  # noqa: E402
import childenv  # noqa: E402
import generate as gen  # noqa: E402
import procgroup  # noqa: E402
import tomlsubset  # noqa: E402

fails = 0

# The driver's visibility refusal (Lua's, #469) after its position, as
# lean-cc prints it, without its code: Driver.subsetRefusal's text, from
# its one call in Driver/Frontend.lean (its literals unescaped).
_vis_ = re.search(r'subsetRefusal \.visibility \(toString pos\) "((?:[^"\\]|\\.)*)" "((?:[^"\\]|\\.)*)"\)',
                  open(os.path.join(ROOT, "Driver", "Frontend.lean"), encoding="utf-8").read())
VIS_MSG = (re.sub(r"\\(.)", r"\1", _vis_.group(1)) + "outside the verified subset"
           + re.sub(r"\\(.)", r"\1", _vis_.group(2))) if _vis_ else "(no visibility refusal in Driver/Frontend.lean)"

# The only-blocker demos (docs/TRACKER.md, Unblockers): each row, its source
# and its witness, the one unblocker it is written to be refused for.
DEMOS = {
    "dfold": ("dfold.c", "floats"),
    "vcount": ("vcount.c", "volatile"),
    "vfilter": ("vfilter.c", "abi-domain"),
    # Demos of an option, whose source another row builds without it.
    "isqrt-fp": ("isqrt.c", "codegen-settings"),
    "crc32-g3": ("crc32.c", "hardening-debug"),
    **{n_: (n_ + ".c", w_) for n_, w_ in (
        ("memflip", "provenance"), ("vpoints", "varargs-defs"), ("tagsort", "aggregates"),
        ("sentinel", "fn-ptr"), ("fwdcall", "functions"), ("bubble", "jumps"), ("bufsize", "builtins"),
        ("opcall", "enums-abi"), ("hooks", "attributes"), ("kadane", "gnu-ext"), ("dot", "pragma"),
        ("utoa", "names"), ("states", "driver"), ("wordptr", "d72-unions"),
        ("cursor", "d72-sequencing"), ("popcount", "pic"), ("fnaddr", "got"),
        ("pascal", "vla"), ("tlscount", "tls"), ("refcount", "atomics"),
        ("barrier", "asm"), ("gauss", "complex"), ("constcommon", "common"), ("fact128", "unsupported"),
        ("threaded", "computed-goto"), ("floorprobe", "math-builtins"), ("wrap", "return-void-expr"),
        ("defaults", "frontend"), ("packet", "flexible-init"))},
}
# Former demos lean-cc now compiles, collected with the demos so that a
# regression that refuses one again is seen (times: stack arguments;
# ptrdiff: pointer subtraction, #706; rgb: stack parameters, #755;
# words: a byte pointer back to a word pointer, #755 PR 2; records: a byte
# pointer back to a structure pointer, #755 PR 3; rpn: function pointers,
# fn-ptr F3a; qsort: a function-pointer parameter, fn-ptr F3b-i; visit: a
# function pointer taking a pointer to a structure, fn-ptr F3b-ii; mandel:
# double scalars,
# #692's S3b; gcdkr: static K&R definitions, the functions unblocker's PR B;
# powkr: external K&R definitions, the functions unblocker's definitions
# without a prototype at any linkage;
# dsum: arrays of double and pointers to them, #869; dnorm: qualified
# floating types, #870; heapsort: structure assignment, #771; inssort:
# assignment of a structure with padding, #1162; revcast:
# identity pointer casts, #808, which retired void-ptr; digits: an element
# of a named array and another variable around a call, d72-sequencing S1;
# endian: a union member's address passed to a parameter the callee only
# dereferences, d72-unions U2; dprint: a trailing double of a variadic
# call, #868; bytes: a byte view of an integer variable, #361 P1; isqrt
# and crc32: their sources without the options of their demos, isqrt-fp
# and crc32-g3, which took those roles over; bytetype: a byte member read
# through a cast, #599 C2; trace-va: a variadic definition called with
# trailing arguments, varargs-defs PR 1a, which took trace.c's construct
# over from the library-unit demo; tentative: a
# single-unit tally built under -fcommon, Q7 PR 5, which accepts the
# option; constcommon took the common demo's role over; ticks: static
# volatile objects read and stored, c-2c's first flip, vcount.c, a
# volatile read-modify-write, the demo now; vsum: va_arg, varargs-defs
# PR 2; vcopy: va_copy, varargs-defs PR 3, vpoints.c, a va_arg of a
# structure pointer, the demo now; membyte: a byte view of a
# member read inline, the slice.pun read lift, memflip.c, a store through
# one, the demo now; wordbytes: a union member's address taken from the
# declared union, d72-unions UA2', wordptr.c, the address through a
# pointer, the demo now; lights: a parameter of an enumerated type,
# docs/design/ENUMS.md E3-ii; levels: a named enumerated parameter of a
# variadic definition, docs/design/ENUMS.md E5, opcall.c, an implicit
# conversion from a pointer to an enumerated type to one to its
# compatible type, the demo now).
# Former demos that are library units (compiled with -c, neither linked
# nor run): trace.c, varargs-defs' demo before PR 1a admitted its
# variadic definition.
LEAN_LIB_OK = ["trace"]
LEAN_OK = ["times", "ptrdiff", "rgb", "words", "records", "rpn", "qsort", "visit", "mandel", "gcdkr", "powkr", "dsum", "dnorm", "heapsort", "inssort", "revcast", "digits", "endian", "dprint", "bytes",
           "isqrt", "crc32", "bytetype", "trace-va", "tentative", "ticks", "vsum", "vcopy", "membyte", "wordbytes", "lights", "levels"]
# The extension demos the strict-C17 check (-std=c17 -pedantic-errors)
# skips, their construct being GNU C's (some, such as hooks and barrier,
# happen to pass it too).
NOT_STRICT = {"kadane", "hooks", "barrier", "threaded", "fact128", "defaults", "wrap", "packet"}


nresults = 0  # the results printed, for the completion trailer tests/run.sh checks (#649)


def check(name, ok):
    global fails, nresults
    nresults += 1
    print(("PASS " if ok else "FAIL ") + "tracker: " + name)
    if not ok:
        fails += 1


class Tables(HTMLParser):
    """Collects each table as header rows and body rows of cells
    (tag, colspan, rowspan, alignment class)."""

    def __init__(self):
        super().__init__()
        self.tables, self.cur, self.part, self.footer, self.in_footer = [], None, None, [], False

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "table":
            self.cur = dict(head=[], body=[])
            self.tables.append(self.cur)
        elif tag in ("thead", "tbody") and self.cur is not None:
            self.part = "head" if tag == "thead" else "body"
        elif tag == "tr" and self.cur is not None:
            self.cur[self.part or "body"].append([])
        elif tag in ("th", "td") and self.cur is not None:
            cls = (a.get("class") or "").split()
            self.cur[self.part or "body"][-1].append(
                (tag, int(a.get("colspan") or 1), int(a.get("rowspan") or 1),
                 "num" if "num" in cls else "center" if "text-center" in cls else "left"))
        elif tag == "footer":
            self.in_footer = True
        elif tag == "p" and self.in_footer:
            self.footer.append("")

    def handle_endtag(self, tag):
        if tag == "table":
            self.cur, self.part = None, None
        elif tag == "footer":
            self.in_footer = False

    def handle_data(self, data):
        if self.in_footer and self.footer:
            self.footer[-1] += data


def grid(rows):
    """The rows as a grid of (row, column) -> cell, honouring spans."""
    g, width = {}, 0
    for i, row in enumerate(rows):
        j = 0
        for cell in row:
            while (i, j) in g:
                j += 1
            for di in range(cell[2]):
                for dj in range(cell[1]):
                    g[(i + di, j + dj)] = cell
            j += cell[1]
        width = max([width] + [c + 1 for (r, c) in g if r == i])
    return g, width


def table_problems(html):
    """Tables whose header and body rows disagree on the number of columns,
    or a column whose heading and cells are aligned differently."""
    t = Tables()
    t.feed(html)
    probs = []
    for n, tab in enumerate(t.tables):
        if not tab["head"]:
            continue
        hg, hw = grid(tab["head"])
        heading = {c: hg[(max(r for (r, c2) in hg if c2 == c), c)] for c in range(hw)}
        for k, row in enumerate(tab["body"]):
            bg, bw = grid([row])
            if bw != hw:
                probs.append(f"table {n} body row {k}: {bw} columns, header {hw}")
                continue
            if len(row) == 1 and row[0][1] == hw:
                continue        # a full-width group row (kind-row)
            for c in range(hw):
                if bg[(0, c)][3] != heading[c][3]:
                    probs.append(f"table {n} row {k} column {c}: cell {bg[(0, c)][3]}, heading {heading[c][3]}")
    if t.footer and not (len(t.footer) >= 2 and t.footer[-1].strip().startswith("Look adapted")):
        probs.append("the credit is not a paragraph of its own at the end of the footer")
    if "is-center" in html.split("<footer", 1)[-1].split(">", 1)[0]:
        probs.append("the footer is a flex row (is-center), so its paragraphs run on")
    return probs


def raises(f, exc=gen.DataError):
    try:
        f()
    except exc:
        return True
    return False


# --- collect.py: diagnostics ------------------------------------------------
err = ("many.c:19:11: error: a call of the variadic function 'printf' passes 23 arguments; the slice passes at most "
       "22 [slice.call]\n"
       "/usr/include/stdio.h:350:12: error: a parameter of 'printf' has type 'pointer to const char', "
       "outside the slice [slice.type]\n"
       "error: string literals are outside the slice [slice.string]\n"
       "x.c:1:1: error: the elaboration profile rejects atomic types and operations (__atomic_load_n) "
       "[profile.atomics]\n"
       "x.c:3:1: error: something without a code\n"
       "lean-cc: hello.c: outside the slice (6 reasons above)\n"
       "lean-cc: hello.c: outside the slice (1 reason above)\n"
       "lean-cc: DEPENDENCIES_OUTPUT is set; unset it\n")
d, o = collect.parse_diagnostics(err)
check("parse_diagnostics: four coded diagnostics",
      [x["code"] for x in d] == ["slice.call", "slice.type", "slice.string", "profile.atomics"])
check("parse_diagnostics: location and message",
      d[0] == dict(code="slice.call", message="a call of the variadic function 'printf' passes 23 arguments; the "
                   "slice passes at most 22", file="many.c", line=19, col=11))
check("parse_diagnostics: a diagnostic without a location", "file" not in d[2])
check("parse_diagnostics: an uncoded error and a standalone driver error are kept, the summaries dropped",
      o == ["x.c:3:1: error: something without a code", "lean-cc: DEPENDENCIES_OUTPUT is set; unset it"])

cache = "/c/bench"
roots = [(cache + "/zlib/unpacked/zlib-1.3.1", "zlib"), (ROOT, "")]
check("display_path: under the record root",
      collect.display_path(cache + "/zlib/unpacked/zlib-1.3.1/sub/../deflate.c", roots) == "zlib/deflate.c")
check("display_path: in the repository",
      collect.display_path(os.path.join(ROOT, "scripts/tracker/classics/hello.c"), roots)
      == "scripts/tracker/classics/hello.c")
check("display_path: a system header as it is",
      collect.display_path("/usr/include/stdio.h", roots) == "/usr/include/stdio.h")
check("display_path: any other host path by its base name only",
      collect.display_path("/home/runner/work/secret/x.h", roots) == "x.h")
check("display_path: a prefix of a directory name is not that directory",
      collect.display_path(cache + "/zlib/unpacked/zlib-1.3.1x/a.c", roots) == "a.c")

check("sanitise: a warning's location relative to its record",
      collect.sanitise(cache + "/zlib/unpacked/zlib-1.3.1/zlib.h:9:1: warning: w [attr.ignored]", roots)
      == "zlib/zlib.h:9:1: warning: w [attr.ignored]")
check("sanitise: host paths inside a message reduced to base names",
      collect.sanitise("/usr/bin/ld: /tmp/lvcc-tracker-1/p/a.o: undefined reference to 'f'", roots)
      == "ld: a.o: undefined reference to 'f'")

check("strip_paths: an include operand in a coded message reduced to its base name",
      collect.strip_paths("'/home/u/w/inc/missing.h' file not found", roots) == "'missing.h' file not found")

dd = collect.dedupe([dict(code="a.b", message="m", file="h.h", line=1, col=1, unit="u1"),
                     dict(code="a.b", message="m", file="h.h", line=1, col=1, unit="u2"),
                     dict(code="a.b", message="m", file="h.h", line=2, col=1, unit="u2")])
check("dedupe: a header's diagnostic in two units counts twice, once listed",
      [x["repeats"] for x in dd] == [2, 1] and all("unit" not in x for x in dd))
dd = collect.dedupe([dict(code="a.b", message="m", file="f.c", line=1, col=1, unit="u1")] * 2)
check("dedupe: the same diagnostic twice in one unit counts once", [x["repeats"] for x in dd] == [1])
d, o = collect.parse_diagnostics("lean-cfront: error: output limit reached [cpp.output-limit]\n")
check("parse_diagnostics: the frontend's location-less form",
      [x["code"] for x in d] == ["cpp.output-limit"] and d[0]["message"] == "output limit reached" and not o)
check("strip_paths: a quoted path with spaces",
      collect.strip_paths("'/home/u/my work/inc dir/a b.h' file not found", roots) == "'a b.h' file not found")
check("strip_paths: a double-quoted path containing a single quote",
      collect.strip_paths('"/home/u/my work/O\'Brien/x y.h" not found', roots) == '"x y.h" not found')
check("strip_paths: a lone quoted slash is a token, not a path",
      collect.strip_paths("token '/' is not valid in preprocessor expressions", roots)
      == "token '/' is not valid in preprocessor expressions"
      and collect.strip_paths('token "/" here', roots) == 'token "/" here')
check("strip_paths: the frontend's unquoted missing-include path, spaces and all, reduced to its file name",
      collect.strip_paths("/var/tmp/private build/sdk/internal.h: No such file or directory", roots)
      == "internal.h: No such file or directory"
      and collect.strip_paths("/home/u/a b/c.h: cannot read the file", roots) == "c.h: cannot read the file"
      and collect.strip_paths("/tmp/SDK: local headers/include/missing.h: No such file or directory", roots)
      == "missing.h: No such file or directory"
      and collect.strip_paths("/tmp/a: b/x.h: Not a directory", roots) == "x.h: Not a directory")
check("run_verdict: a timeout is never agreement, and needs a completed reference",
      collect.run_verdict((0, b"x"), ("timeout", b"x")) == "timeout"
      and collect.run_verdict(None, (0, b"x")) == "no reference"
      and collect.run_verdict((0, b"x"), (0, b"y")) == "differs"
      and collect.run_verdict((0, b"x"), (1, b"x")) == "differs"
      and collect.run_verdict((0, b"x"), (0, b"x")) == "same")
check("compile_cmd: every compiler gets -std=gnu17",
      "-std=gnu17" in collect.Program(dict(name="t", title="t", kind="classic", record="repo",
                                           root="scripts/tracker/classics", srcs=["fib.c"]),
                                      None, "/c").compile_cmd("cc", "-O1", "a.c", "a.o"))


def level_refused(spec_, br_):
    try:
        collect.Program(spec_, br_, "/c")
        return None
    except SystemExit as e:
        return str(e)


ol_ = []
for lv_ in ("-O2", "--optimize", "--optimize=3"):
    ol_br_ = types.SimpleNamespace(WORKLOADS=[dict(name="w", record="repo", srcs=["a.c"], defs=["-DN=1", lv_])],
                                   build_id=lambda w: "b", resolve=lambda s: "/r/" + s)
    ol_ += [(lv_, level_refused(dict(name="t", title="t", kind="classic", record="repo",
                                     root="scripts/tracker/classics", srcs=["fib.c"], defs=[lv_]), None)),
            (lv_, level_refused(dict(name="t", title="t", kind="classic", bench=["w"]), ol_br_))]
check("collect: a level in defs, a row's or its bench workload's, is refused: -O2, and GCC's --optimize and"
      " --optimize=3",
      len(ol_) == 6 and all(x_ is not None and f"the optimisation level '{lv_}'" in x_ for lv_, x_ in ol_))

# --- generate.py: classification ----------------------------------------------
ubs, rules = gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))
check("classify: slice.stmt-expr and a refused statement expression are gnu-ext",
      gen.classify("slice.stmt-expr", "a statement expression at statement position is in the slice only if ...", rules) == "gnu-ext"
      and gen.classify("slice.expr", "a statement expression is outside the slice, except one at statement position with no objects and no value", rules) == "gnu-ext")
check("classify: slice.placement-attribute is attributes",
      gen.classify("slice.placement-attribute", "the attribute 'retain' is outside the slice: GCC can flag ...", rules) == "attributes"
      and gen.classify("slice.placement-attribute", "the preprocessor query __has_attribute(noinit) is outside the slice: ...", rules) == "attributes")
check("classify: a variadic call past the INTEGER or SSE limit (directly or through a pointer) and the bounds.* limits are unclassified (bounds "
      "finished, #755), bounds.volatile volatile, an unprototyped variadic definition functions",
      gen.classify("slice.call", "a call of the variadic function 'printf' passes 23 arguments counted as of class INTEGER (every argument but a float or double); the slice passes "
                   "at most 22", rules) == "unclassified"
      and gen.classify("slice.call", "a call of the variadic function 'printf' passes 9 arguments counted as of class SSE (its float and double ones); the slice "
                       "passes at most 8, all in registers", rules) == "unclassified"
      and gen.classify("slice.call", "a call of a pointer to a variadic function passes 23 arguments counted as of class INTEGER "
                       "(every argument but a float or double); the slice passes at most 22", rules) == "unclassified"
      and gen.classify("bounds.params", "x", rules) == "unclassified"
      and gen.classify("bounds.align", "x", rules) == "unclassified"
      and gen.classify("bounds.volatile", "x", rules) == "volatile"
      and gen.classify("slice.function", "the function 'f' is a variadic definition without a prototype, outside "
                       "the slice", rules) == "functions")
check("classify: c-2c's slice.volatile refusals are volatile",
      gen.classify("slice.volatile", "a compound assignment, '++' or '--' of a volatile object is outside the slice "
                   "(a volatile read-modify-write)", rules) == "volatile")
# A volatile object refused for its shape is refused for its type without
# the volatile qualifiers too, where that is outside the slice
# (Slice.volRestTy, #1387 round 4): its own diagnostic, quoting that type,
# keeps the type's own unblocker (the messages are lean-cc's).
_VR = ("outside the slice (only the integer types other than __int128, float, double, pointers to slice types, to "
       "float and double, to void, to structures and unions and to arrays of slice types and of float and double, of "
       "fixed, positive lengths in every dimension, structures and unions, one-dimensional arrays of them, and arrays, "
       "to any depth, of the integer and pointer types and of float and double, const or not, not volatile, not "
       "realigned by a GNU aligned attribute on a typedef or pointer declarator, not GNU may_alias)")
check("classify: the type of a refused volatile object, without its qualifiers, keeps its own unblocker",
      all(gen.classify_all("slice.type", f"{w} has type '{t}', " + _VR, rules) == [u] for w, t, u in [
          ("the global 'v'", "__int128", "unsupported"), ("the global 'v'", "long double", "unsupported"),
          ("the global 'v'", "double _Complex", "complex"), ("the global 'v'", "an enumerated type", "enums-abi"),
          ("the global 'v'", "_Atomic int", "atomics"), ("the global 'v'", "aligned(8) int", "attributes"),
          ("'v' in 'f'", "long double", "unsupported"), ("'v' in 'f'", "array of long double", "unsupported")])
      and gen.classify_all("slice.type", "the global 'p' has type 'pointer to a function type', a pointer to a "
                           "function type: it points to a variadic function type, outside the slice (a call through "
                           "a pointer to a variadic function is a later fn-ptr step's, not F3b's)", rules) == ["fn-ptr"]
      and gen.classify_all("slice.volatile", "the global 'p' has type 'volatile pointer to a function type', outside "
                           "the slice's volatile objects (only volatile integer types other than _Bool, __int128 and "
                           "the enumerated types, not realigned by a GNU aligned attribute, and arrays of fixed, "
                           "positive lengths of them)", rules) == ["volatile"])
check("classify: a call without a prototype outside the slice is functions",
      gen.classify("slice.call", "this direct call without a prototype is outside the slice: a direct call without a "
                   "prototype, by the function's own C name, is in the slice only of a definition of the unit whose "
                   "parameters its arguments match in number and type, or with no arguments of a function the unit "
                   "only declares", rules) == "functions"
      and gen.classify("slice.call", "a call without a prototype of 'f', whose merged type has one (a later prototype "
                       "or prototype-form definition), is outside the slice: the slice keeps calls without a prototype "
                       "to definitions of the unit without one, and calls with no arguments through a declaration without one "
                       "of a function the unit does not define, the merged type having none; to bring the call in, declare a "
                       "prototype compatible with the "
                       "definition before the call, under which each argument converts to its parameter's type as by "
                       "assignment",
                       rules) == "functions")
check("classify: a call without a prototype through a function pointer is fn-ptr, not functions",
      gen.classify("slice.call", "a call without a prototype through a pointer to a function type (not a direct call "
                   "of a named function) is outside the slice", rules) == "fn-ptr")
# A located bounds.size diagnostic is an implementation-limit failure for
# the collector (collect.BUG_CODE), so it is no refusal reason, whatever its
# rule (unclassified) says; bounds.params, a refusal, is not one.
check("collect: a located bounds.size is a failure line, bounds.params a refusal",
      collect.BUG.search("a.c:3:5: error: the object 'x' is too large [bounds.size]")
      and collect.BUG.coded("a.c:3:5: error: the object 'x' is too large [bounds.size]")
      and not collect.BUG.search("a.c:3:5: error: the function 'f' has 40 parameters [bounds.params]"))
check("classify: other slice.function falls to its catch-all",
      gen.classify("slice.function", "function 'f' has no prototype", rules) == "functions")
check("classify: a noreturn GCC ignores waits for the frontend",
      gen.classify("slice.noreturn-attribute", "the attribute 'pure' on a function declared noreturn", rules)
      == "frontend")
check("classify: _Noreturn main is unsupported, not further function forms",
      gen.classify("slice.function", "the function 'main' is _Noreturn; C17 6.7.4p4 forbids a function "
                   "specifier on main", rules) == "unsupported"
      and gen.classify("slice.function", "the function 'entry' is _Noreturn and has the symbol 'main', "
                       "outside the slice", rules) == "unsupported"
      and gen.classify("slice.asm-shared", "the function 'h' is _Noreturn and its symbol 'h2' is not its C "
                       "name or is shared with another C name (__asm__), outside the slice", rules) == "asm")
# const and restrict are in the intake (#222): a refused type that quotes
# const is refused for its other part.
check("classify: a qualified type is refused for what is not const",
      gen.classify("slice.type", "a parameter of 'f' has type 'pointer to const void', outside", rules)
      == "unclassified"
      and gen.classify("slice.type", "'x' in 'f' has type 'const volatile int', outside", rules) == "volatile"
      and gen.classify("slice.type", "'x' in 'f' has type 'const double', outside", rules) == "floats")
# The #221 interim refusals are provenance work (decision 52; its back-cast
# refusal, a slice.conv, went in #361's P2); GNU arithmetic on 'void *' is
# a GNU extension.
check("classify: the #221 subobject-provenance refusals, void-pointer arithmetic and the size refusal (unclassified)",
      gen.classify("slice.pun", "a type-changing pointer conversion used inline for an access", rules)
      == "provenance"
      and gen.classify("slice.pun-unseq", "an expression with a designation through a type-changing pointer conversion", rules)
      == "provenance"
      and gen.classify("slice.expr", "a pointer conversion of a conditional whose arms the semantics classifies "
                       "differently (one a member access, the other a possible representation access) is "
                       "outside the slice", rules) == "provenance"
      and gen.classify("slice.expr", "arithmetic on a 'void *' (a GNU extension) is outside the slice", rules)
      == "gnu-ext"
      and gen.classify("slice.expr", "a pointer subtraction whose element size is 2^63 bytes or more is outside "
                       "the slice", rules) == "unclassified"
      and gen.classify("slice.conv", "a pointer-to-pointer conversion from 'pointer to int' to 'pointer to "
                       "function' is outside the slice (only between pointer types of the slice, 'void *' "
                       "included)", rules) == "unclassified")
# A structure assignment out of place (Slice.checkAggPlaced) names "a
# builtin" and "a volatile read" among what it refuses; it is aggregates,
# not builtins (Quake, pr_cmds.c) or volatile. The builtins rule itself
# must not fit it, nor another slice.expr message that only says
# "builtin" (so reverting that rule's pattern alone fails here, though the
# aggregates rule before it would still catch the structure assignment).
# The builtin messages are as real C source produces them: the
# structure assignment and the floating builtins from the corpus
# (sqlite3.c, glibc-libm s_fabs.c), the two __builtin_memcpy refusals from
# tests/intake/reject/memcpy-large.c and memcpy-value.c.
AGG_PLACED_ = ("a structure assignment inside a larger expression (other than on a path of comma operands and "
               "casts to void from the full expression's root), or with an operand holding a store, a call, a "
               "builtin or a volatile read: its whole store and read could be unsequenced with another access to "
               "the structure's bytes, which the semantics treats as a conflict where C17 may not "
               "(docs/C-SEMANTICS.md, decision 72)")
BUILTINS_RULES_ = [r for r in rules if r["unblocker"] == "builtins" and gen.rule_codes(r) == ("slice.expr",)]
check("classify: slice.expr's builtin rule takes builtins only, not a structure assignment's mention of one",
      len(BUILTINS_RULES_) == 1
      and not gen.fits(BUILTINS_RULES_[0], "slice.expr", AGG_PLACED_)
      and not gen.fits(BUILTINS_RULES_[0], "slice.expr", "an operand holding a builtin is outside the slice")
      and gen.classify("slice.expr", "an operand holding a builtin is outside the slice", rules) != "builtins"
      and gen.classify_all("slice.expr", AGG_PLACED_, rules) == ["aggregates"]
      and gen.classify_all("slice.expr", "the size of __builtin_memcpy must be an integer literal (possibly cast) "
                           "or a sizeof, from 0 to 4096, and a converted literal must have an integer type of the "
                           "slice, not volatile (not an enumerated one); other constant expressions, such as 1 + 1, "
                           "are refused", rules) == ["builtins"]
      and gen.classify_all("slice.expr", "the value of __builtin_memcpy is used; the slice admits it only where its "
                           "value is discarded (as a statement, or cast to void)", rules) == ["builtins"]
      and gen.classify_all("slice.expr", "the floating builtins are outside the slice", rules) == ["builtins"])
# A refused comparison names its operands' type (Slice.lean, checkExpr):
# double is floats, double _Complex complex (not floats, which its
# 'double' would match), __int128 and long double unsupported (PLAN.md,
# Language scope; not floats, which 'long double' would match), an
# enumerated type enums-abi. The intake tests in tests/run.sh pin the
# emitted wording.
cmp_ = "a comparison of '{}' values outside the supported integer and pointer comparisons"
check("classify: a refused comparison goes by its operands' type (floats, complex, the catch-all)",
      gen.classify("slice.expr", cmp_.format("double"), rules) == "floats"
      and gen.classify("slice.expr", cmp_.format("float"), rules) == "floats"
      and gen.classify("slice.expr", cmp_.format("double _Complex"), rules) == "complex"
      and gen.classify("slice.expr", cmp_.format("__int128"), rules) == "unsupported"
      and gen.classify("slice.expr", cmp_.format("long double"), rules) == "unsupported"
      and gen.classify("slice.expr", cmp_.format("an enumerated type"), rules) == "enums-abi")
# The types' own refusals and conversions go the same way (the messages
# lean-cc gives: tests/tracker_test.py's demos check them through lean-cc).
ty_ = ("'x' in 'main' has type '{}', outside the slice (only the integer types other than __int128, pointers "
       "to slice types and to structures and unions, const or not, not volatile)")
check("classify: long double, __int128 and enumerated types, their objects and conversions, are unsupported, "
      "unsupported and enums-abi; a complex conversion is complex; an array's decay is aggregates",
      [gen.classify("slice.type", ty_.format(t_), rules) for t_ in
       ("long double", "__int128", "unsigned __int128", "an enumerated type", "double", "int *")]
      == ["unsupported", "unsupported", "unsupported", "enums-abi", "floats", "aggregates"]
      and gen.classify("slice.conv", "a cast from 'long double' to 'int' is outside the slice", rules) == "unsupported"
      and gen.classify("slice.conv", "a cast from '__int128' to 'int' is outside the slice", rules) == "unsupported"
      and gen.classify("slice.conv", "a integer promotion from 'an enumerated type' to 'unsigned int' is outside "
                       "the slice", rules) == "enums-abi"
      and gen.classify("slice.conv", "a conversion from 'int' to 'double _Complex' is outside the slice",
                       rules) == "complex"
      and gen.classify("slice.conv", "an array-to-pointer decay of 'array of int' is outside the slice",
                       rules) == "aggregates"
      # Only a quoted type, not the slice's own list in its message (a
      # synthetic control: the intake admits this conversion).
      and gen.classify("slice.conv", "a cast from 'int' to 'char' is outside the slice (only the integer types "
                       "other than __int128)", rules) == "aggregates")
# Codex #642 round 1: nested and qualified unsupported types; a
# conversion's own named reason (alignment, provenance) before its
# operand types; an explicitly aligned array; a volatile string
# initialiser; the frontend's unsupported.long-double; an identifier
# containing 'variadic' is not the reason (the messages are lean-cc's,
# checked by hand at the pinned compiler).
check("classify: unsupported types nested or qualified, aligned arrays, volatile string "
      "initialisers, pointer conversions of volatile or function pointees, unsupported.long-double, "
      "an identifier named like a reason",
      [gen.classify("slice.type", ty_.format(t_), rules) for t_ in
       ("const __int128", "pointer to __int128", "array of __int128", "const long double", "pointer to long double",
        "aligned(32) array of int")]
      == ["unsupported"] * 5 + ["attributes"]
      and gen.classify("slice.conv", "a conversion between different pointer types from 'pointer to __int128' to "
                       "'pointer to char' is outside the slice", rules) == "unsupported"
      and gen.classify("slice.conv", "a conversion between different pointer types from 'pointer to long double' "
                       "to 'pointer to char' is outside the slice", rules) == "unsupported"
      and gen.classify("slice.conv", "an array-to-pointer decay of 'aligned(32) array of int' is outside the slice",
                       rules) == "attributes"
      # sqlite3-shell's pointer conversions of a volatile or function pointee
      # (each the restricted type's alone, not the catch-all's unclassified).
      and [gen.classify_all("slice.conv", "a conversion between different pointer types from '" + f_ + "' to '" + t_
                            + "' is outside the slice (only between pointer types of the slice, 'void *' included)", rules)
           for f_, t_ in (("pointer to volatile a structure or union type", "pointer to void"),
                          ("pointer to volatile unsigned int", "pointer to void"),
                          ("pointer to volatile unsigned int", "pointer to unsigned int"),
                          ("pointer to pointer to volatile unsigned int", "pointer to void"),
                          ("pointer to volatile a structure or union type", "pointer to a structure or union type"),
                          ("pointer to volatile unsigned short", "pointer to char"),
                          ("pointer to volatile unsigned int", "pointer to char"),
                          ("pointer to volatile unsigned short", "pointer to unsigned char"),
                          ("pointer to volatile unsigned int", "pointer to unsigned char"),
                          ("pointer to volatile unsigned short", "pointer to unsigned int"),
                          ("pointer to const pointer to a function type", "pointer to void"),
                          ("pointer to pointer to a function type", "pointer to void"),
                          ("pointer to pointer to a function type", "pointer to pointer to void"))] \
          == [["volatile"]] * 10 + [["fn-ptr"]] * 3
      # Neither is `alone`: another restricted type adds its unblocker.
      and [gen.classify_all("slice.conv", "a conversion between different pointer types from '" + f_
                            + "' to 'pointer to void' is outside the slice", rules)
           for f_ in ("pointer to volatile _Atomic int", "pointer to _Atomic pointer to a function type")] \
          == [["volatile", "atomics"], ["fn-ptr", "atomics"]]
      and gen.classify("slice.init", "a string initialiser of a destination of type 'array of volatile char' is "
                       "outside the slice (a volatile array, or one inside a volatile object)", rules) == "volatile"
      and gen.classify("unsupported.long-double", "long double _Complex values are not supported",
                       rules) == "unsupported"
      and gen.classify("slice.function", "function 'not_variadic' has no prototype; the slice needs prototypes",
                       rules) == "functions"
      and gen.classify("slice.call", "a call of the variadic function 'f' passes 23 arguments counted as of class INTEGER (every argument but a float or double); the slice passes "
                       "at most 22", rules) == "unclassified")
# Codex #642 round 2: a diagnostic whose quoted type names two restricted
# features counts under both (`also` rules), so neither is the only
# blocker; the first match is unchanged.
ca_ = lambda c_, m_: gen.classify_all(c_, m_, rules)
VF0_ = "the function '{}' is a variadic definition without a prototype, outside the slice"
alone_bad_ = os.path.join(tempfile.mkdtemp(prefix="vcc-tracker-alone-"), "t.toml")
with open(alone_bad_, "w") as f:
    f.write('[[unblocker]]\nid = "unclassified"\ntitle = "u"\norder = 1\n'
            '[[rule]]\ncode = ["slice.type"]\nunblocker = "unclassified"\nalso = true\nalone = true\n')
check("classify_all: a quoted type naming two restricted features needs both unblockers",
      ca_("slice.type", ty_.format("pointer to double _Complex volatile")) == ["volatile", "complex"]
      and ca_("slice.type", ty_.format("pointer to long double _Complex")) == ["unsupported"]
      and ca_("slice.conv", "a conversion between different pointer types from 'pointer to long double _Complex' to "
              "'pointer to char' is outside the slice") == ["unsupported"]
      and ca_("slice.expr", cmp_.format("long double _Complex")) == ["unsupported"]
      and ca_("slice.type", ty_.format("pointer to volatile __int128")) == ["volatile", "unsupported"]
      and ca_("slice.type", ty_.format("volatile an enumerated type")) == ["volatile", "enums-abi"]
      and ca_("slice.type", ty_.format("aligned(16) array of pointer to void")) == ["attributes"]
      and ca_("slice.conv", "a conversion between different pointer types from 'pointer to aligned(16) int' to "
              "'pointer to char' is outside the slice") == ["attributes"]
      and ca_("slice.type", ty_.format("pointer to __int128")) == ["unsupported"]
      and ca_("slice.call", "a call of the variadic function 'volatile_x' passes 23 arguments counted as of class INTEGER (every argument but a float or double); the slice passes at "
              "most 22") == ["unclassified"]
      and ca_("bounds.volatile", "x 'volatile int'") == [gen.classify("bounds.volatile", "x 'volatile int'", rules)]
      and ca_(None, "x") == ["unclassified"])
# Codex #642 round 3, the messages lean-cc gives (checked by hand at the
# pinned compiler): an array shape or a function type beside another
# restricted feature counts too; a floating type (in the slice, qualified
# or not, since #870), pragma text and names (quoted, but not types) add
# nothing.
check("classify_all: array shapes, floating and function types beside another feature; not pragma text or names",
      ca_("slice.type", ty_.format("array of array of an enumerated type")) == ["enums-abi", "aggregates"]
      and ca_("slice.type", ty_.format("pointer to array of __int128")) == ["unsupported", "aggregates"]
      and ca_("slice.type", ty_.format("array of array of long double")) == ["unsupported", "aggregates"]
      and ca_("slice.type", ty_.format("pointer to const array of int")) == ["aggregates"]
      and ca_("slice.type", ty_.format("array of int")) == ["aggregates"]
      and ca_("slice.type", ty_.format("aligned(16) float")) == ["attributes"]
      # Codex #1016 round 3: a qualifier the slice refuses, not the floating type
      and ca_("slice.type", ty_.format("const volatile double")) == ["volatile"]
      and ca_("slice.type", ty_.format("const aligned(16) double")) == ["attributes"]
      # Codex #1016 round 4: an admitted floating operand of a refused
      # conversion or decay adds nothing (no `also` floats rule since #870)
      and ca_("slice.conv", "a conversion between different pointer types from 'pointer to const aligned(16) double' "
              "to 'pointer to const double' is outside the slice (only between pointer types of the slice, "
              "'void *' included)") == ["attributes"]
      and ca_("slice.conv", "a conversion between different pointer types from 'pointer to unsigned __int128' "
              "to 'pointer to const double' is outside the slice (only between pointer types of the slice, "
              "'void *' included)") == ["unsupported"]
      and ca_("slice.conv", "an array-to-pointer decay of 'array of const double' is outside the slice")
      == ["aggregates"]
      and ca_("slice.type", ty_.format("aligned(16) pointer to a function type")) == ["attributes", "fn-ptr"]
      and ca_("slice.type", ty_.format("pointer to long double")) == ["unsupported"]
      # Codex #653 round 1: a row of a two-dimensional array passed to
      # memcpy (Blowfish; the historical diagnostic, before #778 admitted
      # fixed-length rows: the printed type names no length, so the same
      # text now comes from a refused row type, of unknown length, say),
      # and a flexible array member's decay (heatshrink).
      and ca_("slice.conv", "a conversion between different pointer types from 'pointer to array of unsigned int' "
              "to 'pointer to void' is outside the slice (only between pointer types of the slice, 'void *' "
              "included)") == ["aggregates"]
      and ca_("slice.conv", "an array-to-pointer decay of 'array of unsigned char' is outside the slice")
      == ["aggregates"]
      and ca_("slice.conv", "a integer promotion from 'an enumerated type' to 'int' is outside the slice")
      == ["enums-abi"]
      and ca_("slice.type", ty_.format("pointer to double _Complex")) == ["complex"]
      and ca_("slice.pragma", "a #pragma in a function body ('message(\"volatile _Complex __int128 aligned(16) "
              "_Atomic enum\")') is outside the slice") == [gen.classify("slice.pragma", "x", rules)]
      and ca_("slice.type", ty_.format("int").replace("'x'", "'my_Complex_volatile_Atomic'")) == ["aggregates"]
      and ca_("slice.call", "a call of the variadic function 'my_Complex_log' passes 23 arguments counted as of class INTEGER (every argument but a float or double); the slice "
              "passes at most 22") == ["unclassified"]
      and ca_("slice.function", "the function 'my_Complex_log' is a variadic definition without a prototype, "
              "outside the slice") == ["functions"]
      and ca_("slice.abi", "the function 'my_Complex_log' has a parameter or result outside the ABI relation's "
              "domain, outside the slice") == ["abi-domain"])
# Codex #642 round 4: a GNU name with '$' is a name, not a type; a
# refusal naming its own cause (provenance, a volatile string
# destination) takes no other unblocker.
check("classify_all: names with '$' are not types; a refusal naming its cause stands alone",
      ca_("slice.type", ty_.format("array of array of int").replace("'x'", "'cache$__int128'"))
      == ["aggregates"]
      and ca_("slice.type", ty_.format("int").replace("'x'", "'v$float'")) == ["aggregates"]
      and ca_("slice.init", "a string initialiser of a destination of type 'aligned(16) array of volatile char' is "
              "outside the slice (a volatile array, or one inside a volatile object)") == ["volatile"]
      and raises(lambda: gen.load_unblockers(alone_bad_))
      # Codex #642 round 5: names with extended characters, a missing-
      # initialiser refusal quoting only names (Slice.lean's template), and
      # a custom table's quoted-name rule, which keeps matching names.
      and ca_("slice.type", ty_.format("array of array of int").replace("'x'", "'x\u0301__int128'"))
      == ["aggregates"]
      and ca_("slice.type", ty_.format("int").replace("'x'", "'caf\u00e9$_Atomic'")) == ["aggregates"]
      and ca_("slice.init", "'x\u0301float' in 'f' is a structure or union (or an array of them) without an "
              "initialiser; such an object needs one in this step (= {0} will do)") == ["aggregates"]
      and gen.classify("slice.function", VF0_.format("printf"),
                       [dict(code="slice.function", match=None, quoted=re.compile("^printf$"), unblocker="strings",
                             also=False),
                        dict(code="slice.function", match=None, quoted=None, unblocker="functions",
                             also=False)]) == "strings")
p642_ = dict(results={"lean-cc": {"-O1": dict(status="refused", units={})}},
             diagnostics=[dict(code="slice.type", message=ty_.format("pointer to volatile __int128"),
                               file="a.c", line=1, col=1)])
check("reasons: a diagnostic needing two unblockers is under both",
      sorted(gen.reasons(p642_, rules)) == ["unsupported", "volatile"])
# varargs-defs PR 1a admits variadic definitions: slice.function's "has a
# variadic definition" and slice.abi's "is variadic" refusals are gone. An
# unprototyped variadic definition (Slice.checkFunction's "without a
# prototype") is functions alone, and a slice.abi refusal is abi-domain,
# whatever its text says (the "is variadic" rule is gone). A floating
# trailing argument of a variadic call is floats, a structure or union one
# aggregates.
VD_ = ("the function '{}' is variadic, and a variadic definition is outside the ABI relation's domain, outside "
       "the slice")


def vrs_(*ds):
    return sorted(gen.reasons(dict(results={"lean-cc": {"-O1": dict(status="refused", units={})}},
                                   diagnostics=[dict(code=c_, message=m_, file=f_, line=l_, col=k_)
                                                for c_, m_, f_, l_, k_ in ds]), rules))
VM_ = ("the function '{}' is a variadic definition with the C name or symbol 'main', which the slice refuses for any "
       "variadic definition (a variadic main is a form C17 5.1.2.2.1p1 leaves to the implementation), outside the slice")
check("classify: a variadic main (Slice.checkFunction, varargs-defs PR 1a) is unsupported, not functions",
      gen.classify_all("slice.function", VM_.format("main"), rules) == ["unsupported"])
check("reasons: an unprototyped variadic definition is functions; a slice.abi refusal, even one saying "
      "'is variadic', is abi-domain",
      vrs_(("slice.function", VF0_.format("t"), "a.c", 3, 5), ("slice.abi", VD_.format("t"), "a.c", 3, 5))
      == ["abi-domain", "functions"]
      and vrs_(("slice.function", VF0_.format("t"), "a.c", 3, 5),) == ["functions"]
      and vrs_(("slice.abi", VD_.format("t"), None, None, None),) == ["abi-domain"])
# Codex #690 round 4: a call passing 23 int arguments and a trailing
# long double (counted as INTEGER too, Slice.sseTy) has both refusals at the call, at the same position (the Lean
# test variadic_call_both_refusals; a trailing double is accepted since
# #868), so neither is the program's only blocker.
check("reasons: a 23-int call with a trailing long double (24 INTEGER) is unclassified and unsupported",
      vrs_(("slice.call", "a call of the variadic function 'g' passes 24 arguments counted as of class INTEGER (every argument but a float or double); the slice "
            "passes at most 22",
            "a.c", 4, 10),
           ("slice.type", "a variadic argument of 'g' has type 'long double', outside the slice (only the integer "
            "types other than __int128, double, and pointers to slice types, to void, to structures and unions and "
            "to arrays of slice types, of fixed, positive lengths in every dimension, const or not, not volatile, "
            "and double unqualified)", "a.c", 4, 10))
      == ["unclassified", "unsupported"])
check("classify: a floating trailing argument of a variadic call is floats (the floats-off message), a structure one aggregates",
      gen.classify("slice.type", "a variadic argument of 'printf' has type 'a structure or union type', outside "
                   "the slice (only the integer types other than __int128, double, and poi"
                   "nters to slice types, to void, to structures and unions and to arrays of slice types, of fixed, positive lengths in every dimension, const or not, not volatile, and double unqualified)", rules) == "aggregates"
      and gen.classify("slice.type", "a variadic argument of 'printf' has type 'double', outside the slice "
                       "(only the integer types other than __int128, and pointers to"
                       " slice types, to void, to structures and unions and to arrays of slice types, of fixed, positive lengths in every dimension, const or not, not volatile)", rules) == "floats")
check("classify: a prefix rule (names.*)", gen.classify("names.symbol", "x", rules) == "names")
check("classify: an unknown frontend code falls to '*'", gen.classify("expr.cast", "x", rules) == "frontend")
# lean-c-frontend's own refusals, each in its named unblocker with its
# issue there (ledger decision 76); any other code stays in the catch-all.
fe_ = [("unsupported.computed-goto", "computed 'goto *' is not supported", "computed-goto"),
       ("unsupported.label-address", "the address of a label ('&&label') is not supported", "computed-goto"),
       ("unsupported.flexible-init", "initialization of a flexible array member is not supported", "flexible-init"),
       ("unsupported.builtin", "the builtin '__builtin_floor' is not supported", "math-builtins"),
       ("unsupported.builtin", "the builtin '__builtin_ceil' is not supported", "math-builtins"),
       ("unsupported.builtin", "the builtin '__builtin_copysign' is not supported", "math-builtins"),
       ("stmt.return-value", "'return' with a value, in function returning void", "return-void-expr"),
       # The intake's defensive check of the raw node (the frontend lowers the
       # GNU form to `e; return;` since f8a2f9da): a classification fixture.
       ("slice.return-void", "a return statement with a void expression is outside the slice", "return-void-expr"),
       ("unsupported.builtin", "the builtin '__builtin_floorl' is not supported", "frontend"),
       # Since lean-c-frontend f8a2f9da: the nodes and the static GNU form,
       # which the intake refuses until lvcc's semantics has them (#536, #537).
       ("slice.builtin", "__builtin_floor, __builtin_ceil, __builtin_trunc, __builtin_round, __builtin_rint and their "
        "variants are outside the slice", "math-builtins"),
       ("slice.builtin", "__builtin_copysign and its variants are outside the slice", "math-builtins"),
       ("slice.builtin", "the elementwise minimum and maximum builtins are outside the slice", "math-builtins"),
       # A control: the generic rule still takes the other slice.builtin refusals.
       ("slice.builtin", "__builtin_va_arg_pack and __builtin_va_arg_pack_len are outside the slice", "builtins"),
       ("slice.init", "the initialiser of the global 's' gives its flexible array member elements (a GNU extension), "
        "outside the slice", "flexible-init"),
       # Since lean-c-frontend 92db4912 (#283): labels as values, which the
       # intake refuses until lvcc's semantics has them (#565).
       ("slice.label-address", "the address of a label ('&&label', a GNU extension) is outside the slice",
        "computed-goto"),
       ("slice.label-address", "the initialiser of the global 't' takes the address of a label ('&&label', a GNU "
        "extension), outside the slice", "computed-goto"),
       ("slice.computed-goto", "a computed goto ('goto *', a GNU extension) is outside the slice", "computed-goto")]
got_ = [(c, m, gen.classify(c, m, rules)) for c, m, _ in fe_]
check("classify: each mapped lean-c-frontend code is in its named unblocker; others in the catch-all"
      + ("" if got_ == fe_ else f": {[g for g, w in zip(got_, fe_) if g != w]}"), got_ == fe_)
check("unblockers: the frontend's named unblockers link their lean-c-frontend issues",
      ubs["computed-goto"]["frontend_issues"] == [229] and ubs["flexible-init"]["frontend_issues"] == [214]
      and ubs["math-builtins"]["frontend_issues"] == [230] and ubs["return-void-expr"]["frontend_issues"] == [231]
      and ubs["math-builtins"]["issues"] == [536] and ubs["flexible-init"]["issues"] == [537]
      and ubs["computed-goto"]["issues"] == [565]
      and all(f'href="https://github.com/kim-em/lean-c-frontend/issues/{n_}">#{n_}</a>'
              in gen.ub_links("https://github.com/x/y", ubs[u_])
              for u_, n_ in (("computed-goto", 229), ("flexible-init", 214), ("math-builtins", 230),
                             ("return-void-expr", 231)))
      # Only the three with lvcc work (since lean-c-frontend f8a2f9da and
      # 92db4912) link an lvcc issue too.
      and all("https://github.com/x/y/issues" not in gen.ub_links("https://github.com/x/y", ubs[u_])
              for u_ in ("return-void-expr",))
      and all(f'href="https://github.com/x/y/issues/{n_}">#{n_}</a>' in gen.ub_links("https://github.com/x/y", ubs[u_])
              for u_, n_ in (("flexible-init", 537), ("math-builtins", 536), ("computed-goto", 565)))
      and "note" not in ubs["return-void-expr"]
      and "ledger decision" not in gen.ub_links("https://github.com/x/y", ubs["return-void-expr"])
      and ubs["frontend"]["title"] == "Other lean-c-frontend rejections")
check("classify: no code is unclassified", gen.classify(None, "x", rules) == "unclassified")
flex = ("a member of a structure or union outside the slice (incomplete, empty, packed, with a flexible "
        "array member, an alignment above 16, a const, volatile, enumerated, explicitly aligned or misaligned "
        "member, or such a structure or union inside) is outside the slice")
check("classify: a structure's boilerplate list of reasons is not a const qualifier",
      gen.classify("slice.member", flex, rules) == "aggregates"
      and gen.classify("slice.type", "'ap' in 'sum' has the type 'array of a structure or union type' of a "
                       "structure or union outside the slice (incomplete, a const, volatile member)", rules)
      == "aggregates")
# string-init (#226) and const (#222) landed and are retired: nothing the
# intake emits maps to them.
check("unblockers.toml: string-init and const are retired",
      "string-init" not in ubs and "const" not in ubs and all(r_["unblocker"] not in ("string-init", "const")
                                                           for r_ in rules))
# strings (string literals as expressions, then their addresses in static
# initialisers) landed and is retired: nothing the intake emits maps to it.
check("unblockers.toml: strings is retired",
      "strings" not in ubs and all(r_["unblocker"] != "strings" for r_ in rules))
check("classify: a literal's object clashing with an assembler name (slice.string) is names",
      gen.classify("slice.string", "a string literal object clashes with a name or another literal of the unit, "
                   "is empty, has code units the compiler does not emit, is not named `.str.owner.N`, or has "
                   "`2 ^ 32` code units or more", rules) == "names")
check("classify: an object named as a literal ('.str.0', names.symbol) is names",
      gen.classify("names.symbol", "the symbol '.str.0' is not an identifier the slice takes", rules) == "names")
check("classify: a may_alias type (slice.may-alias, and slice.type of a may_alias cast target) is attributes",
      gen.classify("slice.may-alias", "'g' has a may_alias type, outside the slice", rules) == "attributes"
      and gen.classify("slice.may-alias", "the structure or union 'S' is defined with may_alias, outside the slice",
                       rules) == "attributes"
      and gen.classify("slice.type", "the type 'may_alias int' is outside the slice", rules) == "attributes")
check("classify: a pointer to a va_list object and the va_list entry check (slice.va-list-ptr, slice.va-list-entry) are varargs-defs",
      gen.classify("slice.va-list-ptr", "'p' has type 'struct __va_list_tag (*)[1]', a pointer to a 'va_list' object", rules) == "varargs-defs"
      and gen.classify("slice.va-list-entry", "entry 1 of the unit's structure and union table is shaped as the built-in 'va_list' structure",
                       rules) == "varargs-defs")
check("classify: an indirect call is fn-ptr",
      gen.classify("slice.expr", "only direct calls of a named function are in the slice", rules) == "fn-ptr")
check("classify: fn-ptr's refusals (F5, a member of a type outside the slice) are fn-ptr",
      ca_("slice.conv", "a pointer-to-integer conversion from 'pointer to a function type' to 'unsigned long', "
          "from a pointer to a function to an integer type (implementation-defined, C17 6.3.2.3p6), is outside "
          "the slice until fn-ptr F5") == ["fn-ptr"]
      and ca_("slice.type", "parameter 1 has type 'pointer to a function type', a pointer to a function type: its "
              "parameter 1 has type 'pointer to a function type', "
              "which holds a pointer to a function type outside the slice, where it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ["fn-ptr"]
      and ca_("slice.type", "parameter 1 has type 'pointer to a function type', a pointer to a function type: its "
              "parameter 1 has type 'pointer to a function type', which holds a pointer to a function type outside "
              "the slice") == ["fn-ptr"]
      and ca_("slice.type", "the lvalue conversion has type 'pointer to a function type', "
              "a pointer to a function type: it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ["fn-ptr"]
      and ca_("slice.type", "'&' has type 'pointer to pointer to a function type', which holds a pointer to a "
              "function type: the pointer it holds points to a variadic function type, outside the slice (a call "
              "through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ["fn-ptr"]
      and ca_("slice.type", "the function-to-pointer decay has type 'pointer to a function type', "
              "a pointer to a function type: it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ["fn-ptr"])
check("classify: the twin refusal (slice.fnptr-twin, fn-ptr F3b-ii) is fn-ptr's",
      ca_("slice.fnptr-twin", "an expression has type 'pointer to a function type', whose function type names "
          "'struct S' (defined at t.c:15:3), and the unit has another structure or union, 'struct S' (defined at "
          "t.c:12:1), of the same tag and kind or, untagged, of the same member names and bit-field "
          "widths: a type of another translation unit may be compatible with both (C17 6.2.7p1), and then a call "
          "through a pointer converted between function types naming the two may be defined in C17 where the "
          "semantics, which compares them as distinct types when this unit is the home of the function's "
          "definition, leaves it undefined; refused as a conservative test for that possible mismatch (decision "
          "72; docs/C-SEMANTICS.md, the home of an external definition)") == ["fn-ptr"])
check("classify: a prototyped definition's parameter differing in having a prototype (fn-ptr F3e's N2) is "
      "fn-ptr; another slice.function refusal stays functions",
      ca_("slice.function", "a parameter of the function 'g' is declared with a type whose function types differ "
          "in having a prototype from those of the function's type (compatible, C17 6.7.6.3p15, but with different "
          "slice types), outside the slice (fn-ptr F3e)") == ["fn-ptr"]
      and ca_("slice.function", "function 'f' has no prototype; the slice needs prototypes, except for functions the "
              "unit defines") == ["functions"])
check("classify: a definition whose type may differ from its composite type (Slice.checkRedeclShape, decision 72) "
      "is fn-ptr's",
      ca_("slice.function", "a parameter of the function 'f' is declared with a type whose nested function types differ "
          "in having a prototype from those of the function's composite type (C17 6.2.7p3): a call compatible with the "
          "type the function is defined with (6.5.2.2p9) may be incompatible with the composite of its other "
          "declarations, which the semantics checks it against; refused as a conservative test for that possible "
          "mismatch (decision 72, fn-ptr F3e)") == ["fn-ptr"]
      and ca_("slice.function", "the function 'f' returns a type holding a pointer to a function and has a declaration "
              "besides its definition: the type it is defined with may differ from its composite type in having a "
              "prototype at a nested function type (C17 6.2.7p3-p4), and a call compatible with the former (6.5.2.2p9) "
              "may be incompatible with the latter, which the semantics checks it against; refused as a conservative "
              "test for that possible mismatch (decision 72, fn-ptr F3e)") == ["fn-ptr"])
check("classify: an unprototyped indirect call refused only for its number of arguments is unclassified, as the "
      "bounds.params refusal of the same call is",
      ca_("slice.call", "a call without a prototype through a pointer to a function type that passes 23 arguments, "
          "more than the 22 a call passes (6 in registers, up to 16 on the stack), is outside the slice")
      == ["unclassified"])
check("classify: a conversion between a function pointer and an object pointer (J.5.7), and a memcpy "
      "operand so converted, are gnu-ext",
      ca_("slice.conv", "a pointer-to-pointer conversion from 'pointer to a function type' to 'pointer to void', "
          "between a pointer to a function and a pointer to an object or to void (C17 defines a cast of a null pointer "
          "alone, 6.3.2.3p4, 6.5.4; an implicit one violates a constraint whatever the value, of assignment, "
          "6.5.16.1p1, equality, 6.5.9p2, or a conditional's operands, 6.5.15p3; of any "
          "other value it is no C17 conversion, 6.3.2.3p1, p8, but a common extension, "
          "J.5.7, which GCC gives, and POSIX requires for 'void *'), is outside the slice") == ["gnu-ext"]
      and ca_("slice.conv", "a __builtin_memcpy operand converted from a pointer to a function to 'void *' (C17 "
              "defines a cast of a null pointer alone, 6.3.2.3p4, 6.5.4; the argument's implicit conversion violates "
              "a constraint whatever the value, 6.5.2.2p2, 6.5.16.1p1; of any other value it is no C17 "
              "conversion, 6.3.2.3p1, p8, but a common extension, J.5.7, which GCC and POSIX give) is outside the "
              "slice; to copy the pointer itself, pass its address ('&fp')") == ["gnu-ext"])
check("classify: a pointer to a qualified function type is gnu-ext alone",
      ca_("slice.type", "'p' in 'main' has type 'pointer to const a function type', a pointer to a function type: it "
          "points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type "
          "undefined)") == ["gnu-ext"])
# The messages below are lean-cc's own, captured from small C examples
# (fn-ptr F3a's sixth review): `(void *)0 == p`; `F a[2][2];` and
# `F (*pa)[2];` (since #778 admitted those, the messages of the incomplete
# `extern F a[][2];` and `F (*pa)[];`, which still give them;
# tests/intake/accept/fnptr-arrays2d.c is the fixed-array
# control); `int (* volatile p)() = 0;`; a call through `int (*q)()`;
# and `volatile F p` called.
check("classify: a qualified function type reached through a conversion between function pointer types or a "
      "structure member is gnu-ext alone, as the type itself is",
      ca_('slice.conv', "a conversion between different pointer types from 'pointer to a function type' to 'pointer to const a function type', between two pointers to function types, one of them a function type outside the slice (the target type: it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)), is outside the slice") == ["gnu-ext"] and
      ca_('slice.type', "the lvalue conversion has type 'pointer to const a function type', a pointer to a function type: it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)") == ["gnu-ext"])
check("classify: a qualified function type nested in a signature or a member is gnu-ext alone; beside a "
      "variadic reason, both are credited",
      ca_('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to const a function type', which holds a pointer to a function type outside the slice, where it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)") == ['gnu-ext'] and
      ca_('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its result has type 'pointer to const a function type', which holds a pointer to a function type outside the slice, where it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)") == ['gnu-ext'] and
      ca_('slice.type', "the global 'p' has type 'pointer to const a function type', a pointer to a function type: it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined); and it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ['fn-ptr', 'gnu-ext'] and
      ca_('slice.type', "the global 'p' has type 'pointer to const a function type', a pointer to a function type: it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined); and its parameter 1 has type 'pointer to a function type', which holds a pointer to a function type outside the slice, where it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ['fn-ptr', 'gnu-ext'] and
      ca_('slice.type', "the global 'p' has type 'pointer to const a function type', a pointer to a function type: it points to a qualified function type, outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)") == ['gnu-ext'])
check("classify (round 5): a conversion to or from a synthetic pointer type (no prototype, but listed parameters) is fn-ptr alone (F3e), a variadic one "
      "fn-ptr; 'v == f' for a 'void *' v is gnu-ext; a pointer to an array of function "
      "pointers in a structure is aggregates",
      ca_('slice.conv', "a conversion between different pointer types from 'pointer to a function type' to 'pointer to a function type', between two pointers to function types, one of them a function type outside the slice (the target type: it points to a function type without a prototype that lists parameter types (C17 6.7.6.3p14), outside the slice), is outside the slice") == ['fn-ptr'] and
      ca_('slice.conv', "a conversion between different pointer types from 'pointer to a function type' to 'pointer to a function type', between two pointers to function types, one of them a function type outside the slice (the source type: it points to a function type without a prototype that lists parameter types (C17 6.7.6.3p14), outside the slice), is outside the slice") == ['fn-ptr'] and
      ca_('slice.conv', "a conversion between different pointer types from 'pointer to a function type' to 'pointer to a function type', between two pointers to function types, one of them a function type outside the slice (the target type: it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)), is outside the slice") == ['fn-ptr'] and
      ca_('slice.conv', "a conversion between different pointer types from 'pointer to a function type' to 'pointer to void', between a pointer to a function and a pointer to an object or to void (no C17 conversion, 6.3.2.3p1, p8, but a common extension, J.5.7, which GCC gives, and POSIX requires for 'void *'), is outside the slice") == ['gnu-ext'] and
      ca_('slice.member', 'a member of a structure or union outside the slice (incomplete, empty, packed, with a flexible array member, an alignment above 16, a const, volatile, enumerated, explicitly aligned or misaligned member, a member holding a pointer to a function type outside the slice, a member holding a pointer to a function inside an object type outside the slice (such as a pointer to an array of them of unknown length), or such a structure or union inside) is outside the slice') == ['aggregates'] and
      ca_('slice.type', 'pointer arithmetic on a pointer to a structure or union outside the slice (incomplete, empty, packed, with a flexible array member, an alignment above 16, a const, volatile, enumerated, explicitly aligned or misaligned member, a member holding a pointer to a function type outside the slice, a member holding a pointer to a function inside an object type outside the slice (such as a pointer to an array of them of unknown length), or such a structure or union inside)') == ['aggregates'])
check("classify: an array of arrays of, or a pointer to an array of, function pointers whose function type is "
      "the slice's is aggregates, not fn-ptr; an unprototyped one (listing parameter types) keeps its other blockers",
      ca_("slice.type", "the global 'a' has type 'array of array of pointer to a function type', which holds a "
          "pointer to a function type: outside the slice, though its function type is the slice's") == ["aggregates"]
      and ca_("slice.type", "the global 'p' has type 'pointer to array of pointer to a function type', which "
              "holds a pointer to a function type: outside the slice, though its function type is the slice's") == ["aggregates"]
      and ca_("slice.type", "the local 'p' has type 'volatile pointer to a function type', a pointer to a "
              "function type: it points to a function type without a prototype that lists parameter types "
              "(C17 6.7.6.3p14), outside the slice") == ["fn-ptr", "volatile"])
check("classify: an unprototyped function pointer (listing parameter types) is fn-ptr alone (F3e); a fn-ptr "
      "whose function type is the slice's is not fn-ptr",
      ca_("slice.type", "the called pointer has type 'pointer to a function type (int) returning int', a pointer to a "
          "function type: it points to a function type without a prototype that lists parameter types "
          "(C17 6.7.6.3p14), outside the slice") == ["fn-ptr"]
      and "fn-ptr" not in ca_("slice.type", "the called pointer has type 'volatile pointer to a function type "
                              "(int) returning int', a pointer to a function type: outside the slice, though its "
                              "function type is the slice's"))
check("classify: '&*' of a call returning a function pointer (#908, c17-162) is fn-ptr's alone",
      ca_("slice.expr", "'&*' of an operand that may be a function call's result, a pointer to a function "
          "(a call, unconverted, as the operand, a comma's right operand or a conditional's arm, whether or not that arm is evaluated), is outside the slice until the "
          "semantics cancels '&*' before the dereference (C17 6.5.3.2p3: a call reaching its closing brace gives no "
          "value to dereference, defined when the value is discarded, 6.9.1p12; #908)") == ["fn-ptr"])
check("classify: a conversion between two function pointer types, one outside the slice, is fn-ptr's, not void-ptr's",
      ca_("slice.conv", "a conversion between different pointer types from 'pointer to a function type' to 'pointer "
          "to a function type', between two pointers to function types, one of them a function type outside the "
          "slice, is outside the slice") == ["fn-ptr"])
# Codex round 11 on #782, from the checker's own diagnostics: a signature
# whose only reason is an array's shape (an unknown length) is the
# aggregates entry's, not fn-ptr's, in a type and at a cast endpoint; with
# a variadic reason besides, fn-ptr is credited too.
_shape_ = ("its parameter 1 has type 'pointer to array of {}', an array, or a pointer to one, of a shape outside "
           "the slice (only arrays of fixed, positive lengths in every dimension)")
check("classify: a function-pointer signature refused only for an array's shape is aggregates' alone",
      ca_("slice.type", "the global 'p' has type 'pointer to a function type', a pointer to a function type: "
          + _shape_.format("pointer to a function type")) == ["aggregates"]
      and ca_("slice.type", "the global 'p' has type 'pointer to a function type', a pointer to a function type: "
              + _shape_.format("int")) == ["aggregates"]
      and ca_("slice.conv", "a conversion between different pointer types from 'pointer to a function type' to "
              "'pointer to a function type', between two pointers to function types, one of them a function type "
              "outside the slice (the target type: " + _shape_.format("int") + "), is outside the slice") == ["aggregates"]
      and ca_("slice.type", "the global 'p' has type 'pointer to a function type', a pointer to a function type: "
              + _shape_.format("int") + "; and its parameter 2 has type 'pointer to a function type', which holds a pointer to a function type outside the slice, where it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)") == ["fn-ptr", "aggregates"])
# Codex round 12 on #782, from the checker's own diagnostics: an array's
# shape or element type behind more pointers, in a result, in a nested
# signature and in a member is not fn-ptr's; with a variadic reason besides,
# fn-ptr is credited too; '&*' of a call returning an object pointer is
# refused with the function-pointer one (#908).
_r12_ = [
    ('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to pointer to array of int', an array, or a pointer to one, of a shape outside the slice (only arrays of fixed, positive lengths in every dimension)", ["aggregates"]),
    ('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to a function type', which holds a pointer to a function type outside the slice, where its parameter 1 has type 'pointer to array of int', an array, or a pointer to one, of a shape outside the slice (only arrays of fixed, positive lengths in every dimension)", ["aggregates"]),
    ('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its result has type 'pointer to a function type', which holds a pointer to a function type outside the slice, where its parameter 1 has type 'pointer to array of int', an array, or a pointer to one, of a shape outside the slice (only arrays of fixed, positive lengths in every dimension)", ["aggregates"]),
    ('slice.type', "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to array of int', an array, or a pointer to one, of a shape outside the slice (only arrays of fixed, positive lengths in every dimension)", ["aggregates"]),
    ('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to array of volatile int', an array, or a pointer to one, whose element type is outside the slice", ["volatile", "aggregates"]),
    ('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to array of int', an array, or a pointer to one, of a shape outside the slice (only arrays of fixed, positive lengths in every dimension); and its parameter 2 has type 'pointer to a function type', which holds a pointer to a function type outside the slice, where it points to a variadic function type, outside the slice (a call through a pointer to a variadic function is a later fn-ptr step's, not F3b's)", ["fn-ptr", "aggregates"]),
    ('slice.expr', "'&*' of an operand that may be a function call's result, a pointer (a call, unconverted, as the operand, a comma's right operand or a conditional's arm, whether or not that arm is evaluated), is outside the slice until the semantics cancels '&*' before the dereference (C17 6.5.3.2p3: a call reaching its closing brace gives no value to dereference, defined when the value is discarded, 6.9.1p12; #908)", ["fn-ptr"]),
]
check("classify: round 12's array-shape, element-type, nested, member and '&*' diagnostics credit their own owners",
      all(ca_(c_, m_) == e_ for c_, m_, e_ in _r12_))
# Codex round 13 on #782, from the checker's own diagnostics: a volatile
# pointer before an array is not an element's reason (the generic
# signature reason, with volatile beside it), and a member holding such a
# pointer credits the quoted leaf type's owners too (volatile, attributes;
# aggregates by the quoted-type rule's over-attribution, #814; not floats,
# whose `also` rule #1016 removed, float and double being in the slice).
_r13_ = [
    ('slice.type', "the global 'p' has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to volatile pointer to array of int', and the function's signature holds a type outside the slice", ['fn-ptr', 'volatile', 'aggregates']),
    ('slice.type', "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to volatile int', and the function's signature holds a type outside the slice", ['fn-ptr', 'volatile']),
    ('slice.type', "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to array of volatile int', an array, or a pointer to one, whose element type is outside the slice", ['volatile', 'aggregates']),
    ('slice.type', "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to array of double', an array, or a pointer to one, whose element type is outside the slice", ['aggregates']),
    ('slice.type', "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'double', and the function's signature holds a type outside the slice", ['fn-ptr']),
    ('slice.type', "the lvalue conversion has type 'pointer to a function type', a pointer to a function type: its parameter 1 has type 'pointer to aligned(16) int', and the function's signature holds a type outside the slice", ['fn-ptr', 'attributes']),
]
check("classify: round 13's qualified pointer before an array, and a member's quoted leaf types, credit their own owners",
      all(ca_(c_, m_) == e_ for c_, m_, e_ in _r13_))
# Codex round 4 on #782, from the checker's own diagnostics: a pointer to
# a function of the slice refused for a qualifier or an array of arrays is
# not fn-ptr's; independent signature blockers are all credited; an
# unprototyped member (listing parameter types) is fn-ptr's alone, as a
# free-standing one is (F3e).
_onlyty = ("outside the slice (only the integer types other than __int128, pointers to slice types and to "
           "structures and unions, structures and unions, and one-dimensional arrays of them, const or not, not "
           "volatile), though its function type is the slice's")
_unp = ("it points to a function type without a prototype that lists parameter types (C17 6.7.6.3p14), "
        "outside the slice")
check("classify: a function pointer refused for a qualifier or an array of arrays, its function type the slice's, "
      "is not fn-ptr's; independent signature blockers each count; an unprototyped member is fn-ptr's",
      ca_("slice.type", "the global '…' has type 'volatile pointer to a function type', " + _onlyty) == ["volatile"]
      and ca_("slice.type", "the global '…' has type 'array of array of pointer to a function type', " + _onlyty)
      == ["aggregates"]
      and ca_("slice.type", "the global '…' has type 'pointer to a function type', a pointer to a function type: its "
              "parameter 1 has type 'pointer to a function type', which holds a pointer to a function type outside the "
              "slice, where " + _unp + "; and its parameter 2 has type 'pointer to a function type', which "
              "holds a pointer to a function type outside the slice, where it points to a variadic function type, outside the slice") == ["fn-ptr"]
      and ca_("slice.type", "the global '…' has type 'pointer to a function type', a pointer to a function type: its "
              "parameter 1 has type 'pointer to a function type', which holds a pointer to a function type outside the "
              "slice, where " + _unp + "; and its parameter 2 has type 'pointer to const a function type', which "
              "holds a pointer to a function type outside the slice, where it points to a qualified function type, "
              "outside the slice (C17 6.7.3p9 leaves a qualified function type undefined)") == ["fn-ptr", "gnu-ext"]
      and ca_("slice.type", "the lvalue conversion has type 'pointer to a function type', a pointer to a function "
              "type: " + _unp) == ["fn-ptr"])
check("classify: va_arg, va_copy and the va_start/va_end placement and operand limits are varargs-defs",
      gen.classify("slice.expr", "va_arg is outside the slice", rules) == "varargs-defs"
      and gen.classify("slice.expr", "va_copy is outside the slice", rules) == "varargs-defs"
      and gen.classify("slice.expr", "a va_start, va_end or va_copy other than as an expression statement of its own is outside the slice", rules) == "varargs-defs"
      and gen.classify("slice.expr", "a va_start, va_end or va_copy whose operands are not automatic va_list objects of the function, neither const nor volatile, named directly, is outside the slice", rules) == "varargs-defs"
      and gen.classify("slice.va-arg-comp", "a va_arg of a type that names a structure or union (a pointer to one, say) is outside the slice", rules) == "varargs-defs"
      and gen.classify("slice.va-arg-list", "a va_arg whose operand is not an automatic va_list object of the function, named directly, used only as an operand of va_start, va_end, va_copy and va_arg, and copied by va_copy only from such objects, is outside the slice", rules) == "varargs-defs"
      and gen.classify("slice.va-list-init", "an automatic va_list object with an initialiser is outside the slice", rules) == "varargs-defs")
# A definition outside the ABI relation's domain (slice.abi,
# Slice.checkCovered) is abi-domain. varargs-defs PR 1a admits variadic
# definitions and drops the "is variadic" rule: a slice.abi refusal whose
# text says "is variadic" is abi-domain too, not varargs-defs.
check("classify: a slice.abi refusal saying 'is variadic' is abi-domain (the varargs-defs rule is gone)",
      gen.classify("slice.abi", "the function 'f' is variadic, and a variadic definition is outside the ABI "
                   "relation's domain, outside the slice", rules) == "abi-domain"
      and ca_("slice.abi", "the function 'f' is variadic, and a variadic definition is outside the ABI "
              "relation's domain, outside the slice") == ["abi-domain"])
check("classify: any other definition outside the ABI relation's domain (slice.abi) is abi-domain",
      gen.classify("slice.abi", "the function 'g' has a parameter or result outside the ABI relation's "
                   "domain (such as a va_list parameter), outside the slice", rules) == "abi-domain")
check("norm: identifiers masked, quoted types kept",
      gen.norm("a parameter of 'printf' has type 'pointer to const char'")
      == "a parameter of '…' has type 'pointer to const char'")
# A quoted C keyword is part of the message, not an identifier: two
# reasons that differ only in it stay apart.
check("norm: quoted C keywords kept, so 'return' and 'double' reasons stay apart",
      gen.norm("'return' with a value, in function 'f' returning void")
      == "'return' with a value, in function '…' returning void"
      and gen.norm("'x' has type 'double'") == "'…' has type 'double'"
      and gen.norm("'x' has type 'double'") != gen.norm("'x' has type 'float_t'"))

# The decision-72 refusals (#279) reach their own unblockers, with no
# earlier rule shadowing them: one message of each (slice.ptr-bytes is
# lifted, #440 PR 3).
d72_msgs = [
    ("slice.union-addr", "the address of a member of a union, or of a subobject of one, reached through a pointer, "
     "a call or another lvalue whose syntax does not name a declared object: the semantics cannot tell an access "
     "through it from one to the representation of the union's other members, where C17 has distinct objects "
     "(docs/C-SEMANTICS.md, decision 72)", "d72-unions"),
    ("slice.union-unseq", "an expression with a write, not at its root, through a union member, and member accesses selecting "
     "two distinct members of unions: the semantics takes two members with the same bytes for one object, "
     "where C17 has two, and the check does not tell whether the accesses overlap or are sequenced "
     "(docs/C-SEMANTICS.md, decision 72)", "d72-unions"),
    ("slice.union-unseq", "an expression with a member access to a union reached through a pointer, a call or a conversion "
     "rather than named from a variable (`p->i`, not `g.i` or `s.u.i`), a dereference, a write, not at its root, through a union member or a pointer, and a character, `_Bool` or one-byte enumerated access through a union member or a pointer: the "
     "semantics may take such a byte access for one to the representation of another member, where C17 has "
     "distinct objects, and the check does not tell whether the accesses overlap or are sequenced "
     "(docs/C-SEMANTICS.md, decision 72)", "d72-unions"),
    ("slice.builtin-rmw", "an expression with both __builtin_memcpy or an overflow builtin and a '++', '--' or "
     "compound assignment inside it: the semantics lets the builtin run between the read and the store of the "
     "read-modify-write, an outcome C17 excludes (docs/C-SEMANTICS.md, decision 72)", "d72-sequencing"),
    ("slice.call-order", "an expression with a call, and a write inside it with another access that may be to the "
     "same object (or, past the check's cap of 64 accesses or 64 writes at any merge of two summaries, a nested "
     "operator's own access included and the root's not, counted conservatively, any write inside it): the "
     "semantics treats the two as unsequenced even when the call's body orders them, where C17 does not "
     "(docs/C-SEMANTICS.md, decision 72)", "d72-sequencing"),
]
with open(os.path.join(ROOT, "VerifiedCCSpec", "Frontend", "Slice.lean"), encoding="utf-8") as f:
    slice_src_ = f.read()
def lean_code_(src_):
    # The source with its comments blanked, string literals kept.
    out_, i_, n_, depth_ = [], 0, len(src_), 0
    while i_ < n_:
        if depth_ == 0 and src_[i_] == '"':
            j_ = i_ + 1
            while j_ < n_ and src_[j_] != '"':
                j_ += 2 if src_[j_] == "\\" else 1
            out_.append(src_[i_:j_ + 1]); i_ = j_ + 1
        elif src_.startswith("/-", i_):
            depth_ += 1; out_.append("  "); i_ += 2
        elif depth_ > 0 and src_.startswith("-/", i_):
            depth_ -= 1; out_.append("  "); i_ += 2
        elif depth_ > 0:
            out_.append("\n" if src_[i_] == "\n" else " "); i_ += 1
        elif src_.startswith("--", i_):
            j_ = src_.find("\n", i_)
            j_ = n_ if j_ < 0 else j_
            out_.append(" " * (j_ - i_)); i_ = j_
        else:
            out_.append(src_[i_]); i_ += 1
    return "".join(out_)
slice_code_ = lean_code_(slice_src_)
LIT_ = r'"(?:[^"\\]|\\.)*"'
LITS_ = LIT_ + r'(?:\s*\+\+\s*' + LIT_ + r')*'
# A message expression: string literals joined by ++, optionally in
# parentheses; its value, or None for any other form.
def str_value_(expr_):
    e_ = expr_.strip()
    while e_.startswith("(") and e_.endswith(")"):
        e_ = e_[1:-1].strip()
    m_ = re.fullmatch(LITS_, e_)
    if not m_:
        return None
    return "".join(x_[1:-1] for x_ in re.findall(LIT_, e_))
IDENT_ = r"[A-Za-z_][A-Za-z0-9_'!?]*(?:\.[A-Za-z_][A-Za-z0-9_'!?]*)*"
def emitted_(code_, msg_):
    # The message is the argument of a `reject "code" loc` call: written
    # there (literals joined by ++, possibly parenthesised), or the String
    # definition the call names, whose whole right-hand side must be such
    # an expression.
    arg_re_ = (r'reject\s+"' + re.escape(code_) + r'"\s+(?:\([^()]*\)|' + IDENT_ + r')\s+'
               r'(\(\s*' + LITS_ + r'\s*\)|' + LITS_ + r'|' + IDENT_ + r'(?![A-Za-z0-9_\'!?.]))')
    for m_ in re.finditer(arg_re_, slice_code_):
        arg_ = m_.group(1)
        if arg_.lstrip("(").lstrip().startswith('"'):
            if str_value_(arg_) == msg_:
                return True
        else:
            d_ = re.search(r"(?m)^def\s+" + re.escape(arg_) + r"\s*:\s*String\s*:=(.*?)(?=^\S|\Z)",
                           slice_code_, re.S)
            if d_ and str_value_(d_.group(1)) == msg_:
                return True
    return False
check("lean_code_: comments blanked, strings with -- kept",
      lean_code_('a -- c\n/- b /- n -/ -/ "x -- y" z') .split() == ["a", '"x', "--", 'y"', "z"])
for code_, msg_, _ in d72_msgs:
    check(f"classify: the {code_} fixture ({msg_[:40]}...) is the message Slice.lean's reject of {code_} emits",
          emitted_(code_, msg_))
for code_, msg_, want_ in d72_msgs:
    got_ = gen.classify(code_, msg_, rules)
    check(f"classify: {code_} ({msg_[:40]}...) is {want_}" + ("" if got_ == want_ else f" (got {got_})"),
          got_ == want_)

# Every intake diagnostic code of this repository has a rule without a
# match (its catch-all), so each reason of ours is mapped explicitly (the
# intake's limits, bounds.* among them, to unclassified since #755 PR 3).
codes = set()
for d_ in ("VerifiedCCSpec", "VerifiedCC", "Driver"):
    for path in glob.glob(os.path.join(ROOT, d_, "**", "*.lean"), recursive=True):
        if "Tests" in os.path.basename(path):
            continue
        with open(path, encoding="utf-8") as f:
            text_ = f.read()
            codes |= set(re.findall(r'"((?:slice|bounds|names)\.[a-z0-9-]+)"', text_))
            codes |= set(re.findall(r'\[((?:slice|bounds|names)\.[a-z0-9-]+)\]', text_))
catch_all = {c for r in rules if not r["also"] and r["match"] is None and r["quoted"] is None and r["type"] is None
             for c in gen.rule_codes(r)}
uncovered = sorted(c for c in codes
                   if c not in catch_all and not any(p.endswith(".*") and c.startswith(p[:-1]) for p in catch_all))
check(f"unblockers.toml: a catch-all rule for each of the {len(codes)} intake codes"
      + (f" (missing: {', '.join(uncovered)})" if uncovered else ""), len(codes) > 20 and not uncovered)
check("unblockers.toml: a final '*' rule", gen.rule_codes(rules[-1]) == ("*",) and not rules[-1]["also"]
      and rules[-1]["match"] is None and rules[-1]["quoted"] is None and rules[-1]["type"] is None)
work = tempfile.mkdtemp(prefix="vcc-tracker-test-")
try:
    bad = os.path.join(work, "bad.toml")
    with open(bad, "w") as f:
        f.write('[[unblocker]]\nid = "unclassified"\ntitle = "u"\norder = 1\nprs = ["1"]\n')
    check("load_unblockers: a PR that is not a number is refused", raises(lambda: gen.load_unblockers(bad)))
    with open(bad, "w") as f:
        f.write('[[unblocker]]\nid = "unclassified"\ntitle = "u"\norder = 1\n'
                '[[rule]]\ncode = "*"\nunblocker = "nope"\n')
    check("load_unblockers: a rule naming an unknown unblocker is refused",
          raises(lambda: gen.load_unblockers(bad)))
    with open(bad, "w") as f:
        f.write('[[unblocker]]\nid = "unclassified"\ntitle = "u"\norder = 1\nplan = "x\\" onclick=\\"y"\n')
    check("load_unblockers: a plan anchor that is not a slug is refused",
          raises(lambda: gen.load_unblockers(bad)))

    # --- programs.toml -----------------------------------------------------
    progs = tomlsubset.load(os.path.join(ROOT, "scripts", "tracker", "programs.toml"))["program"]
    br = collect.load_bench_run()
    wnames = {w["name"] for w in br.WORKLOADS}
    names = [p["name"] for p in progs]
    check("programs.toml: names unique and valid",
          len(set(names)) == len(names) and all(gen.NAME.match(n) for n in names))
    check("programs.toml: kinds valid",
          all(p["kind"] in ("benchmark", "software", "classic") for p in progs))
    check("programs.toml: every bench/run.py workload is some program's",
          wnames == {b for p in progs for b in p.get("bench", []) + p.get("bench_sized", [])})
    check("programs.toml: every benchmark program's workloads share one build",
          all(len({br.build_id(w) for w in br.WORKLOADS if w["name"] in p["bench"]}) == 1
              for p in progs if "bench" in p))
    man = collect.parse_manifest(os.path.join(ROOT, "tests", "MANIFEST"))
    check("programs.toml: every record is in tests/MANIFEST",
          all(p.get("record", "repo") == "repo" or p["record"] in man for p in progs))
    check("programs.toml: this repository's sources exist",
          all(os.path.isfile(os.path.join(ROOT, p["root"], s))
              for p in progs if p.get("record") == "repo" for s in p["srcs"]))
    check("programs.toml: includes hello world", "hello" in names)
    # fib and hanoi are classics and bench/run.py workloads: built as the
    # workload is (its sources and defines), still run and checked as
    # classics, with this repository as their only root.
    wl_ = {w["name"]: w for w in br.WORKLOADS}
    cl_ = {p["name"]: collect.Program(p, br, "/c/bench") for p in progs if p["name"] in ("fib", "hanoi")}
    check("programs.toml: the classics fib and hanoi take their build from bench/run.py and are still run",
          set(cl_) == {"fib", "hanoi"}
          and all(cl_[n].spec["kind"] == "classic" and cl_[n].spec["bench"] == [n] and cl_[n].run and cl_[n].link
                  and cl_[n].srcs == [br.resolve(s) for s in wl_[n]["srcs"]] and cl_[n].defs == wl_[n]["defs"]
                  and cl_[n].record == "repo" and cl_[n].roots == [(collect.REPO, "")]
                  and not any(k in cl_[n].spec for k in ("srcs", "defs", "root", "record"))
                  for n in cl_)
          and cl_["fib"].defs == ["-DFIB_MAX=38"] and cl_["hanoi"].defs == ["-DDISCS=27"]
          and not wl_["fib"]["targets"] and not wl_["hanoi"]["targets"])
    # The classics' size knobs: an expression-valued override out of range
    # is rejected at compile time (the macro parenthesised at each use).
    with open(os.path.join(ROOT, "scripts", "tracker", "classics", "hanoi.c"), encoding="utf-8") as f:
        hanoi_ = f.read()
    check("classics: hanoi.c counts its moves in unsigned long long (2^40 - 1 fit on any C17 target)",
          "static unsigned long long moves;" in hanoi_ and "static unsigned long moves;" not in hanoi_)
    with open(os.path.join(ROOT, "scripts", "tracker", "classics", "fib.c"), encoding="utf-8") as f:
        fib_ = f.read()
    check("classics: fib.c computes and prints in long (fib(46) fits 32 bits; an int may have 16)",
          "static long fib(int n)" in fib_ and "print_ulong((unsigned long)fib(i))" in fib_
          and "static int fib(" not in fib_)
    for src_, knob, const in (("fib.c", "FIB_MAX", "fib_max"), ("hanoi.c", "DISCS", "discs")):
        with open(os.path.join(ROOT, "scripts", "tracker", "classics", src_), encoding="utf-8") as f:
            code_ = f.read()
        uses_ = [ln for ln in code_.split("#endif", 1)[1].splitlines()
                 if re.search(rf"\b{knob}\b(?!\s+must)", ln) and not ln.lstrip().startswith(("/*", "*"))]
        # Occurrences, not lines: two expansions on one line count twice.
        occ_ = sum(len(re.findall(rf"\b{knob}\b(?!\s+must)", ln)) for ln in uses_)
        check(f"classics: {src_} names {knob} once, as IN_RANGE's argument, for the constant its check and use share",
              len(uses_) == 1 and occ_ == 1 and uses_[0].startswith(f"enum {{ {const} = IN_RANGE({knob}, 0, "))
    if shutil.which("gcc"):
        def compiles(src, d):
            return subprocess.run(["gcc", "-std=gnu17", "-fsyntax-only", d, os.path.join(ROOT, src)],
                                  capture_output=True).returncode == 0
        def runs(src, d):
            """The standard output of SRC built by gcc with D, or None."""
            # Under $TMPDIR when it is set, so that a caller's cleanup of
            # it reaches a tree a hard kill leaves (#649); else /var/tmp.
            bd = tempfile.mkdtemp(prefix="vcc-tracker-classic-", dir=os.environ.get("TMPDIR") or "/var/tmp")
            try:
                exe = os.path.join(bd, "a.out")
                if subprocess.run(["gcc", "-std=gnu17", "-O1", d, os.path.join(ROOT, src), "-o", exe],
                                  capture_output=True).returncode != 0:
                    return None
                try:
                    r = subprocess.run([exe], capture_output=True, text=True, timeout=60)
                except OSError as e:
                    # A TMPDIR mounted noexec, say: a failure that names the cause.
                    check(f"classics: {src} built with {d} runs from its scratch directory ({e}; TMPDIR must allow execution)", False)
                    return None
                return r.stdout if r.returncode == 0 else None
            finally:
                shutil.rmtree(bd, ignore_errors=True)
        fibs_, x_, y_ = [], 0, 1
        for _ in range(31):
            fibs_.append(x_)
            x_, y_ = y_, x_ + y_
        hmoves_, hcheck_ = 0, 0

        def hanoi_ref(n, a, b, c):
            # The same recursion, in Python, with the checksum taken mod 2^64.
            global hmoves_, hcheck_
            if n:
                hanoi_ref(n - 1, a, c, b)
                hmoves_ += 1
                hcheck_ = (hcheck_ * 31 + a * 3 + b) % 2 ** 64
                hanoi_ref(n - 1, c, b, a)
        hanoi_ref(12, 0, 2, 1)
        check("classics: fib.c with FIB_MAX=30 prints fib(0) to fib(30), past the 16-bit range "
              "(fib(24) = 46368, fib(30) = 832040)",
              runs("scripts/tracker/classics/fib.c", "-DFIB_MAX=30") == "".join(f"{v}\n" for v in fibs_)
              and fibs_[24] == 46368 and fibs_[30] == 832040)
        # An override that differs at each expansion (__COUNTER__ is 0 at
        # its first) is expanded once: the value checked is the value run.
        hmoves_, hcheck_ = 0, 0
        hanoi_ref(1, 0, 2, 1)
        h1_ = f"{hmoves_} {hcheck_}\n"
        hmoves_, hcheck_ = 0, 0
        hanoi_ref(12, 0, 2, 1)
        check("classics: a __COUNTER__ override runs with the value its range check saw "
              "(fib.c: fib(0) only; hanoi.c: one disc)",
              runs("scripts/tracker/classics/fib.c", "-DFIB_MAX=__COUNTER__") == "0\n"
              and runs("scripts/tracker/classics/hanoi.c", "-DDISCS=(__COUNTER__ + 1)") == h1_
              and h1_ == "1 2\n")
        check("classics: hanoi.c reduces its checksum modulo 2^64 explicitly (unsigned long long may be wider)",
              "& 0xffffffffffffffffULL;" in hanoi_)
        check("classics: hanoi.c with DISCS=12 prints 4095 moves and the checksum (mod 2^64) a Python "
              "recursion computes",
              hmoves_ == 4095
              and runs("scripts/tracker/classics/hanoi.c", "-DDISCS=12") == f"{hmoves_} {hcheck_}\n")
        def strict(src, d):
            return subprocess.run(["gcc", "-std=c17", "-pedantic-errors", "-fsyntax-only"] + ([d] if d else [])
                                  + [os.path.join(ROOT, src)], capture_output=True).returncode == 0
        check("classics: the defaults and valid boundary overrides compile as strict C17 (-std=c17 -pedantic-errors)",
              all(strict("scripts/tracker/classics/fib.c", d) for d in (None, "-DFIB_MAX=0", "-DFIB_MAX=46",
                                                                        "-DFIB_MAX=38"))
              and all(strict("scripts/tracker/classics/hanoi.c", d) for d in (None, "-DDISCS=0", "-DDISCS=40",
                                                                            "-DDISCS=27")))
        check("classics: FIB_MAX and DISCS out of range (also as conditional expressions) are rejected",
              compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=38")
              and compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=0")
              and compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=46")
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=-1")
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=47")
              and compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=0")
              and compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=40")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=41")
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=0 ? 0 : 47")
              and compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=27")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=-1")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=0 ? 0 : -1")
              # Zero in C's unsigned int, nonzero in #if's uintmax_t (C17 6.10.1p4).
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=(0xffffffffU + 1U ? 36 : 47)")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=(0xffffffffU + 1U ? 26 : -1)")
              # Wider than int: GNU C may narrow the enumerator (to 0 here) rather than reject it.
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=((__int128)1 << 64)")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=((__int128)1 << 64)")
              # An override that differs at each expansion is expanded once (C17 6.10.3.1).
              and compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=__COUNTER__")
              # Unsigned overrides: the sentinel stays a signed int (C17 6.5.15p5).
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=47U")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=41U")
              and compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=46U")
              # A floating override: no integer bound (C17 6.5.10p2), not a truncated one.
              and not compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=1.75")
              and not compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=2.5")
              and compiles("scripts/tracker/classics/hanoi.c", "-DDISCS=(__COUNTER__ + 1)")
              and compiles("scripts/tracker/classics/fib.c", "-DFIB_MAX=(__LINE__ - __LINE__ + 46)"))
    # --- The only-blocker demos (docs/TRACKER.md, Unblockers) -----------------
    demo_dir_ = os.path.join(ROOT, "scripts", "tracker", "classics")
    rows_by_name_ = {p_["name"]: p_ for p_ in progs}
    for name_, (src_, wit_) in DEMOS.items():
        r_ = rows_by_name_.get(name_, {})
        lr_ = (True, True)
        check(f"demos: {name_} is a classic of {src_} alone, witness {wit_}, linked and run",
              {k_: v_ for k_, v_ in r_.items() if k_ not in ("title", "defs")}
              == dict(name=name_, kind="classic", record="repo", root="scripts/tracker/classics", srcs=[src_],
                      link=lr_[0], run=lr_[1], witness=wit_)
              and isinstance(r_.get("title"), str) and r_["title"].strip() != ""
              and all(isinstance(d_, str) and d_.startswith("-") for d_ in r_.get("defs", [])))
    # The rows that share a source: each demo's option exactly, and each
    # plain row built as it is (theorem-ast.py takes a record = "repo"
    # classic only without defs).
    for name_, defs_ in (("isqrt-fp", ["-fno-omit-frame-pointer"]), ("crc32-g3", ["-g3"]),
                         ("isqrt", None), ("crc32", None)):
        r_ = rows_by_name_.get(name_, {})
        plain_ = name_.split("-")[0]
        want_ = dict(name=name_, kind="classic", record="repo", root="scripts/tracker/classics",
                     srcs=[plain_ + ".c"], link=True, run=True)
        if name_ in br.CLASSIC_WORKLOADS:
            # A workload as it is (bench/run.py CLASSIC_WORKLOADS): the
            # same source, no defines.
            want_ = dict(name=name_, kind="classic", bench=[name_], run=True)
        if name_ in br.CLASSIC_SIZED:
            # A bench-sized build of the same source beside the row's own
            # (bench/run.py CLASSIC_SIZED; the row's build is unchanged).
            want_["bench_sized"] = [name_]
        if defs_ is not None:
            want_.update(defs=defs_, witness=DEMOS[name_][1])
        check(f"demos: {name_} builds {plain_}.c " + (f"with exactly {defs_}" if defs_ else "with no defs and no witness"),
              {k_: v_ for k_, v_ in r_.items() if k_ != "title"} == want_)
    check("demos: every row with a witness is one of the demos",
          sorted(n_ for n_, p_ in rows_by_name_.items() if "witness" in p_) == sorted(DEMOS))
    # trace, the former varargs-defs demo, stays a library row: compiled
    # alone, neither linked nor run, with no witness (vpoints.c is the demo).
    check("demos: trace is a library row of trace.c alone, not linked or run, with no witness",
          {k_: v_ for k_, v_ in rows_by_name_.get("trace", {}).items() if k_ != "title"}
          == dict(name="trace", kind="classic", record="repo", root="scripts/tracker/classics", srcs=["trace.c"],
                  link=False, run=False))
    for name_, (src_, wit_) in DEMOS.items():
        with open(os.path.join(demo_dir_, src_), encoding="utf-8") as f:
            head_m_ = re.match(r"\s*/\*(.*?)\*/", f.read(), re.S)
        check(f"demos: {src_}'s leading comment names its unblocker ({wit_})",
              head_m_ is not None and f"The {wit_} demo:" in head_m_.group(1))
    if shutil.which("gcc"):
        # scripts/tracker/procgroup.py's run_group, which collect.py runs a
        # generation step with too: SIGINT and SIGALRM are the interrupts
        # it takes in its wait (its default), and the checks below are its.
        # Its files are made under WORK, as before.
        def run_bounded(cmd, timeout, **kw):
            return procgroup.run_group(cmd, timeout, tmpdir=work, **kw)

        # The fixture's orphans are its own to reap. When the shell is
        # killed, its sleeps are reparented to the nearest subreaper, else
        # PID 1, and a PID 1 that never reaps (a container job's `tail -f
        # /dev/null` on the hosted runner) keeps them as zombies for good,
        # which killpg(PG, 0) still finds. While the fixture runs, this
        # process is a child subreaper (prctl PR_SET_CHILD_SUBREAPER,
        # Linux) with SIGCHLD at SIG_DFL, so on every host each member the
        # shell leaves is its child and stays one, a zombie once dead,
        # until it reaps it.
        prctl_, subreaper_ = procgroup.prctl, procgroup.subreaper

        def group_live_(pg):
            """Reap PG's members that are this process's dead children;
            whether one is still running. It asks only of this process's
            children, whose ids an unreaped child keeps allocated, so a
            recycled PG cannot answer."""
            while True:
                try:
                    pid, _ = os.waitpid(-pg, os.WNOHANG)
                except ChildProcessError:
                    return False
                if pid == 0:
                    return True

        def group_kill_(pg):
            """Kill and reap PG's members that are this process's children;
            whether none is left once 30 s of polling, and a last reap
            after it, are done. The running one group_live_ found keeps PG
            allocated until it is reaped, so the signal reaches PG and no
            other group."""
            if group_live_(pg):
                os.killpg(pg, signal.SIGKILL)
            deadline = time.monotonic() + 30
            while group_live_(pg):
                if time.monotonic() > deadline:
                    return False
                time.sleep(0.01)
            return True

        # Its group is killed on a timeout and on an interrupt alike: a
        # shell that leaves a sleep behind, stopped either way, leaves none,
        # and each way is the one that stopped it (TimeoutExpired, or the
        # SIGALRM handler's own KeyboardInterrupt; a normal return fails).
        # The shell lets go of the captured output first (no sleep keeps
        # run_bounded's output files open), turns job control off (bash as
        # sh with an exported SHELLOPTS=monitor would put each sleep in a
        # group of its own), forks both sleeps, and only then writes its
        # pid (its group's id) to the pid file made here, readable, given
        # as $1 (not spliced into the script); `>|` writes it under an
        # inherited noclobber. SIGINT is blocked for the whole fixture (the
        # interrupt case is a SIGALRM, unblocked even if inherited blocked),
        # so a Ctrl-C waits until it has reaped and restored.
        def group_ok_(how):
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, [])
            try:
                signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT})
                signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGALRM})
                return group_ok_masked_(how)
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)

        def group_ok_masked_(how):
            pidf = os.path.join(work, "run-bounded.pid")
            with contextlib.suppress(FileNotFoundError):
                os.unlink(pidf)
            fd = os.open(pidf, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            try:
                os.fchmod(fd, 0o600)
            finally:
                os.close(fd)
            # Ready (its pid written) only once both members exist; in the
            # interrupt mode it then sends this process the alarm itself.
            cmd = ["sh", "-c", 'exec >/dev/null 2>&1; set +m; sleep 77 & sleep 77 & '
                               'echo $$ >| "$1" || exit 1; if [ "$2" = interrupt ]; then kill -ALRM "$PPID"; fi; wait',
                   "sh", pidf, how]
            mine = KeyboardInterrupt("group check")

            def interrupt(*_):
                raise mine
            was_subreaper = subreaper_()
            old_chld = signal.getsignal(signal.SIGCHLD)
            pg = None
            cleaned = True
            raised = None
            try:
                signal.signal(signal.SIGCHLD, signal.SIG_DFL)
                prctl_(36, 1)  # PR_SET_CHILD_SUBREAPER
                old_h = signal.signal(signal.SIGALRM, interrupt)
                try:
                    run_bounded(cmd, 1 if how == "timeout" else 30)
                except (subprocess.TimeoutExpired, KeyboardInterrupt) as e:
                    if isinstance(e, KeyboardInterrupt) and e is not mine:
                        raise
                    raised = e
                finally:
                    signal.signal(signal.SIGALRM, old_h)
                # A marker not written (the shell stopped before it was
                # ready) is a failed check, not a crash.
                with contextlib.suppress(ValueError), open(pidf) as f:
                    pg = int(f.read())
                if pg is None:
                    return False
                left = True
                for i in range(51):
                    if not group_live_(pg):
                        left = False
                        break
                    if i < 50:
                        time.sleep(0.1)
            finally:
                try:
                    if pg is None:
                        with contextlib.suppress(OSError, ValueError), open(pidf) as f:
                            pg = int(f.read())
                    if pg is not None:
                        cleaned = group_kill_(pg)
                finally:
                    try:
                        prctl_(36, was_subreaper)
                    finally:
                        signal.signal(signal.SIGCHLD, old_chld)
            stopped = (isinstance(raised, subprocess.TimeoutExpired) if how == "timeout"
                       else raised is mine)
            return stopped and not left and cleaned
        check("demos: run_bounded kills the whole process group on a timeout (TimeoutExpired)",
              group_ok_("timeout"))
        check("demos: run_bounded kills the whole process group on an interrupt (the handler's own exception)",
              group_ok_("interrupt"))

        # Opens descriptor FD as it is: (whether it was open, a copy of it,
        # its inheritable flag), for restore_fd_.
        def save_fd_(fd):
            try:
                return True, os.dup(fd), os.get_inheritable(fd)
            except OSError as e:
                if e.errno != errno.EBADF:
                    raise
                return False, None, False

        def restore_fd_(fd, saved):
            was_open, copy, inheritable = saved
            if was_open:
                try:
                    os.dup2(copy, fd, inheritable=inheritable)
                finally:
                    os.close(copy)
            else:
                with contextlib.suppress(OSError):
                    os.close(fd)

        # An interrupt goes on as the very exception its handler raised,
        # run in the wait (its frame) and with the leader still waitable
        # when its group is killed (SIGKILL). The leader sends the SIGALRM
        # itself and exits, and the handler waits (at most 10 s) until it
        # has exited, unreaped, then raises; and the leader may exit before
        # the wait first looks at it (EXIT_FIRST: it exits, then the alarm
        # is taken with it already done). On main, Popen.communicate()'s
        # own wait after a KeyboardInterrupt reaped the leader, and killpg
        # raised ProcessLookupError in the interrupt's place.
        def interrupt_kept_(exit_first):
            mine = KeyboardInterrupt("run_bounded test")
            pidf = os.path.join(work, "rb-leader.pid")
            with contextlib.suppress(FileNotFoundError):
                os.unlink(pidf)
            framed = []

            def interrupt(_signum, frame):
                framed.append(frame.f_code.co_name in ("wait_leader", "drain"))
                with open(pidf) as f:
                    pid = int(f.read())
                until = time.monotonic() + 10
                while os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is None:
                    if time.monotonic() > until:
                        break
                    time.sleep(0.01)
                raise mine
            at_kill = []
            real_killpg = os.killpg

            def killpg(pg, sig):
                try:
                    at_kill.append((sig, os.waitid(os.P_PID, pg, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None))
                except ChildProcessError:
                    at_kill.append((sig, False))
                return real_killpg(pg, sig)
            real_waitid = os.waitid
            first = [exit_first]

            def waitid(*a):
                # EXIT_FIRST: the wait's first look comes only once the
                # leader has exited (as a slow parent would make it).
                if first[0] and a[0] == os.P_PID and a[2] & os.WNOWAIT:
                    first[0] = False
                    until = time.monotonic() + 10
                    while (real_waitid(a[0], a[1], os.WEXITED | os.WNOHANG | os.WNOWAIT) is None
                           and time.monotonic() < until):
                        time.sleep(0.01)
                return real_waitid(*a)
            old_h = signal.signal(signal.SIGALRM, interrupt)
            os.killpg, os.waitid = killpg, waitid
            try:
                run_bounded(["sh", "-c", 'echo $$ >| "$1"; kill -ALRM $PPID; exit 0', "sh", pidf], 30)
            except KeyboardInterrupt as e:
                if e is not mine:
                    raise
                return e.__context__ is None and framed == [True] and at_kill == [(signal.SIGKILL, True)]
            except Exception:
                return False
            finally:
                os.killpg, os.waitid = real_killpg, real_waitid
                signal.signal(signal.SIGALRM, old_h)
            return False
        check("demos: run_bounded: an interrupt goes on as raised, from the wait, the exited leader unreaped "
              "when its group is killed; also when the leader exits before the wait first looks",
              interrupt_kept_(False) and interrupt_kept_(True))

        # A handler that returns, and an ignored signal, let the wait go on:
        # the call returns as usual, the handler having run once.
        def handler_returns_():
            ran = []
            old_h = signal.signal(signal.SIGALRM, lambda *_: ran.append(1))
            try:
                r = run_bounded(["sh", "-c", "kill -ALRM $PPID || exit 9; sleep 0.2; exit 4"], 30)
                signal.signal(signal.SIGALRM, signal.SIG_IGN)
                r2 = run_bounded(["sh", "-c", "kill -ALRM $PPID || exit 9; sleep 0.2; exit 5"], 30)
            finally:
                signal.signal(signal.SIGALRM, old_h)
            return (r.returncode, ran, r2.returncode) == (4, [1], 5)
        check("demos: run_bounded: a handler that returns, or an ignored signal, lets the wait go on",
              handler_returns_())

        # An interrupt the caller has blocked is left to it: a SIGINT the
        # leader sends stays pending, and the call returns as usual. The
        # child gets the caller's mask: SIGUSR1, blocked by the caller,
        # is blocked in it; SIGALRM, blocked here for the wait, is not.
        def blocked_kept_():
            old = signal.pthread_sigmask(signal.SIG_BLOCK, [])
            try:
                signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGUSR1})
                r = run_bounded(["sh", "-c", "kill -INT $PPID || exit 9; exit 0"], 30)
                kept = signal.SIGINT in signal.sigpending()
                signal.sigtimedwait({signal.SIGINT}, 0)
                g = run_bounded(["grep", "^SigBlk:", "/proc/self/status"], 30)
                m_ = re.match(rb"SigBlk:\s*([0-9a-f]+)\n\Z", g.stdout)
                blk = int(m_.group(1), 16) if m_ else 0
                return (r.returncode == 0 and kept and m_ is not None
                        and blk & (1 << (signal.SIGUSR1 - 1)) and not blk & (1 << (signal.SIGALRM - 1)))
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK, old)
        check("demos: run_bounded: an interrupt the caller has blocked stays pending; the child gets the "
              "caller's mask", blocked_kept_())

        # A SIGINT the caller has not blocked, at Python's default handler
        # (set here, as a suite started in the background may have it
        # ignored), is taken in the wait and goes on as KeyboardInterrupt,
        # the group killed (the leader's 30 s sleep does not run out).
        def sigint_taken_():
            old_h = signal.signal(signal.SIGINT, signal.default_int_handler)
            old = signal.pthread_sigmask(signal.SIG_UNBLOCK, {signal.SIGINT})
            t0 = time.monotonic()
            try:
                run_bounded(["sh", "-c", "kill -INT $PPID || exit 9; exec sleep 30"], 60)
            except KeyboardInterrupt:
                return time.monotonic() - t0 < 20
            finally:
                signal.pthread_sigmask(signal.SIG_SETMASK, old)
                signal.signal(signal.SIGINT, old_h)
            return False
        check("demos: run_bounded: an unblocked SIGINT goes on as KeyboardInterrupt, the group killed",
              sigint_taken_())

        # Its result is subprocess.run's: the exit status under an
        # inherited ignored SIGCHLD, which stays ignored in the child and
        # is restored after; text with its line ends made \n on both
        # streams; input=None an empty stdin and an omitted one this
        # process's; TimeoutExpired with the bytes captured on both
        # streams (None for nothing); and a bound that is not an int or a
        # float, finite and nonnegative, refused before anything starts.
        def results_():
            res = []
            old = signal.signal(signal.SIGCHLD, signal.SIG_IGN)
            try:
                r = run_bounded(["sh", "-c", "exit 3"], 30)
                g = run_bounded(["grep", "^SigIgn:", "/proc/self/status"], 30)
                res.append(signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN)
            finally:
                signal.signal(signal.SIGCHLD, old)
            m_ = re.match(rb"SigIgn:\s*([0-9a-f]+)\n\Z", g.stdout)
            res.append(r.returncode == 3 and g.returncode == 0 and m_ is not None
                       and int(m_.group(1), 16) & (1 << (signal.SIGCHLD - 1)) != 0)
            t = run_bounded(["sh", "-c", "printf 'a\\r\\nb\\r'; printf 'c\\r\\n' >&2"], 30, text=True)
            res.append((t.stdout, t.stderr) == ("a\nb\n", "c\n"))
            saved = save_fd_(0)
            try:
                with tempfile.TemporaryFile(dir=work) as f:
                    f.write(b"inherited")
                    f.seek(0)
                    os.dup2(f.fileno(), 0)
                    os.set_inheritable(0, True)
                    r0 = run_bounded(["cat"], 30, input=None)
                    r1 = run_bounded(["cat"], 30)
            finally:
                restore_fd_(0, saved)
            res.append((r0.returncode, r0.stdout, r1.returncode, r1.stdout) == (0, b"", 0, b"inherited"))
            for cmd_, bound_, want_ in ((["sh", "-c", "printf 'X\\r\\n'; printf E >&2; exec sleep 77"], 2,
                                         (b"X\r\n", b"E")),
                                        (["sleep", "77"], 0.2, (None, None))):
                try:
                    run_bounded(cmd_, bound_, text=True)
                    res.append(False)
                except subprocess.TimeoutExpired as e:
                    res.append((e.cmd, e.timeout, e.stdout, e.stderr) == (cmd_, bound_) + want_)
            res.append(run_bounded(["true"], 1e10).returncode == 0
                       and run_bounded(["true"], None).returncode == 0)
            started = []
            real_popen = subprocess.Popen

            def popen(*a, **k):
                started.append(a)
                return real_popen(*a, **k)
            subprocess.Popen = popen
            try:
                for bad in (float("nan"), float("inf"), -1, 10 ** 400, "1", b"1", True):
                    try:
                        run_bounded(["true"], bad)
                        res.append(False)
                    except ValueError:
                        res.append(not started)
            finally:
                subprocess.Popen = real_popen
            return res == [True] * 14
        check("demos: run_bounded: the exit status and SIGCHLD under an ignored SIGCHLD, text line ends, "
              "input=None and omitted, TimeoutExpired's captures, and a bad bound refused before the launch",
              results_())

        # Refused before the launch: KEEP with TEXT (a suffix may split a
        # character), a bad KEEP, and in TAKEN SIGCHLD, a signal that cannot
        # be blocked, or a terminal stop at SIG_DFL. A taken signal whose
        # default leaves a process running (SIGWINCH, SIGURG, SIGCONT) does
        # not end the wait or kill the group. KEEP keeps each stream's last
        # KEEP bytes, also in TimeoutExpired; subprocess.DEVNULL gives
        # /dev/null as stdin.
        def refusals_():
            res = []
            started = []
            real_popen = subprocess.Popen

            def popen(*a, **k):
                started.append(a)
                return real_popen(*a, **k)
            subprocess.Popen = popen
            old_tstp = signal.signal(signal.SIGTSTP, signal.SIG_DFL)
            try:
                for kw in (dict(text=True, keep=1), dict(keep=-1), dict(keep=True), dict(keep=1.5),
                           dict(taken={signal.SIGCHLD, signal.SIGINT}), dict(taken={signal.SIGKILL}),
                           dict(taken={signal.SIGSTOP}), dict(taken={signal.SIGTSTP})):
                    try:
                        run_bounded(["true"], 1, **kw)
                        res.append(False)
                    except ValueError:
                        res.append(not started)
            finally:
                signal.signal(signal.SIGTSTP, old_tstp)
                subprocess.Popen = real_popen
            for sig in (signal.SIGWINCH, signal.SIGURG, signal.SIGCONT):
                old_h = signal.signal(sig, signal.SIG_DFL)
                old_m = signal.pthread_sigmask(signal.SIG_UNBLOCK, {sig})
                try:
                    r = run_bounded(["sh", "-c", 'kill -s "$1" "$PPID" || exit 1; sleep 0.3; echo done',
                                     "sh", sig.name[3:]], 30, taken={sig})
                    res.append(r.returncode == 0 and r.stdout == b"done\n")
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK, old_m)
                    signal.signal(sig, old_h)
            two = ["sh", "-c", "printf abcdef; printf ghijkl >&2"]
            r0, r3, r99 = (run_bounded(two, 30, keep=k) for k in (0, 3, 99))
            res.append((r0.stdout, r0.stderr, r3.stdout, r3.stderr, r99.stdout, r99.stderr)
                       == (b"", b"", b"def", b"jkl", b"abcdef", b"ghijkl"))
            try:
                run_bounded(["sh", "-c", "printf abcdef; printf ghijkl >&2; exec sleep 30"], 0.5, keep=3)
                res.append(False)
            except subprocess.TimeoutExpired as e:
                res.append((e.stdout, e.stderr) == (b"def", b"jkl"))
            r = run_bounded(["sh", "-c", "readlink /proc/self/fd/0"], 30, input=subprocess.DEVNULL)
            res.append(r.stdout == b"/dev/null\n")
            return res == [True] * 14
        check("demos: run_bounded: keep with text, a bad keep, and a taken SIGCHLD, SIGKILL, SIGSTOP or default SIGTSTP "
              "are refused before the launch; a taken signal whose default leaves a process running lets the wait "
              "go on; keep's tails, also on a timeout; DEVNULL as stdin", refusals_())

        # The child is in a session of its own, does not get an inheritable
        # descriptor of this process's, and gets its input and both
        # outputs with this process's stdout or stderr closed (the files
        # may take fd 1 or 2).
        def child_fds_():
            res = []
            r = run_bounded(["sh", "-c", "exec cat /proc/self/stat"], 30)
            m_ = re.match(rb"(\d+) \(.*\) \S+ -?\d+ -?\d+ (-?\d+) ", r.stdout, re.S)
            res.append(r.returncode == 0 and m_ is not None and m_.group(1) == m_.group(2))
            saved9 = save_fd_(9)
            rd = wr = None
            try:
                rd, wr = os.pipe()
                os.dup2(rd, 9)
                os.set_inheritable(9, True)
                r = run_bounded(["sh", "-c", "if true <&9; then echo open; else echo closed; fi 2>/dev/null"], 30)
                res.append(os.get_inheritable(9) and r.stdout == b"closed\n")
            finally:
                for fd in (rd, wr):
                    if fd is not None and fd != 9:
                        os.close(fd)
                restore_fd_(9, saved9)
            for fd in (1, 2):
                if fd == 1 and sys.stdout is not None:
                    with contextlib.suppress(OSError, ValueError):
                        sys.stdout.flush()
                saved = save_fd_(fd)
                try:
                    with contextlib.suppress(OSError):
                        os.close(fd)
                    r = run_bounded(["sh", "-c", "cat; printf E >&2"], 30, input=b"hello")
                finally:
                    restore_fd_(fd, saved)
                res.append((r.returncode, r.stdout, r.stderr) == (0, b"hello", b"E"))
            return res == [True] * 4
        check("demos: run_bounded: the child is a session leader, gets no inheritable descriptor, and gets "
              "its input and outputs with fd 1 or 2 closed", child_fds_())

        # A leader that exits while a child of its own keeps the output
        # open is done at once, its output captured, and run_bounded kills
        # that child with the group and reaps it itself (it adopts it, as
        # a subreaper; this process is not one before or after): it is
        # seen reaped there with a SIGKILL status. SIGINT is blocked
        # meanwhile. (A run_bounded that left the child would leave it to
        # PID 1, as main's did.)
        def held_output_():
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, [])
            old_chld = signal.getsignal(signal.SIGCHLD)
            reaped = {}
            real_waitpid = os.waitpid

            def waitpid(pid, options):
                got = real_waitpid(pid, options)
                if got[0]:
                    reaped[got[0]] = got[1]
                return got
            try:
                signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT})
                signal.signal(signal.SIGCHLD, signal.SIG_DFL)
                if subreaper_():
                    return False
                os.waitpid = waitpid
                t0 = time.monotonic()
                try:
                    r = run_bounded(["sh", "-c", "set +m; sleep 77 & echo $!; exit 0"], 30)
                finally:
                    os.waitpid = real_waitpid
                quick = time.monotonic() - t0 < 10
                st = reaped.get(int(r.stdout))
                return (quick and r.returncode == 0 and subreaper_() == 0 and st is not None
                        and os.WIFSIGNALED(st) and os.WTERMSIG(st) == signal.SIGKILL)
            except (ValueError, subprocess.TimeoutExpired):
                return False
            finally:
                signal.signal(signal.SIGCHLD, old_chld)
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
        check("demos: run_bounded: a leader done while its child holds the output returns at once; "
              "the child is killed and reaped by run_bounded", held_output_())

        strict_bad_ = []
        # A classic the intake now takes (ptrdiff, #706; rgb, #755; words, #755 PR 2; records, #755 PR 3; rpn, fn-ptr F3a; qsort, fn-ptr F3b-i; visit, fn-ptr F3b-ii; mandel, #692's S3b; gcdkr, the functions unblocker's PR B; powkr, its definitions at any linkage; dsum, #869; dnorm, #870; revcast, #808; digits, d72-sequencing S1; endian, d72-unions U2; dprint, #868; bytes, #361 P1; membyte, the slice.pun read lift) keeps its strict check.
        for n_, s_ in [(n_, s_) for n_, (s_, _) in DEMOS.items()] + [("ptrdiff", "ptrdiff.c"), ("rgb", "rgb.c"), ("words", "words.c"), ("records", "records.c"), ("rpn", "rpn.c"), ("qsort", "qsort.c"), ("visit", "visit.c"), ("mandel", "mandel.c"), ("gcdkr", "gcdkr.c"), ("powkr", "powkr.c"), ("dsum", "dsum.c"), ("dnorm", "dnorm.c"), ("revcast", "revcast.c"), ("digits", "digits.c"), ("endian", "endian.c"), ("dprint", "dprint.c"), ("bytes", "bytes.c"), ("bytetype", "bytetype.c"), ("tentative", "tentative.c"), ("membyte", "membyte.c"), ("wordbytes", "wordbytes.c")]:
            if n_ in NOT_STRICT:
                continue
            try:
                if run_bounded(["gcc", "-std=c17", "-pedantic-errors", "-fsyntax-only",
                                os.path.join(demo_dir_, s_)], 60).returncode != 0:
                    strict_bad_.append(f"{s_}: rejected")
            except subprocess.TimeoutExpired:
                strict_bad_.append(f"{s_}: the strict check timed out")
        check("demos: the demos but those of GNU C constructs, and the ptrdiff, rgb, words, records, mandel, gcdkr, powkr, dsum, dnorm, revcast, digits, endian, dprint, bytes and wordbytes classics, pass GCC's strict C17 syntax check (-std=c17 -pedantic-errors)"
              + (f": {strict_bad_}" if strict_bad_ else ""), not strict_bad_)

        # The outputs, byte for byte, from Python references.
        def collatz_ref():
            def steps(n):
                k = 0
                while n != 1:
                    n = n // 2 if n % 2 == 0 else 3 * n + 1
                    k += 1
                return k
            # Records among the starts above 1 (the header's rule): the
            # first must beat start 1's own count.
            out, best, best_k = [], 1, steps(1)
            for n in range(2, 100000):
                k = steps(n)
                if k > best_k:
                    best, best_k = n, k
                    out.append(f"{n:6d} {k:4d}\n")
            return "".join(out) + f"longest below 100000: {best} ({best_k} steps)\n"

        def fizzbuzz_ref():
            return "".join(("FizzBuzz" if i % 15 == 0 else "Fizz" if i % 3 == 0 else "Buzz" if i % 5 == 0
                            else str(i)) + "\n" for i in range(1, 101))

        def roman_ref():
            table = [(1000, "M"), (900, "CM"), (500, "D"), (400, "CD"), (100, "C"), (90, "XC"), (50, "L"),
                     (40, "XL"), (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I")]
            out, total = [], 0
            for n in range(1, 4000):
                m, r = n, ""
                for v, sym in table:
                    while m >= v:
                        r, m = r + sym, m - v
                for c in r:
                    total = (total * 31 + ord(c)) % 2 ** 32
                if n <= 50 or n % 500 == 0 or n == 3999:
                    out.append(r + "\n")
            return "".join(out) + f"{total}\n"

        def listsort_ref():
            seed, keys = 12345, []
            for _ in range(20000):
                seed = (seed * 1664525 + 1013904223) % 2 ** 32
                keys.append(seed >> 8)
            keys.sort()
            total = 0
            for k in keys:
                total = (total * 31 + k) % 2 ** 32
            return "".join(f"{k}\n" for k in keys[:10]) + f"20000 {total} y\n"

        def mandel_ref():
            # Python's floats are binary64, each operation rounded to nearest:
            # the dialect mandel.c's header assumes.
            shades, rows = " .:-=+*%#@", []
            for y in range(32):
                ci = -1.2 + 2.4 * y / 31
                row = ""
                for x in range(78):
                    cr = -2.1 + 2.7 * x / 77
                    zr = zi = 0.0
                    k = 0
                    while k < 200:
                        zr2, zi2 = zr * zr, zi * zi
                        if zr2 + zi2 > 4.0:
                            break
                        zi = 2.0 * zr * zi + ci
                        zr = zr2 - zi2 + cr
                        k += 1
                    row += shades[9 if k >= 200 else k * 9 // 200]
                rows.append(row + "\n")
            return "".join(rows)

        def ticks_ref():
            x, total = 7, 0
            for _ in range(64):
                x = (x * 75 + 74) % 65537
                total = (total * 33 + x % 256) % 2 ** 32
            return f"{total:08x}\n"

        def vfilter_ref():
            prime = [False, False] + [True] * 9998
            for i in range(2, 100):
                if prime[i]:
                    for j in range(i * i, 10000, i):
                        prime[j] = False
            out, kept, total = [], 0, 0
            for i in range(10000):
                if prime[i] and sum(map(int, str(i))) % 2 == 1:
                    kept += 1
                    total += i
                    if kept % 100 == 0:
                        out.append(f"{i}\n")
            return "".join(out) + f"{kept} {total}\n"

        refs_ = dict(collatz=collatz_ref, fizzbuzz=fizzbuzz_ref, roman=roman_ref, listsort=listsort_ref,
                     mandel=mandel_ref, ticks=ticks_ref, vfilter=vfilter_ref)
        compilers_ = [("gcc", lv_) for lv_ in ("-O0", "-O1", "-O2", "-O3", "-Os")]
        if shutil.which("clang"):
            compilers_ += [("clang", lv_) for lv_ in ("-O0", "-O1", "-O2", "-O3", "-Os")]

        def demo_run(src, cc, lv, defs=(), link=True):
            """(stdout bytes, exit status, what failed) of SRC built by CC at LV
            with DEFS (its row's), compiled alone (-c) unless LINK."""
            bd = tempfile.mkdtemp(prefix="vcc-tracker-demo-", dir=work)
            try:
                exe = os.path.join(bd, "a.out")
                try:
                    b = run_bounded([cc, "-std=gnu17", lv, *defs, *([] if link else ["-c"]),
                                     os.path.join(demo_dir_, src), "-o", exe], 300, text=True)
                except subprocess.TimeoutExpired:
                    return None, None, f"{cc} {lv}: the compile timed out"
                if b.returncode != 0:
                    return None, None, f"{cc} {lv}: {b.stderr.strip()[:200]}"
                if not link:
                    return b"", 0, ""
                try:
                    r = run_bounded([exe], 60)
                except subprocess.TimeoutExpired:
                    return None, None, f"{cc} {lv}: the run timed out"
                return r.stdout, r.returncode, (f"{cc} {lv}: exit {r.returncode}" if r.returncode else "")
            finally:
                shutil.rmtree(bd, ignore_errors=True)
        # The references: the Python ones above, else the demo's
        # classics/NAME.expected (written from gcc's run, and checked here
        # against gcc's and clang's at every level); a library unit (not
        # linked) has none, and is only compiled.
        def expected_(name):
            if name in refs_:
                return refs_[name]().encode("ascii")
            path_ = os.path.join(demo_dir_, name + ".expected")
            if not os.path.exists(path_):
                return None
            with open(path_, "rb") as f:
                return f.read()
        for name_ in list(DEMOS) + ["roman", "listsort", "cells", "arena", "collatz", "times", "lcg", "fizzbuzz", "ptrdiff", "rgb", "words", "records", "rpn", "qsort", "visit", "gcdkr", "powkr", "dsum", "dnorm", "mandel", "revcast", "digits", "endian", "dprint", "bytes", "isqrt", "crc32", "bytetype", "tentative",
                                      "trace-va", "trace", "ticks", "vsum", "vcopy", "membyte", "wordbytes", "lights", "levels"]:
            row_ = rows_by_name_.get(name_, {})
            src_ = (row_.get("srcs") or [name_ + ".c"])[0]
            # (A row with bench is always linked.)
            link_ = row_.get("link", False) is True or bool(row_.get("bench"))
            want_ = expected_(name_)
            wrong_ = [] if (want_ is not None) == link_ else ["a reference output, though not linked and run"
                                                             if link_ is False else "no reference output"]
            for cc_, lv_ in compilers_:
                if wrong_:
                    break
                out_, st_, why_ = demo_run(src_, cc_, lv_, row_.get("defs", []), link_)
                if why_ or (link_ and out_ != want_):
                    wrong_.append(why_ or f"{cc_} {lv_}: output differs")
            check(f"demos: {name_} ({src_}) " + ("prints its reference output and exits 0" if link_ else "compiles alone")
                  + " under " + ("gcc and clang" if shutil.which("clang") else "gcc") + " at -O0 to -Os"
                  + (f": {wrong_[:3]}" if wrong_ else ""), not wrong_)

    # --- generate.py: output and escaping ------------------------------------
    evil = '<script>alert("x")</script>&\'"'
    results = dict(
        schema=gen.RESULTS_SCHEMA, date=evil, commit="0123456789abcdef0123456789abcdef01234567",
        levels=["-O0", "-O1"], diag_level="-O1",
        compilers={"lean-cc": dict(version=evil, available=True), "gcc": dict(version="gcc 11", available=True),
                   "clang": dict(version=None, available=False, note=evil)},
        host=dict(cpu_model=evil, os="os"),
        programs=[
            dict(name="evil", title=evil, kind="software", record="zlib", bench=[],
                 upstream="javascript:alert(1)", revision=evil, licence=evil, units=[evil],
                 results={"lean-cc": {"-O1": dict(status="refused", compile_seconds=0.1, units={})},
                          "gcc": {"-O0": dict(status="ok", compile_seconds=0.05, units={}),
                                  "-O1": dict(status="ok", compile_seconds=0.05, units={})}},
                 diagnostics=[dict(code="slice.expr", message="va_copy in the function " + evil + " is outside the slice",
                                   file=evil, line=1, col=2, repeats=3),
                              dict(code="weird.code", message=evil, repeats=1)],
                 diagnostics_total=4, other_errors=[evil]),
            dict(name="fib", title="Fib", kind="classic", record="repo", bench=["fib"], units=["scripts/tracker/classics/fib.c"],
                 defs=["-DFIB_MAX=38"], defs_redacted=False, unit_sha256=[FIB_SHA],
                 results={"lean-cc": {"-O0": dict(status="ok", compile_seconds=0.2, units={}, run="differs"),
                                      "-O1": dict(status="ok", compile_seconds=0.2, units={}, run="same",
                                                  runtime=dict(median=0.3, samples=[0.3] * 5))},
                          "gcc": {"-O1": dict(status="ok", compile_seconds=0.1, units={}, run="reference",
                                              runtime=dict(median=0.2, samples=[0.2] * 5))}},
                 diagnostics=[], other_errors=[]),
            dict(name="coremark", title="CoreMark", kind="benchmark", record="coremark", bench=["coremark"],
                 units=[], results={}, diagnostics=[], other_errors=[], missing=["coremark/core_main.c"]),
        ])
    # What collect.py records of the build and run (Program.describe), at
    # this checkout's revision and with its input fingerprints, which the
    # program pages link (What the runtimes measure).
    head_rev_ = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    toml_rows_ = {r_["name"]: r_ for r_ in tomlsubset.load(os.path.join(ROOT, "scripts", "tracker", "programs.toml"))["program"]}
    def verified_build_(row_, b_):
        # B_ as a collection that checked all its repository paths records it.
        b_["verified"] = sorted(set(collect.repo_paths(b_) + ["scripts/tracker/collect.py",
                                                              "scripts/tracker/programs.toml"]
                                    + (["bench/run.py"] if row_.get("bench") else [])))
        return b_
    results["programs"][1]["build"] = verified_build_(toml_rows_["fib"],
                                                      collect.Program(toml_rows_["fib"], br, "/c/bench").describe())
    results.update(run_reps=5, inputs=br.input_fingerprints(), workloads=collect.workload_table(br),
                   repo_inputs=list(br.REPO_INPUTS), programs_file="scripts/tracker/programs.toml",
                   inputs_checked=True,
                   verified=sorted(set(collect.method_paths(br, "scripts/tracker/programs.toml"))))
    # --- generate.py: only-blocker programs and the witness flag ----------------
    def refused_(name, *codes):
        return dict(name=name, title=name, kind="software", record="zlib", bench=[], units=["a.c"],
                    results={"lean-cc": {"-O1": dict(status="refused", compile_seconds=0.1, units={})}},
                    diagnostics=[dict(code=c, message="m", repeats=1)
                                 for c in codes], other_errors=[])
    wres_ = dict(results, programs=[refused_("w-fn", "slice.function"),
                                    refused_("w-fn-b", "slice.function"),
                                    refused_("w-two", "slice.function", "slice.string"),
                                    refused_("w-three", "slice.string", "slice.vla")])
    wubs_, wrules_ = gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))
    _, wst_, _ = gen.analyse(wres_, wubs_, wrules_)
    check("analyse: a program's only blocker is the unblocker of all its reasons; others are flagged",
          wst_["functions"]["only"] == {"w-fn", "w-fn-b"} and wst_["names"]["only"] == set()
          and wst_["names"]["programs"] == {"w-two", "w-three"}
          and gen.unwitnessed(wst_) == ["names", "vla"])
    # Ruling 7, read narrowly: an unblocker that blocks no program is
    # neither listed nor flagged.
    # Two different messages of one kind are still one blocker: the
    # program is that unblocker's only-blocker program.
    wf2_ = refused_("w-fn2", "slice.function", "slice.function")
    wf2_["diagnostics"][1]["message"] = "another message"
    _, wst2b_, _ = gen.analyse(dict(wres_, programs=[wf2_]), wubs_, wrules_)
    check("analyse: two reasons of one kind make a program that kind's only-blocker program",
          wst2b_["functions"]["only"] == {"w-fn2"} and wst2b_["functions"]["diags"] == 2)
    check("analyse: an unblocker that blocks no program is not flagged",
          wst_["atomics"]["programs"] == set() and "atomics" not in gen.unwitnessed(wst_)
          and "unclassified" not in gen.unwitnessed(wst_))
    wpath_ = os.path.join(work, "w.json")
    with open(wpath_, "w") as f:
        json.dump(wres_, f)
    wout_ = os.path.join(work, "site-w")
    wrc_ = gen.main(["--results", wpath_, "--out", wout_])
    werr_, wso_ = io.StringIO(), io.StringIO()
    with contextlib.redirect_stderr(werr_), contextlib.redirect_stdout(wso_):
        wrc2_ = gen.main(["--results", wpath_, "--out", wout_ + "2", "--check-witnesses"])
    widx_ = open(os.path.join(wout_, "index.html"), encoding="utf-8").read()
    # A missing row or page is a failed check, not an exception that stops
    # the suite.
    wrow_ = {u: (re.search(rf'<tr id="u-{u}">.*?</tr>', widx_, re.S) or re.match("()", "")).group(0)
             for u in ("functions", "names", "vla")}
    check("generate: each unblocker's only-blocker programs are named and linked; one with none is flagged",
          wrc_ == 0 and wrc2_ == 3
          and '2: <a href="p/w-fn.html">w-fn</a>, <a href="p/w-fn-b.html">w-fn-b</a></td>' in wrow_["functions"]
          and '<span class="tag bg-warning">none</span>' in wrow_["names"]
          and '<span class="tag bg-warning">none</span>' in wrow_["vla"]
          # The summary links exactly the flagged unblockers' rows, in order.
          and '<p>Flagged, the only blocker of no program: <a href="#u-names">names</a>, '
              '<a href="#u-vla">vla</a>.</p>' in widx_)
    # Warning mode (exit 3) still writes every page: the workflow goes on
    # to publish them.
    widx2_ = (open(os.path.join(wout_ + "2", "index.html"), encoding="utf-8").read()
              if os.path.isfile(os.path.join(wout_ + "2", "index.html")) else "")
    check("generate --check-witnesses: exit 3 still writes the flagged index and its linked program pages",
          wrc2_ == 3 and widx2_ == widx_ and "Flagged, the only blocker of no program" in widx2_
          and all(os.path.isfile(os.path.join(wout_ + "2", "p", n + ".html")) for n in ("w-fn", "w-fn-b", "w-two", "w-three"))
          and all(os.path.isfile(os.path.join(wout_ + "2", h)) for h in re.findall(r'href="(p/[a-z-]+\.html)"', widx2_)))
    check("generate: only the unblockers that block some program are listed, in order",
          re.findall(r'<tr id="u-([a-z0-9-]+)">', widx_) == ["functions", "names", "vla"])
    check("generate --check-witnesses: one summary line, with the count, not one per unblocker, "
          "and only the usual line on stdout",
          werr_.getvalue() == "generate: 2 unblockers block programs but are the only blocker of none "
                              "(flagged on the page)\n"
          and wso_.getvalue() == f"generate: wrote {wout_}2/index.html and 4 program pages\n")
    # One flagged unblocker: the summary is in the singular.
    wpath1_ = os.path.join(work, "w1.json")
    with open(wpath1_, "w") as f:
        json.dump(dict(wres_, programs=[refused_("w-fn", "slice.function"),
                                        refused_("w-two", "slice.function", "slice.string")]), f)
    werr1_, wso1_ = io.StringIO(), io.StringIO()
    with contextlib.redirect_stderr(werr1_), contextlib.redirect_stdout(wso1_):
        wrc1_ = gen.main(["--results", wpath1_, "--out", wout_ + "1", "--check-witnesses"])
    check("generate --check-witnesses: one flagged unblocker is reported in the singular, on one line",
          wrc1_ == 3 and werr1_.getvalue() == "generate: 1 unblocker blocks programs but is the only blocker of none "
                                              "(flagged on the page)\n"
          and wso1_.getvalue() == f"generate: wrote {wout_}1/index.html and 2 program pages\n")
    # Once every blocking unblocker is some program's only blocker, the
    # check passes (these fixture rows give each one a witness).
    wres2_ = dict(wres_, programs=wres_["programs"] + [refused_("w-s", "slice.string"), refused_("w-v", "slice.vla")])
    with open(wpath_, "w") as f:
        json.dump(wres2_, f)
    check("generate --check-witnesses: exits 0 when every blocking unblocker has an only-blocker program",
          gen.main(["--results", wpath_, "--out", wout_ + "3", "--check-witnesses"]) == 0
          and gen.unwitnessed(gen.analyse(wres2_, wubs_, wrules_)[1]) == [])
    # Each demo's distinct refusals, as lean-cc -O1 writes them (every
    # distinct message, since a rule sees it before names are masked), classified by the real
    # rules: each demo's set is its witness alone (mandel's comparison
    # refusal names 'double').
    V_ = ("only the integer types other than __int128, and pointers to slice types, const or not, not volatile")
    G_ = ("only the integer types other than __int128, pointers to slice types and to structures and unions, "
          "structures and unions, and one-dimensional arrays of them, const or not, not volatile")
    demo_diags_ = {
        "vcount": [("slice.volatile", "a compound assignment, '++' or '--' of a volatile object is outside the "
                                      "slice (a volatile read-modify-write)")],
        "vfilter": [("slice.abi", "the function 'keep' has a parameter or result outside the ABI relation's "
                                  "domain (such as a va_list parameter), outside the slice")],
        "mandel": [("slice.type", f"'{v_}' in '{fn_}' has type 'double', outside the slice ({G_})")
                   for v_, fn_ in (("ci", "escape"), ("ci", "main"), ("cr", "escape"), ("cr", "main"),
                                   ("zi", "escape"), ("zi2", "escape"), ("zr", "escape"), ("zr2", "escape"))]
        + [("slice.type", f"a parameter of 'escape' has type 'double', outside the slice ({V_})"),
                   ("slice.type", f"an arithmetic operator has type 'double', outside the slice ({V_})"),
                   ("slice.type", f"an assignment has type 'double', outside the slice ({V_})"),
                   ("slice.type", f"the lvalue conversion has type 'double', outside the slice ({V_})"),
                   ("slice.expr", "floating constants are outside the slice"),
                   ("slice.expr", "a comparison of 'double' values outside the supported integer and pointer "
                                  "comparisons")],
    }

    def demo_fix_(name, pairs):
        # diagnostics_total as collect.py writes it: the kept diagnostics'
        # repeats, nothing dropped.
        return dict(refused_(name), witness=fix_wit_[name], diagnostics_total=len(pairs),
                    diagnostics=[dict(code=c, message=m, repeats=1) for c, m in pairs])
    # Their witnesses (mandel was floats' demo before #692's S3b; its old
    # refusals still classify so; listsort, void-ptr's before #221, left
    # with void-ptr's retirement, #808).
    fix_wit_ = dict(vcount="volatile",
                    vfilter="abi-domain", mandel="floats")
    dfx_ = dict(wres_, programs=[demo_fix_(n_, demo_diags_[n_]) for n_ in fix_wit_])
    dfpp_, _, _ = gen.analyse(dfx_, wubs_, wrules_)
    check("analyse: each demo fixture's refusals make its witness the "
          "only blocker, and no demo is off target",
          sorted(dfpp_) == sorted(fix_wit_) == sorted(demo_diags_)
          and all(set(dfpp_[n_]) == {fix_wit_[n_]} for n_ in fix_wit_)
          and gen.off_target(dfx_, dfpp_, wubs_) == [])
    # A program whose diagnostics were capped (diagnostics_total above the
    # retained count) is not credited as anyone's only-blocker witness.
    wcap_ = dict(refused_("w-cap", "slice.vla"), diagnostics_total=2)
    _, wstc_, _ = gen.analyse(dict(wres_, programs=[wcap_, refused_("w-full", "slice.string")]), wubs_, wrules_)
    check("analyse: a program with capped diagnostics is no unblocker's only-blocker witness",
          wstc_["vla"]["programs"] == {"w-cap"} and wstc_["vla"]["only"] == set() and "vla" in gen.unwitnessed(wstc_)
          and wstc_["names"]["only"] == {"w-full"}
          and gen.truncated(dict(diagnostics=[dict(repeats=3)], diagnostics_total=3)) is False)
    # The only-blocker demos' witness (programs.toml): a demo is off target
    # unless lean-cc -O1 compiles it or refuses it for its witness alone
    # with no diagnostics dropped.
    def demo_(name, witness, *codes, status="refused", **kw):
        d_ = dict(refused_(name, *codes), witness=witness, **kw)
        d_["results"]["lean-cc"]["-O1"]["status"] = status
        return d_
    dres_ = dict(results, programs=[
        demo_("d-on", "names", "slice.string", diagnostics_total=1),
        dict(demo_("d-onrep", "names"), diagnostics=[dict(code="slice.string", message="m", repeats=3)],
             diagnostics_total=3),
        demo_("d-ok", "functions", status="ok"),
        demo_("d-okcap", "names", "slice.vla", status="ok", diagnostics_total=5),
        demo_("d-off", "names", "slice.string", "slice.function"),
        demo_("d-cap", "vla", "slice.vla", diagnostics_total=2),
        demo_("d-cap2", "names", "slice.string", "slice.function", diagnostics_total=5),
        demo_("d-err", "names", "slice.string", status="error"),
        demo_("d-wrong", "names", "slice.vla"),
        demo_("d-nocode", "names"),
        demo_("d-link", "names", status="link-failed"),
        demo_("d-miss", "names", missing=["scripts/tracker/classics/d-miss.c"]),
        dict(demo_("d-noO1", "names"), results={"gcc": {"-O1": dict(status="ok", compile_seconds=0.1, units={})},
                                                  "lean-cc": {"-O0": dict(status="ok", compile_seconds=0.1,
                                                                           units={})}}),
        refused_("plain", "slice.function", "slice.vla")])
    # Two units: one refused for names, one without a code (collect.py's
    # unit record), so unclassified is observed beside the witness.
    dun_ = demo_("d-uncoded", "names", "slice.string", diagnostics_total=1)
    dun_["results"]["lean-cc"]["-O1"]["units"] = {"a.c": dict(rc=1, refused=True, coded=True),
                                                  "b.c": dict(rc=1, refused=True, coded=False)}
    dres_["programs"].insert(-1, dun_)
    dpp_, _, _ = gen.analyse(dres_, wubs_, wrules_)
    check("off_target: a demo refused for its witness alone, or compiled (capped diagnostics or not), is on "
          "target; one refused for more, without a code "
          "or for another alone, with capped diagnostics, failing, failing to link or missing is off target, "
          "with what is observed (missing inputs told from an -O1 result not collected)",
          gen.off_target(dres_, dpp_, wubs_)
          == [("d-off", "names", ["functions", "names"]), ("d-cap", "vla", ["vla", "capped diagnostics"]),
              ("d-cap2", "names", ["functions", "names", "capped diagnostics"]),
              ("d-err", "names", ["error"]), ("d-wrong", "names", ["vla"]),
              ("d-nocode", "names", ["unclassified"]),
              ("d-link", "names", ["link-failed"]), ("d-miss", "names", ["inputs missing"]),
              ("d-noO1", "names", ["lean-cc -O1 not collected"]),
              ("d-uncoded", "names", ["names", "unclassified"])])
    # The same matrix published: the index names each off-target demo with
    # its observations and links its page, and names no on-target one
    # (d-noO1 renamed, as a published name is lower case).
    dpub_ = dict(dres_, programs=[dict(p_, name=p_["name"].lower()) for p_ in dres_["programs"]])
    dpubpp_ = gen.analyse(dpub_, wubs_, wrules_)[0]
    with open(os.path.join(work, "dm.json"), "w") as f:
        json.dump(dpub_, f)
    dmerr_ = io.StringIO()
    with contextlib.redirect_stderr(dmerr_):
        dmrc_ = gen.main(["--results", os.path.join(work, "dm.json"), "--out", os.path.join(work, "site-dm")])
    dmidx_ = (open(os.path.join(work, "site-dm", "index.html"), encoding="utf-8").read() if dmrc_ == 0
              else dmerr_.getvalue())
    dmoff_ = re.search(r"<p>Only-blocker demos off target[^:]*: (.*?)\.</p>", dmidx_, re.S)
    check("generate: the index names every off-target demo of the matrix, with its observations, linking a "
          "written page, and no on-target demo",
          dmrc_ == 0 and dmoff_ is not None
          and dmoff_.group(1) == "; ".join(
              f'<a href="p/{n_}.html">{n_}</a> ({w_}): {", ".join(g_)}'
              for n_, w_, g_ in gen.off_target(dpub_, dpubpp_, wubs_))
          and len(gen.off_target(dpub_, dpubpp_, wubs_)) == 10
          and '<a href="p/d-uncoded.html">d-uncoded</a> (names): names, unclassified' in dmoff_.group(1)
          and all(os.path.isfile(os.path.join(work, "site-dm", "p", f"{n_}.html"))
                  for n_, _, _ in gen.off_target(dpub_, dpubpp_, wubs_))
          and not any(f'p/{n_}.html">{n_}</a> (' in dmoff_.group(1) for n_ in ("d-on", "d-onrep", "d-ok", "d-okcap")))
    bad_wits_ = []
    for bw_ in (["names"], None, 3, "unclassified"):
        try:
            gen.off_target(dict(results, programs=[demo_("d-bad", bw_, "slice.string")]), {}, wubs_)
        except gen.DataError:
            bad_wits_.append(bw_)
    check("off_target: a witness that is not a string naming an unblocker (a list, null, a number), or is "
          "unclassified, is a data error",
          bad_wits_ == [["names"], None, 3, "unclassified"])
    try:
        gen.off_target(dict(results, programs=[demo_("d-bad", "no-such", "slice.string")]), {}, wubs_)
        bad_wit_ = False
    except gen.DataError:
        bad_wit_ = True
    check("off_target: a witness that is not an unblocker is a data error", bad_wit_)
    dpath_ = os.path.join(work, "d.json")
    with open(dpath_, "w") as f:
        json.dump(dict(results, programs=[demo_("d-off", "names", "slice.string", "slice.function"),
                                          refused_("w-s", "slice.string"), refused_("w-f", "slice.function")]), f)
    derr_ = io.StringIO()
    with contextlib.redirect_stderr(derr_):
        drc_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d"), "--check-witnesses"])
    didx_ = open(os.path.join(work, "site-d", "index.html"), encoding="utf-8").read()
    check("generate --check-witnesses: an off-target demo exits 3 with one summary line, and the index names it, "
          "every program page it links written",
          drc_ == 3 and derr_.getvalue() == "generate: 1 only-blocker demo is off target (named on the page)\n"
          and 'Only-blocker demos off target' in didx_
          and '<a href="p/d-off.html">d-off</a> (names): functions, names' in didx_
          and all(os.path.isfile(os.path.join(work, "site-d", h_))
                  for h_ in set(re.findall(r'href="(p/[a-z0-9-]+\.html)"', didx_)) | {"p/d-off.html"}))
    with open(dpath_, "w") as f:
        json.dump(dict(results, programs=[demo_("d-on", "names", "slice.string"),
                                          demo_("d-ok", "functions", status="ok")]), f)
    derr2_ = io.StringIO()
    with contextlib.redirect_stderr(derr2_):
        drc2_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d2"), "--check-witnesses"])
    check("generate --check-witnesses: exits 0 with nothing on stderr when every demo is on target and every "
          "blocker witnessed; the index names no demo",
          drc2_ == 0 and derr2_.getvalue() == "" and "Only-blocker demos off target"
          not in open(os.path.join(work, "site-d2", "index.html"), encoding="utf-8").read())
    # Off target without a refusal (an error, a failed link, missing
    # inputs), with no unblocker flagged to mask a wrong exit: 3, with the
    # demo summary alone. A compiled demo whose run differs from gcc's (a
    # row as collect.py writes it) is on target: exit 0, not named.
    nr_rcs_ = {}
    for nr_ in (demo_("d-err", "names", status="error"), demo_("d-link", "names", status="link-failed"),
                demo_("d-miss", "names", missing=["scripts/tracker/classics/d-miss.c"]),
                demo_("d-differs", "names", status="ok")):
        if nr_["name"] == "d-differs":
            nr_["results"]["lean-cc"]["-O1"].update(link="ok", run="differs")
        with open(dpath_, "w") as f:
            json.dump(dict(results, programs=[nr_]), f)
        nrerr_ = io.StringIO()
        with contextlib.redirect_stderr(nrerr_):
            nrrc_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-nr"), "--check-witnesses"])
        nridx_ = open(os.path.join(work, "site-nr", "index.html"), encoding="utf-8").read()
        nr_rcs_[nr_["name"]] = (nrrc_, nrerr_.getvalue(), f'<a href="p/{nr_["name"]}.html">{nr_["name"]}</a> ('
                                in nridx_)
    one_off_ = "generate: 1 only-blocker demo is off target (named on the page)\n"
    check("generate --check-witnesses: a demo off target by an error, a failed link or missing inputs exits 3 "
          "with the demo summary alone and is named; a compiled one whose run differs exits 0 and is not",
          nr_rcs_ == {"d-err": (3, one_off_, True), "d-link": (3, one_off_, True), "d-miss": (3, one_off_, True),
                      "d-differs": (0, "", False)})
    # Two off-target demos: both named on the page, the count plural.
    with open(dpath_, "w") as f:
        json.dump(dict(results, programs=[demo_("d-off", "names", "slice.string", "slice.function"),
                                          demo_("d-off2", "vla", "slice.function"),
                                          refused_("w-s", "slice.string"), refused_("w-f", "slice.function"),
                                          refused_("w-v", "slice.vla")]), f)
    derr6_ = io.StringIO()
    with contextlib.redirect_stderr(derr6_):
        drc6_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d6"), "--check-witnesses"])
    didx6_ = open(os.path.join(work, "site-d6", "index.html"), encoding="utf-8").read()
    check("generate --check-witnesses: two off-target demos are both named, with a plural count, and exit 3, "
          "every program page linked written",
          drc6_ == 3 and derr6_.getvalue() == "generate: 2 only-blocker demos are off target (named on the page)\n"
          and '<a href="p/d-off.html">d-off</a> (names): functions, names' in didx6_
          and '<a href="p/d-off2.html">d-off2</a> (vla): functions' in didx6_
          and all(os.path.isfile(os.path.join(work, "site-d6", h_))
                  for h_ in set(re.findall(r'href="(p/[a-z0-9-]+\.html)"', didx6_)) | {"p/d-off.html", "p/d-off2.html"}))
    # Unblockers with the same order and title are listed by id.
    tie_ubs_ = {u_: dict(order=1, title="t") for u_ in ("b", "a", "w")}
    tie_r_ = dict(results, programs=[demo_("d-tie", "w")])
    # With the same order, a title decides before the id.
    tit_ubs_ = dict(tie_ubs_, b=dict(order=1, title="A title"), a=dict(order=1, title="Z title"))
    # The id tie-break is checked under several hash seeds, among which a
    # set of the two ids iterates in both orders, so that the check does
    # not pass by the set's own order.
    tie_code_ = (
        "import sys; sys.path.insert(0, sys.argv[1]); import generate as gen\n"
        "ubs = {u: dict(order=1, title='t') for u in ('b', 'a', 'w')}\n"
        "pp = {'d-tie': {'b': {}, 'a': {}}}\n"
        "r = dict(programs=[dict(name='d-tie', witness='w', results={'lean-cc': {'-O1': dict(status='refused')}},"
        " diagnostics=[])])\n"
        "print(list(set(pp['d-tie']))[0], gen.off_target(r, pp, ubs)[0][2])\n")
    # Not -I or -E, which ignore PYTHONHASHSEED; -s and a bare environment
    # instead, from the scratch directory.
    tie_runs_ = [subprocess.run([sys.executable, "-s", "-c", tie_code_, os.path.join(ROOT, "scripts", "tracker")],
                                capture_output=True, text=True, cwd=work, timeout=60,
                                env={"PATH": os.environ.get("PATH", ""), "PYTHONHASHSEED": str(seed_)}).stdout
                 .split(" ", 1)
                 for seed_ in range(1, 9)]
    check("off_target: the observed unblockers are in order, then title, then id (under hash seeds giving "
          "both set orders)",
          gen.off_target(tie_r_, {"d-tie": {"b": {}, "a": {}}}, tie_ubs_) == [("d-tie", "w", ["a", "b"])]
          and gen.off_target(tie_r_, {"d-tie": {"b": {}, "a": {}}}, tit_ubs_) == [("d-tie", "w", ["b", "a"])]
          and {t_[0] for t_ in tie_runs_} == {"a", "b"}
          and all(t_[1] == "['a', 'b']\n" for t_ in tie_runs_))
    # Without --check-witnesses the index still names an off-target demo,
    # and generation succeeds.
    with open(dpath_, "w") as f:
        json.dump(dict(results, programs=[demo_("d-off", "names", "slice.string", "slice.function")]), f)
    derr4_ = io.StringIO()
    with contextlib.redirect_stderr(derr4_):
        drc4_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d4")])
    check("generate: without --check-witnesses, exit 0 with no summary on stderr, and the index still names "
          "the off-target demo, linking its page",
          drc4_ == 0 and derr4_.getvalue() == "" and '<a href="p/d-off.html">d-off</a> (names)'
          in open(os.path.join(work, "site-d4", "index.html"), encoding="utf-8").read()
          and os.path.isfile(os.path.join(work, "site-d4", "p", "d-off.html")))
    # The verdict is lean-cc -O1's, whatever other levels or compilers say:
    # compiled at -O0 (recorded first) and by gcc, refused at -O1 for
    # another unblocker, it is off target.
    dlv_ = demo_("d-levels", "names", "slice.vla")
    dlv_["results"] = {"gcc": {"-O1": dict(status="ok", compile_seconds=0.1, units={})},
                       "lean-cc": {"-O0": dict(status="ok", compile_seconds=0.1, units={}),
                                   **dlv_["results"]["lean-cc"]}}
    dlvr_ = dict(results, programs=[dlv_])
    check("off_target: the verdict is lean-cc -O1's (an -O0 build or gcc's success does not count)",
          list(dlv_["results"]["lean-cc"]) == ["-O0", "-O1"]
          and gen.off_target(dlvr_, gen.analyse(dlvr_, wubs_, wrules_)[0], wubs_)
          == [("d-levels", "names", ["vla"])])
    # A bad witness is a data error before any page is written: an earlier
    # site is left as it was.
    def site_files_(d):
        out = {}
        for dp_, _, fs_ in os.walk(d):
            for f_ in fs_:
                with open(os.path.join(dp_, f_), "rb") as fh_:
                    out[os.path.relpath(os.path.join(dp_, f_), d)] = fh_.read()
        return out
    # Sentinels in an earlier site: its index, a program page and a static
    # asset, as another revision might have left them.
    for rel_ in ("index.html", os.path.join("p", "d-off.html"), os.path.join("static", gen.STATIC[0])):
        with open(os.path.join(work, "site-d4", rel_), "w", encoding="utf-8") as f:
            f.write("sentinel " + rel_)
    before_site_ = site_files_(os.path.join(work, "site-d4"))
    with open(dpath_, "w") as f:
        json.dump(dict(results, programs=[demo_("d-typo", "float", "slice.string")]), f)
    derr5_ = io.StringIO()
    with contextlib.redirect_stderr(derr5_):
        drc5_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d4")])
    check("generate: a witness that is not an unblocker exits 1, naming the row and its witness, and leaves the "
          "earlier site exactly as it was (no file changed or added)",
          drc5_ == 1 and derr5_.getvalue().startswith("generate: d-typo: witness 'float' ") and site_files_(os.path.join(work, "site-d4")) == before_site_)
    # The same for a compiled demo (validated before its verdict is
    # looked at), and for a verdict that is not a string (null, a number).
    bad_rows_ = [demo_("d-typo", "float", status="ok"), demo_("d-null", "names", status=None),
                 demo_("d-num", "names", status=1),
                 demo_("d-mlist", "names", status=[], missing=["scripts/tracker/classics/d-mlist.c"]),
                 demo_("d-empty", "names", status=""), demo_("d-other", "names", status="crashed")]
    # A valid demo ahead of the bad one: every row is checked, not only the
    # first.
    bad_rows_.append([demo_("d-good", "names", "slice.string"), demo_("d-later", "float", "slice.string")])
    for rec_ in (None, "ok", [1]):
        whole_ = demo_("d-whole", "names")
        whole_["results"]["lean-cc"]["-O1"] = rec_
        bad_rows_.append(whole_)
    for res_ in (dict(results=None), dict(results={"lean-cc": None}), dict(results={"lean-cc": []})):
        bad_rows_.append(dict(demo_("d-map", "names", missing=["scripts/tracker/classics/d-map.c"]), **res_))
    nostat_ = demo_("d-nostat", "names")
    del nostat_["results"]["lean-cc"]["-O1"]["status"]
    bad_rows_.append(nostat_)
    bad_rcs_ = []
    for br_ in bad_rows_:
        rows_ = br_ if isinstance(br_, list) else [br_]
        br_ = rows_[-1]
        with open(dpath_, "w") as f:
            json.dump(dict(results, programs=rows_), f)
        berr_ = io.StringIO()
        try:
            with contextlib.redirect_stderr(berr_):
                brc_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d4")])
        except Exception as e_:
            brc_ = type(e_).__name__
        # The message names the row and what is wrong with it.
        field_ = ("witness" if br_["witness"] == "float"
                  else "its results, or their lean-cc entry" if br_["name"] == "d-map" else "lean-cc -O1 record")
        bad_rcs_.append(brc_ if berr_.getvalue().startswith(f"generate: {br_['name']}: {field_}") else "silent")
    check("generate: a compiled demo with a witness that is not an unblocker, and a demo whose lean-cc -O1 "
          "status is null, a number, a list beside missing inputs, empty, not a collector verdict or absent "
          "from its record, or whose -O1 record is null, a string or a list, or whose results or lean-cc entry "
          "is not an object (also after a valid demo), exit 1, naming the row and field, and leave the earlier site "
          "exactly as it was",
          bad_rcs_ == [1] * 14 and site_files_(os.path.join(work, "site-d4")) == before_site_)
    # Both causes at once: each has its own summary line.
    with open(dpath_, "w") as f:
        json.dump(dict(results, programs=[demo_("d-off", "names", "slice.string", "slice.function")]), f)
    derr3_ = io.StringIO()
    with contextlib.redirect_stderr(derr3_):
        drc3_ = gen.main(["--results", dpath_, "--out", os.path.join(work, "site-d3"), "--check-witnesses"])
    didx3_ = open(os.path.join(work, "site-d3", "index.html"), encoding="utf-8").read()
    check("generate --check-witnesses: an unwitnessed unblocker and an off-target demo together give both summaries, "
          "and the index both notices with their links",
          drc3_ == 3
          and re.search(r'<p>Flagged, the only blocker of no program: <a href="#u-functions">functions</a>, '
                        r'<a href="#u-names">names</a>\.</p>', didx3_) is not None
          and '<a href="p/d-off.html">d-off</a> (names): functions, names' in didx3_
          and 'id="u-names"' in didx3_ and 'id="u-functions"' in didx3_
          and derr3_.getvalue()
          == "generate: 2 unblockers block programs but are the only blocker of none (flagged on the page)\n"
             "generate: 1 only-blocker demo is off target (named on the page)\n")
    # One unit refused with a code, another without one: the program has
    # an unknown reason too, so the coded unblocker is not its only
    # blocker, and the check warns.
    wu_ = refused_("w-units", "slice.vla")
    wu_["results"]["lean-cc"]["-O1"]["units"] = {"a.c": dict(rc=1, refused=True, coded=True),
                                                 "b.c": dict(rc=1, refused=True, coded=False)}
    wu2_ = json.loads(json.dumps(wu_))
    wu2_["name"] = "w-units2"
    wu2_["results"]["lean-cc"]["-O1"]["units"]["b.c"] = dict(rc=0, refused=False, coded=False)
    # An uncoded message already there stays, beside the uncoded unit's.
    wu3_ = json.loads(json.dumps(wu_))
    wu3_["name"] = "w-units3"
    wu3_["diagnostics"].append(dict(code=None, message="a reason with no code", repeats=1))
    wpu3_ = gen.reasons(wu3_, wrules_)
    wpu_, wstu_, _ = gen.analyse(dict(wres_, programs=[wu_]), wubs_, wrules_)
    _, wstu2_, _ = gen.analyse(dict(wres_, programs=[wu2_]), wubs_, wrules_)
    check("analyse: a unit refused without a code makes its program unclassified too, not a coded unblocker's witness",
          set(wpu_["w-units"]) == {"vla", "unclassified"} and wstu_["vla"]["only"] == set()
          and "vla" in gen.unwitnessed(wstu_)
          and wstu2_["vla"]["only"] == {"w-units2"}
          and len(wpu3_["unclassified"]) == 2
          and len(wpu3_["unclassified"][(None, gen.norm("a reason with no code"))]) == 1)
    # Two messages that mask to the same reason but go to different
    # unblockers stay separate reason rows (rstats is keyed by unblocker).
    def refused_m_(name, code, message):
        return dict(refused_(name), diagnostics=[dict(code=code, message=message, repeats=1)])
    wres3_ = dict(wres_, programs=[refused_m_("b-floor", "unsupported.builtin", "the builtin '__builtin_floor' is not supported"),
                                   refused_m_("b-long", "unsupported.builtin", "the builtin '__builtin_floorl' is not supported")])
    wpp3_, wst3_, wrs3_ = gen.analyse(wres3_, wubs_, wrules_)
    check("analyse: __builtin_floor and __builtin_floorl mask alike but are separate reasons, each under its unblocker",
          set(wpp3_["b-floor"]) == {"math-builtins"} and set(wpp3_["b-long"]) == {"frontend"}
          and len(wrs3_) == 2
          and {r["unblocker"]: r["programs"] for r in wrs3_.values()}
          == {"math-builtins": {"b-floor"}, next(iter(wpp3_["b-long"])): {"b-long"}}
          and len({(k[1], k[2]) for k in wrs3_}) == 1)
    with open(wpath_, "w") as f:
        json.dump(wres3_, f)
    gen.main(["--results", wpath_, "--out", wout_ + "5"])
    widx5_ = open(os.path.join(wout_ + "5", "index.html"), encoding="utf-8").read()
    wreason5_ = widx5_.partition("<h2>Refusal reasons</h2>")[2]
    check("generate: the two builtin reasons are two rows, linked to their own unblockers",
          wreason5_.count("<tr><td><code>unsupported.builtin</code>") == 2
          # Each row links its own program and its own unblocker.
          and any("b-floor" in r_ and 'href="#u-math-builtins"' in r_ and "b-long" not in r_
                  for r_ in re.findall(r"<tr><td><code>unsupported\.builtin</code>.*?</tr>", wreason5_, re.S))
          and any("b-long" in r_ and f'href="#u-{next(iter(wpp3_["b-long"]))}"' in r_
                  and 'href="#u-math-builtins"' not in r_ and "b-floor" not in r_
                  for r_ in re.findall(r"<tr><td><code>unsupported\.builtin</code>.*?</tr>", wreason5_, re.S)))
    # On the page, each frontend unblocker's row links its own
    # lean-c-frontend issue.
    wres6_ = dict(wres_, programs=[
        refused_m_("fe-goto", "unsupported.computed-goto", "computed 'goto *' is not supported"),
        refused_m_("fe-flex", "unsupported.flexible-init", "initialization of a flexible array member is not supported"),
        refused_m_("fe-floor", "unsupported.builtin", "the builtin '__builtin_floor' is not supported"),
        refused_m_("fe-ret", "stmt.return-value", "'return' with a value, in function returning void")])
    with open(wpath_, "w") as f:
        json.dump(wres6_, f)
    gen.main(["--results", wpath_, "--out", wout_ + "6"])
    widx6_ = open(os.path.join(wout_ + "6", "index.html"), encoding="utf-8").read()
    wrow6_ = {u_: (re.search(rf'<tr id="u-{u_}">.*?</tr>', widx6_, re.S) or re.match("()", "")).group(0)
              for u_ in ("computed-goto", "flexible-init", "math-builtins", "return-void-expr")}
    check("generate: each frontend unblocker's row on the index links its own lean-c-frontend issue",
          all(f'href="https://github.com/kim-em/lean-c-frontend/issues/{n_}">#{n_}</a>' in wrow6_[u_]
              for u_, n_ in (("computed-goto", 229), ("flexible-init", 214), ("math-builtins", 230),
                             ("return-void-expr", 231))))

    rpath = os.path.join(work, "r.json")
    with open(rpath, "w") as f:
        json.dump(results, f)
    # The committed baselines only: the cases below add their own lean-cc
    # files (the committed lean-cc results are checked at the end).
    benchfiles = sorted(glob.glob(os.path.join(ROOT, "bench", "results", "gcc-*.json")))
    leanfiles = sorted(glob.glob(os.path.join(ROOT, "bench", "results", "lean-cc-*.json")))
    clangfiles = sorted(glob.glob(os.path.join(ROOT, "bench", "results", "clang-*.json")))
    blive = gen.load_bench(benchfiles + clangfiles + leanfiles)
    with open(os.path.join(ROOT, "bench", "results", "gcc-O1.json")) as f:
        g1_ = json.load(f)
    with open(os.path.join(ROOT, "bench", "results", "lean-cc-O1.json")) as f:
        l1_ = json.load(f)
    def num_(x):
        return isinstance(x, (int, float)) and not isinstance(x, bool)
    lv_ = {}
    for comp in ("gcc", "clang"):
        for lv in ("-O0", "-O1", "-O2", "-O3"):
            with open(os.path.join(ROOT, "bench", "results", f"{comp}-{lv[1:]}.json")) as f:
                lv_[comp, lv] = json.load(f)
    with open(os.path.join(ROOT, "bench", "results", "gcc-Os-size.json")) as f:
        os_ = json.load(f)
    want_ = {(n, k): l1_["workloads"][n]["runtime"]["median"] / lv_[k]["workloads"][n]["runtime"]["median"]
             for n in ("fib", "hanoi") for k in lv_}
    wants_ = {(n, b): l1_["workloads"][n]["size"]["exe"]["load_memsz"] / f_["workloads"][n]["size"]["exe"]["load_memsz"]
              for n in ("fib", "hanoi") for b, f_ in (("-O1", g1_), ("-Os", os_))}
    got_ = {k: gen.bench_ratio(blive, ("lean-cc", "-O1"), k[1], k[0], True) for k in want_}
    gots_ = {k: gen.bench_ratio(blive, ("lean-cc", "-O1"), ("gcc", k[1]), k[0], False) for k in wants_}
    with_ratio_ = {w["name"] for w in br.WORKLOADS for k in lv_
                   if gen.bench_ratio(blive, ("lean-cc", "-O1"), k, w["name"], True) is not None}
    bad_ = ([k for k in want_ if not num_(got_[k]) or abs(got_[k] - want_[k]) > 1e-9]
            + [k for k in wants_ if not num_(gots_[k]) or abs(gots_[k] - wants_[k]) > 1e-9])
    check("bench/results: the committed lean-cc -O1, gcc and clang results give the classics' runtime ratios "
          "against gcc and clang -O0 to -O3 and size ratios against gcc -O1 and -Os, each the quotient of the "
          f"files' values, and exactly the workloads lean-cc measured a runtime ratio (wrong or missing: {bad_}; "
          f"with ratios: {sorted(with_ratio_)})",
          bool(leanfiles) and len(clangfiles) == 4 and not bad_ and with_ratio_ == set(l1_["workloads"])
          and {"fib", "hanoi"} <= with_ratio_)
    # The index says which files its runtime columns read, and marks † a
    # ratio from a file whose host was not quiet, or of a noisy runtime
    # (docs/TRACKER.md, *Benchmark results*): each case alone, and the
    # exact cells it marks (fib's gcc and clang ratios).
    os.makedirs(os.path.join(work, "busy"), exist_ok=True)
    busy_host_ = lambda b_: dict(b_, host=dict(b_["host"], loadavg_start=[3.0, 2.0, 1.0]))
    def noisy_fib_(b_):
        b_ = json.loads(json.dumps(b_))
        b_["workloads"]["fib"]["runtime"]["rel_spread"] = 0.07
        return b_
    def quiet_(b_):
        # No noisy workload, a quiet host that is not recorded as another
        # (the committed files are bench/run-all.sh's, from the busy shared
        # development host, host.note), and GCC's search-path variables
        # recorded removed.
        b_ = json.loads(json.dumps(b_))
        b_["host"] = {k_: v_ for k_, v_ in b_["host"].items() if k_ != "note"}
        b_["host"].update(loadavg_start=[0.5] * 3, loadavg_end=[1.0] * 3)
        b_["protocol"]["unset_env"] = br.UNSET_ENV + br.RUN_UNSET_ENV + br.SEARCH_UNSET_ENV
        for w_ in b_["workloads"].values():
            if isinstance(w_.get("runtime"), dict):
                w_["runtime"]["rel_spread"] = 0.01
        return b_
    with open(os.path.join(ROOT, "bench", "results", "clang-O1.json")) as f:
        c1_ = quiet_(json.load(f))
    g1q_, l1q_ = quiet_(g1_), quiet_(l1_)
    c1_hanoi_ = json.loads(json.dumps(c1_))
    c1_hanoi_["workloads"]["hanoi"]["runtime"]["rel_spread"] = 0.08
    dg_base_ = {"gcc-O1": g1q_, "clang-O1": c1_, "lean-cc-O1": l1q_}
    dg_cases_ = {t_: dict(dg_base_, **v_) for t_, v_ in {
        "ok": {}, "lean-cc busy": {"lean-cc-O1": busy_host_(l1q_)}, "gcc busy": {"gcc-O1": busy_host_(g1q_)},
        "clang busy": {"clang-O1": busy_host_(c1_)}, "gcc noisy": {"gcc-O1": noisy_fib_(g1q_)},
        "clang noisy hanoi": {"clang-O1": c1_hanoi_},
        "gcc search env": {"gcc-O1": dict(g1q_, protocol=dict(g1q_["protocol"], unset_env=br.UNSET_ENV))}}.items()}
    dg_ = {}
    for tag_, repl_ in dg_cases_.items():
        d_ = os.path.join(work, "busy", tag_.replace(" ", "-"))
        os.makedirs(d_, exist_ok=True)
        files_ = []
        for f_ in benchfiles + clangfiles + leanfiles:
            # Every file without noisy workloads but as the case says.
            n_ = os.path.basename(f_)[:-len(".json")]
            if n_ not in repl_:
                with open(f_) as f:
                    repl_[n_] = quiet_(json.load(f))
            with open(os.path.join(d_, n_ + ".json"), "w") as f:
                json.dump(repl_[n_], f)
            files_.append(os.path.join(d_, n_ + ".json"))
        with contextlib.redirect_stdout(io.StringIO()):
            gen.main(["--results", rpath, "--out", os.path.join(d_, "site"), "--bench"] + files_)
        idx_ = open(os.path.join(d_, "site", "index.html"), encoding="utf-8").read()
        page_ = open(os.path.join(d_, "site", "p", "fib.html"), encoding="utf-8").read()
        row_ = re.search(r'(?s)<tr><td class="name"><a href="p/fib\.html".*?</tr>', idx_).group(0)
        cells_ = [c_ for c_ in re.findall(r'(?s)<td class="num">(.*?)</td>', row_) if "#bench-measured-fib" in c_]
        dg_[tag_] = (idx_, ['†</a></sup>' in c_ for c_ in cells_], page_)
    check("generate: the index lists the files its runtime ratios come from, and marks † (linking that list) exactly "
          "the ratios from a file that is not protocol-grade or with a noisy runtime (of any workload), numerator or "
          "baseline "
          f"(marks: {[(t_, v_[1]) for t_, v_ in dg_.items()]})",
          all('<p id="runtime-files">' in v_[0] and "lean-cc -O1: <code>lean-cc-O1.json</code>" in v_[0]
              for v_ in dg_.values())
          and dg_["ok"][1] == [False, False] and dg_["lean-cc busy"][1] == [True, True]
          and dg_["gcc busy"][1] == [True, False] and dg_["clang busy"][1] == [False, True]
          and dg_["gcc noisy"][1] == [True, False] and dg_["clang noisy hanoi"][1] == [False, True]
          and dg_["gcc search env"][1] == [True, False]
          and "gcc -O1: compiler search-path environment not recorded as removed" in dg_["gcc search env"][0]
          and "clang -O1: noisy hanoi (spread 8.0%, limit 5%)" in dg_["clang noisy hanoi"][0]
          and '<a href="#runtime-files">†</a>' in dg_["gcc busy"][0]
          and "gcc -O1: noisy (spread 7.0%, limit 5%)" in dg_["gcc noisy"][0]
          and "not protocol-grade</strong>: " in dg_["gcc busy"][0] and "not protocol-grade</strong>" not in dg_["ok"][0])
    check("generate: a program page marks † its runtime ratios that are not protocol-grade, linking its list of "
          "the files read",
          '<a href="#results-files">†</a>' in dg_["gcc busy"][2] and '<a href="#results-files">†</a>' not in dg_["ok"][2]
          and 'id="results-files"' in dg_["ok"][2])
    with open(os.path.join(ROOT, "bench", "compare.py"), encoding="utf-8") as f:
        check("generate: its noisy-runtime limit is compare.py's NOISY_SPREAD",
              f"NOISY_SPREAD = {gen.NOISY_SPREAD}\n" in f.read())
    outdir = os.path.join(work, "site")
    rc = gen.main(["--results", rpath, "--out", outdir, "--bench"] + benchfiles)
    check("generate: exits 0", rc == 0)
    pages = sorted(glob.glob(os.path.join(outdir, "**", "*.html"), recursive=True))
    check("generate: index and one page per program",
          sorted(os.path.relpath(p, outdir) for p in pages)
          == ["index.html", "p/coremark.html", "p/evil.html", "p/fib.html"])
    text = {os.path.relpath(p, outdir): open(p, encoding="utf-8").read() for p in pages}
    allt = "\n".join(text.values())
    check("generate: no tool string reaches the page unescaped",
          "<script" not in allt and "alert(\"x\")" not in allt and "&lt;script&gt;" in text["p/evil.html"])
    check("generate: every page is escaped, including the index's toolchain notes",
          "&lt;script&gt;" in text["index.html"] and "<script" not in text["index.html"])
    check("generate: an upstream that is not https is not a link", 'href="javascript' not in allt)
    tags = re.findall(r"<(?:link|script|img|iframe|object|embed|form)\b[^>]*>", allt)
    check("generate: no script, frame or form, and every stylesheet and image is local",
          tags and all((t.startswith("<link") and re.search(r'href="(\.\./)?static/', t))
                       or (t.startswith("<img") and re.search(r'src="(\.\./)?static/', t)) for t in tags))
    check("generate: a content security policy without scripts",
          all("default-src 'none'" in t and "script-src" not in t for t in text.values()))
    csp_ = re.search(r'http-equiv="Content-Security-Policy" content="([^"]*)"', text["index.html"]).group(1)
    with open(os.path.join(ROOT, "docs", "TRACKER.md"), encoding="utf-8") as f:
        tdoc_ = re.sub(r"\s+", " ", f.read())
    check("docs/TRACKER.md: the documented content security policy is the generated one",
          f"(`{csp_}`" in tdoc_ and "img-src 'self'" in csp_)
    check("generate: the arena and chota are credited",
          "Lean Kernel Arena" in text["index.html"] and "LICENSE-chota.txt" in text["index.html"])
    check("generate: the banner heads the index (local, sized, with alt text), not the program pages",
          re.search(r'<img class="banner" src="static/banner\.webp" width="1200" height="400" '
                    r'alt="Software tracker banner">', text["index.html"])
          and not any("banner.webp" in t for k, t in text.items() if k != "index.html")
          and os.path.getsize(os.path.join(outdir, "static", "banner.webp")) < 300_000)
    check("generate: static files copied",
          all(os.path.isfile(os.path.join(outdir, "static", f)) for f in gen.STATIC)
          and os.path.isfile(os.path.join(outdir, ".nojekyll")))
    check("generate: clang columns explained when clang is missing", "clang: unavailable during collection" in text["index.html"])
    check("generate: the varargs-defs unblocker is listed with its plan link",
          'id="u-varargs-defs"' in text["index.html"] and "PLAN.md#milestones" in text["index.html"])
    check("generate: an unmapped frontend code goes to the frontend unblocker", 'id="u-frontend"' in text["index.html"])
    check("generate: repeats count in the diagnostics", re.search(r'<td class="num">3</td>', text["p/evil.html"]))
    check("generate: a compiled program shows a compile time ratio",
          re.search(r"<td class=\"num\">2\.00×</td>", text["index.html"]) is not None)
    check("generate: the gcc baselines from bench/results are shown on a benchmark page",
          "coremark" in text["p/coremark.html"] and re.search(r"\d+ B", text["p/coremark.html"]))
    check("generate: CompCert appears nowhere", "compcert" not in allt.lower())
    check("generate: host runtimes on the index and the program page, labelled as the collection host's",
          re.search(r'<td class="num"><a href="p/fib\.html#host-measured">1\.50×</a></td>', text["index.html"]) is not None
          and "<h2>Host runtime</h2>" in text["p/fib.html"] and "300 ms" in text["p/fib.html"]
          and all(gen.HOST_NOTE in text[k] for k in ("index.html", "p/fib.html"))
          and "<h2>Host runtime</h2>" not in text["p/evil.html"])
    fibrow_ = re.search(r'(?s)<a href="p/fib.html">.*?</tr>', text["index.html"])
    cmrow_ = re.search(r'(?s)<a href="p/coremark.html">.*?</tr>', text["index.html"])
    fib_sum_ = gen.load_theorems()["fib"]["summary"]
    check("generate: the Theorem column: fib's summary, not the Lean text, on the index; on its page the summary,"
          " the C statement's text, both statements and the proofs named, and what the theorem is about;"
          " no theorem for a program with no row",
          fibrow_ is not None and f'<td class="thm"><span class="summary">{html.escape(fib_sum_)}</span>' in fibrow_.group(0)
          and "<code" not in fibrow_.group(0) and "proofs named" not in fibrow_.group(0)
          and fib_sum_ in html.unescape(text["p/fib.html"])
          and '<code class="fact">def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece &#x27;\\n&#x27; 38 &quot;39088169&quot;))</code>' in text["p/fib.html"]
          and all(f"<code>{n}</code>" in text["p/fib.html"] for n in ("CSpec", "MachineSpec"))
          and "proofs named: c_spec, machine_spec" in text["p/fib.html"]
          and cmrow_ is not None and 'class="thm"' not in cmrow_.group(0)
          and "About the unit recorded in <code>TrackerTheorems/Fib/Program.lean</code>" in text["p/fib.html"]
          and "<th>Theorem</th>" not in text["p/coremark.html"])
    thm_ = dict(file="F.lean", ast="P.lean", proofs=[], statements=[("S", 3, 4), ("M", 6, 7)], rev="abc1234",
                summary="Line 3 is <x>", fact="def S : Prop := True")
    cell_ = gen.theorem_cell(thm_, {"commit": "abc1234"}, "https://github.com/o/r")
    cell2_ = gen.theorem_cell(thm_, {"commit": "def5678"}, "https://github.com/o/r")
    cellp_ = gen.theorem_cell(dict(thm_, proofs=["s", "m"]), {"commit": "abc1234"}, "https://github.com/o/r")
    pagep_ = gen.theorem_cell(dict(thm_, proofs=["s", "m"]), {"commit": "abc1234"}, "https://github.com/o/r",
                              page=True)
    page0_ = gen.theorem_cell(thm_, {"commit": "abc1234"}, "https://github.com/o/r", page=True)
    check("theorem_cell: the summary (escaped) is the link to the C statement's lines, only at the revision the"
          " lines were read at; no Lean text on the index; a row with no proof named says so; a dash for none",
          cell_.startswith('<td class="thm"><a class="summary" href="https://github.com/o/r/blob/abc1234/F.lean#L3-L4">Line 3 is'
                           " &lt;x&gt;</a>")
          and "no proof named yet" in cell_ and "L6-L7" not in cell_ and "<code" not in cell_
          and cellp_ == '<td class="thm"><a class="summary" href="https://github.com/o/r/blob/abc1234/F.lean#L3-L4">Line 3 is'
                        " &lt;x&gt;</a></td>"
          and "href" not in cell2_ and "Line 3 is &lt;x&gt;" in cell2_ and gen.theorem_cell(None, {}, "") == "<td>—</td>"
          and "not at the published revision" in cell2_ and "not at the published revision" not in cell_
          and 'href="https://github.com/o/r/blob/abc1234/F.lean#L6-L7"><code>M</code>' in pagep_
          and 'href="https://github.com/o/r/blob/abc1234/F.lean#L3-L4"><code>S</code>' in pagep_
          and '<code class="fact">def S : Prop := True</code>' in pagep_ and "proofs named: s, m" in pagep_
          and "no proof named yet" in page0_ and "<code>S</code>" in page0_ and "<code>M</code>" in page0_)
    # theorems.toml's summary is required, one line, and bounded: a row
    # without one, or with a multi-line, padded or too long one, is refused
    # by the shared loader (theoremrows.py) and so by generate.py.
    import theoremrows
    # The fixtures are the committed rows, parsed, changed and written
    # back as tests/run.sh's theorems area writes them (json.dumps of each
    # value, not escaping non-ASCII), so a reformatted table changes nothing.
    trows0_ = tomlsubset.load(gen.THEOREMS)["theorem"]
    def ttoml_(rows_):
        return "\n".join("[[theorem]]\n" + "".join(f"{k} = {json.dumps(v, ensure_ascii=False)}\n"
                                                    for k, v in r_.items()) for r_ in rows_)
    def trows_(rows_):
        d_ = tempfile.mkdtemp(prefix="vcc-tracker-thm-", dir=work)
        p_ = os.path.join(d_, "theorems.toml")
        with open(p_, "w", encoding="utf-8") as f:
            f.write(ttoml_(rows_))
        try:
            theoremrows.load(p_, os.path.join(ROOT, "scripts", "tracker", "programs.toml"))
            tr_ = None
        except ValueError as e:
            tr_ = str(e)
        try:
            gen.load_theorems(p_)
            tg_ = None
        except gen.DataError as e:
            tg_ = str(e)
        return tr_, tg_
    def with_sum_(v_):
        return [dict(trows0_[0], summary=v_)] + trows0_[1:]
    no_sum_ = trows_([{k: v for k, v in trows0_[0].items() if k != "summary"}] + trows0_[1:])
    bad_sums_ = [trows_(with_sum_(v_)) for v_ in ("line one\nline two", " padded", "padded ", "a\tb", "", "x" * 121, 3)]
    good_sums_ = [trows_(with_sum_(v_)) for v_ in ("x" * 120, "\U0001d45b moves", "Line 38 is 39088169")]
    with open(os.path.join(ROOT, "tests", "run.sh"), encoding="utf-8") as f:
        runsh_ = f.read()
    check("theorems.toml: a row with no summary, or a summary of two lines, padded at either end, with a tab, empty,"
          " over 120 characters or not a string, is refused (theoremrows and generate.py); 120 characters and a"
          " supplementary-plane character, written as tests/run.sh writes them, are accepted",
          trows_(trows0_) == (None, None)
          and no_sum_[0] is not None and "a row has the keys" in no_sum_[0] and "summary" in no_sum_[0]
          and no_sum_[1] is not None
          and all(r_[0] is not None and "summary must be" in r_[0] and r_[1] is not None for r_ in bad_sums_)
          and all(r_ == (None, None) for r_ in good_sums_)
          and runsh_.count("json.dumps(v, ensure_ascii=False)") == 6 and "json.dumps(v)}" not in runsh_)
    # The row fields of the generalised statements (docs/design/TRACKER-THEOREMS.md
    # section 3.6): world, libc, math and fact.
    def with_(**kv_):
        r_ = dict(trows0_[0])
        for k_, v_ in kv_.items():
            if v_ is None:
                r_.pop(k_, None)
            else:
                r_[k_] = v_
        return [r_] + trows0_[1:]
    a0_ = trows0_[0]["ast"]
    good_rows_ = [trows_(with_(**kv_))[0] for kv_ in (
        dict(world="TrackerTheorems/Fib/World.lean", libc=["putchar", "memset"]),
        dict(libc=["putchar"]), dict(math="TrackerTheorems/Probe/Math.lean", fact="fact"))]
    bad_rows_ = [(trows_(with_(**kv_))[0], want_) for kv_, want_ in (
        (dict(ast=[a0_]), "bad ast"), (dict(ast=3), "bad ast"),
        (dict(libc=["putchar", "memset"]), "putchar only"),
        (dict(world="TrackerTheorems/Fib/World.lean", libc=["putchar", "putchar"]), "libc must be"),
        (dict(world="TrackerTheorems/Fib/World.lean", libc=["printk"]), "libc must be"),
        (dict(world="TrackerTheorems/Fib/World.lean", libc=[]), "libc must be"),
        (dict(math="TrackerTheorems/Probe/Math.lean", fact=None), "math and fact"),
        (dict(fact="fact", math=None), "math and fact"),
        (dict(math="TrackerTheorems/Probe/Math.lean", fact="1x"), "bad fact"),
        (dict(world=trows0_[0]["file"]), "is also"), (dict(math=trows0_[1]["ast"], fact="fact"), "is also"),
        (dict(ast=trows0_[1]["ast"]), "is also"), (dict(extra=1), "a row has the keys"))]
    check("theorems.toml: ast is one .lean path; world, libc (LIBFNS, distinct; putchar only without a world), and"
          " math with fact are optional; no module is named twice over the table (theoremrows)",
          all(r_ is None for r_ in good_rows_)
          and all(r_ is not None and want_ in r_ for r_, want_ in bad_rows_))
    # A general row (kind = "general"): one or two statements, none of a
    # sample row's proofs, world, libc, math and fact; not on the page.
    # The rows are selected by program and kind, not by position.
    gsrc_ = next(r_ for r_ in trows0_ if r_.get("kind", "sample") == "sample")
    gprog_ = gsrc_["program"]
    gkind0_ = {r_["program"]: r_.get("kind", "sample") for r_ in trows0_}
    gen0_ = {k_: v_ for k_, v_ in gsrc_.items() if k_ not in ("proofs", "world", "libc", "math", "fact")}
    def with_gen_(**kv_):
        return [dict(dict(gen0_, kind="general"), **kv_) if r_ is gsrc_ else r_ for r_ in trows0_]
    good_gen_ = [trows_(with_gen_(**kv_)) for kv_ in ({}, dict(statements=gsrc_["statements"][:1]))]
    bad_gen_ = [(trows_(with_gen_(**kv_))[0], want_) for kv_, want_ in (
        (dict(kind="sample"), "kind, if given, is 'general'"), (dict(kind=1), "kind, if given"),
        (dict(proofs=gsrc_["statements"]), "a general row has no proofs"),
        (dict(world="TrackerTheorems/Fib/World.lean"), "a general row has no world"),
        (dict(libc=["putchar"]), "a general row has no libc"),
        (dict(math="TrackerTheorems/Probe/Math.lean", fact="fact"), "a general row has no math, fact"),
        (dict(math="TrackerTheorems/Probe/Math.lean"), "a general row has no math ("),
        (dict(fact="fact"), "a general row has no fact ("),
        (dict(statements=[]), "1 or 2 distinct Lean names"), (dict(statements=["A", "B", "C"]), "1 or 2 distinct"),
        (dict(statements=["1x"]), "1 or 2 distinct"), (dict(statements=["A", "A"]), "1 or 2 distinct"))]
    # A sample row and a general row of the same program, beside each
    # other: refused (theoremrows: no two rows share a program).
    mix_ = trows_(trows0_ + [dict(gen0_, kind="general", namespace="TrackerTheorems.MixGeneral",
                                  ast="TrackerTheorems/MixGeneral/Program.lean",
                                  file="TrackerTheorems/MixGeneral/Spec.lean")])[0]
    gp_ = os.path.join(tempfile.mkdtemp(prefix="vcc-tracker-thm-", dir=work), "theorems.toml")
    with open(gp_, "w", encoding="utf-8") as f:
        f.write(ttoml_(with_gen_()))
    gl_ = theoremrows.load(gp_, os.path.join(ROOT, "scripts", "tracker", "programs.toml"))
    glg_ = [r_ for r_ in gl_ if r_["program"] == gprog_]
    gls_ = [r_ for r_ in gl_ if r_["program"] != gprog_]
    gpage_ = gen.load_theorems(gp_)
    check("theorems.toml: a general row (kind \"general\") has one or two distinct statements and none of proofs, world, libc,"
          " math and fact, and any other kind is refused (theoremrows); generate.py shows no general row",
          all(r_ == (None, None) for r_ in good_gen_)
          and all(r_ is not None and want_ in r_ for r_, want_ in bad_gen_)
          and mix_ is not None and "two rows share a program" in mix_
          and len(glg_) == 1 and glg_[0]["kind"] == "general" and glg_[0]["libc"] == []
          # The other rows keep their committed kinds (nauty-canonio is a
          # committed general row); the page shows each sample row and no
          # general row.
          and gls_ and all(r_["kind"] == gkind0_[r_["program"]] for r_ in gls_)
          and gprog_ not in gpage_
          and all((r_["program"] in gpage_) == (r_["kind"] == "sample") for r_ in gls_))
    # The statement lists' one grammar (scripts/list_grammar.py, through
    # externalrows.read_list, which theorem-proofs.py reads them with): fields separated by spaces and
    # tabs; a CRLF line end or a non-breaking space refused.
    import externalrows
    def rl_(text_):
        p_ = os.path.join(tempfile.mkdtemp(prefix="vcc-tracker-list-", dir=work), "list.txt")
        with open(p_, "w", encoding="utf-8", newline="") as f:
            f.write(text_)
        try:
            return externalrows.read_list(p_)
        except ValueError as e:
            return str(e)
    check("statement lists: fields separated by spaces and tabs are read; a CRLF line end, a non-breaking space or a"
          " name listed twice is refused (list_grammar.py through externalrows.read_list, theorem-proofs.py's reader)",
          rl_("# c\nM  N\n\tM2\tN2") == [("M", "N"), ("M2", "N2")]
          and "the lists' grammar refuses" in rl_("M N\r\n") and "the lists' grammar refuses" in rl_("M\u00a0N\n")
          and "listed twice" in rl_("M N\nM2 N\n"))
    sums0_ = {r_["program"]: r_["summary"] for r_ in trows0_}
    check("theorems.toml: fib's, hanoi's, cells', words' and records' summaries are Kim's (ledger 167)",
          sums0_.get("fib") == "Line 38 is 39088169" and sums0_.get("hanoi") == "27 discs take 134217727 moves"
          and sums0_.get("cells") == "First chain sums to 63042"
          and sums0_.get("words") == "Word checksum is 45442d69"
          and sums0_.get("records") == "Record checksum is a0ac0164")
    body_src_ = ("x\n/-- an example:\n```\ndef S : Prop := False\n```\n-/\ndef S : Prop /- := -/ :=\n/- a column-0 comment -/\n"
                 "  -- c\n  A  \"x  y\"\n\ndef T : Prop := True\n")
    sp_ = gen.statement_span(body_src_, "S", "x")
    check("statement_body: the statement from its def line, as written (spacing, comments and line breaks kept), not"
          " an example in its doc; a column-0 comment does not end it",
          gen.statement_body(body_src_, sp_[2], sp_[1])
          == "def S : Prop /- := -/ :=\n/- a column-0 comment -/\n  -- c\n  A  \"x  y\"")
    src_ = "\n".join(["/- a plain comment -/", "def S : Prop :=", "  True ∧", "", "    True", "", "/-- doc", "-/",
                       "def T : Prop :=", "  True", "theorem t : T := trivial"])
    lit_src_ = ('def S : Prop :=\n  P r#"a\n"#\n\ndef U : Prop :=\n  Q "b\n"\n\ntheorem t : S := x\n')
    sp1_, sp2_ = gen.statement_span(lit_src_, "S", "x"), gen.statement_span(lit_src_, "U", "x")
    check("statement_span: a multiline literal's closing line, at column 0, is the statement's, not the next item",
          sp1_ == (1, 3, 1) and sp2_ == (5, 7, 5)
          and gen.statement_body(lit_src_, sp1_[2], sp1_[1]) == 'def S : Prop :=\n  P r#"a\n"#')
    nb_src_ = "def S : Prop :=\n  True\n/-- A nearby definition -/ def T : Prop := False\n"
    nb2_src_ = "def S : Prop :=\n  True\n/- a\n-/ def T : Prop := False\n"
    amb_src_ = "def S : Prop :=\n/- c -/ True\n"
    try:
        gen.statement_span(amb_src_, "S", "x")
        amb_ok_ = False
    except gen.DataError:
        amb_ok_ = True
    check("statement_span: a column-0 comment then a command ends the statement; a column-0 comment then other"
          " code is refused as ambiguous",
          gen.statement_span(nb_src_, "S", "x") == (1, 2, 1) and gen.statement_span(nb2_src_, "S", "x") == (1, 2, 1)
          and amb_ok_)
    thf_ = {"fib": dict(bench=["fib"], src="f.c", src_sha="a" * 64, defs=["-DN=1"])}
    okp_ = dict(name="fib", bench=["fib"], units=["f.c"], unit_sha256=["a" * 64], defs=["-DN=1"], defs_redacted=False,
                build=dict(sources=[dict(repo="f.c", unit="f.c")], incs=[], defs=["-DN=1"], flags_str=False, libs=[],
                           gen=[], driver=[], driver_calls=None))
    check("theorem_of: a result built from the row's workloads, recorded source, source digest and defines, by the"
          " plain recipe, has its theorem; another program named alike, another source or digest, other defines,"
          " none recorded, no recorded build, or one with an include directory or FLAGS_STR, has none",
          gen.theorem_of(thf_, okp_) is not None
          and gen.theorem_of(thf_, dict(okp_, bench=[])) is None
          and gen.theorem_of(thf_, dict(okp_, units=["g.c"])) is None
          and gen.theorem_of(thf_, dict(okp_, name="hanoi")) is None
          and gen.theorem_of(thf_, dict(okp_, units=["./f.c"])) is not None
          and gen.theorem_of(thf_, dict(okp_, unit_sha256=["b" * 64])) is None
          and gen.theorem_of(thf_, dict(okp_, defs=["-DN=2"])) is None
          and gen.theorem_of(thf_, {k: v for k, v in okp_.items() if k != "defs"}) is None
          and gen.theorem_of(thf_, {k: v for k, v in okp_.items() if k != "build"}) is None
          and gen.theorem_of(thf_, dict(okp_, build=dict(okp_["build"], incs=[{"repo": "i"}]))) is None
          and gen.theorem_of(thf_, dict(okp_, build=dict(okp_["build"], flags_str=True))) is None)
    # A result whose defines were redacted (a host path in one) attaches no
    # theorem, though its shown defines equal the theorem's; collection
    # marks it so. A source spelled with '..' is refused by collection.
    rd_prog_ = collect.Program(dict(name="t", title="t", kind="classic", record="repo",
                                    root="scripts/tracker/classics", srcs=["fib.c"], defs=["-DROOT=/var/tmp/config"]),
                               None, "/c")
    rd_shown_, rd_flag_ = collect.published_defs(rd_prog_)
    rd_plain_ = collect.published_defs(collect.Program(dict(name="t", title="t", kind="classic", record="repo",
                                                            root="scripts/tracker/classics", srcs=["fib.c"],
                                                            defs=["-DN=1"]), None, "/c"))
    rd_thf_ = {"fib": dict(thf_["fib"], defs=rd_shown_)}
    rd_okp_ = dict(okp_, defs=rd_shown_, build=dict(okp_["build"], defs=rd_shown_))
    try:
        collect.Program(dict(name="t", title="t", kind="classic", record="repo", root="scripts/tracker/classics",
                             srcs=["alias/../fib.c"]), None, "/c")
        dd_err_ = None
    except SystemExit as e:
        dd_err_ = str(e)
    check("theorem_of: a result whose defines were redacted for publication, or that does not record whether they"
          " were (an older result), has no theorem, though its shown defines are the theorem's; collection refuses"
          " a source spelled with '..'",
          rd_shown_ == ["-DROOT=config"] and rd_flag_ is True and rd_plain_ == (["-DN=1"], False)
          and gen.theorem_of(rd_thf_, rd_okp_) is not None
          and gen.theorem_of(rd_thf_, dict(rd_okp_, defs_redacted=True)) is None
          # An older result, without the field, whose build records the
          # redaction: no theorem (round 8 P2-1).
          and gen.theorem_of(rd_thf_, dict({k: v for k, v in rd_okp_.items() if k != "defs_redacted"},
                                           build=dict(rd_okp_["build"], redacted=["-DROOT=config"]))) is None
          and gen.theorem_of(thf_, {k: v for k, v in okp_.items() if k != "defs_redacted"}) is None
          and gen.theorem_of(thf_, dict(okp_, defs_redacted=None)) is None
          and dd_err_ is not None and "has a '..' component" in dd_err_)
    # Every registered row attaches to its program's result as collect.py
    # records it (its real recipe, sources and digests, and the committed
    # module's metadata), not only the representative rows below.
    att_thms_ = gen.load_theorems()
    att_progs_ = theoremrows.programs(os.path.join(ROOT, "scripts", "tracker", "programs.toml"))
    # A fetched record's units are not in this test's bench cache (/c/bench),
    # so their digests are the committed module's (theorem-ast.py's checks
    # compare those with the record's files); a repository file's digest is
    # its own. The results file is a collection that verified its records
    # against this checkout's tests/MANIFEST.
    att_res_ = dict(inputs_checked=True, inputs=dict(manifest_sha256=br.sha256_file(br.manifest_path())))
    att_miss_ = []
    att_multi_ = []
    for n_ in att_thms_:
        ap_ = collect.Program(att_progs_[n_], br, "/c/bench")
        ae_defs_, ae_red_ = collect.published_defs(ap_)
        ae_b_ = ap_.describe()
        ae_mod_ = (att_thms_[n_].get("units") or {}).get("shas")
        if ae_mod_ is not None:
            att_multi_.append(n_)
        ae_shas_ = [ae_mod_[i_] if ae_mod_ is not None and "record" in s_ else collect.file_sha256(x_)
                    for i_, (x_, s_) in enumerate(zip(ap_.srcs, ae_b_["sources"]))]
        ae_ = dict(name=n_, kind=ap_.spec["kind"], record=ap_.record, bench=list(ap_.spec.get("bench", [])),
                   units=[collect.display_path(x_, ap_.roots) for x_ in ap_.srcs],
                   defs=ae_defs_, defs_redacted=ae_red_, unit_sha256=ae_shas_,
                   input_sha256=[collect.file_sha256(os.path.join(ROOT, x_)) for x_ in ap_.inputs],
                   build=ae_b_)
        if gen.theorem_of(att_thms_, ae_, att_res_) is None:
            att_miss_.append(n_)
    check(f"theorem_of: each of the {len(att_thms_)} registered rows (among them {len(att_multi_)} of several units)"
          " attaches to its program's result as collected",
          len(att_thms_) == len([r_ for r_ in theoremrows.load(os.path.join(ROOT, "scripts", "tracker", "theorems.toml"),
                                                               os.path.join(ROOT, "scripts", "tracker", "programs.toml"))
                                 if r_["kind"] != theoremrows.GENERAL])
          and len(att_thms_) > 0 and "nauty-canon16" in att_multi_ and att_miss_ == [])
    if att_miss_:
        print(f"  not attached: {att_miss_}")
    thr_ = {"rgb": dict(bench=None, src="c/rgb.c", src_sha="a" * 64, defs=[])}
    # As collect.py records a build of this repository's c/rgb.c (source()).
    bld_ = dict(sources=[dict(repo="c/rgb.c", unit="c/rgb.c")], incs=[], defs=[], flags_str=False, libs=[], gen=[],
                driver=[], driver_calls=None)
    okr_ = dict(name="rgb", kind="classic", bench=[], record="repo", units=["c/rgb.c"], unit_sha256=["a" * 64],
                defs=[], defs_redacted=False, build=bld_)
    check("theorem_of: a repository-source classic's result (no workload, record repo) of the recorded source,"
          " digest and no defines, built by the plain recipe, has its theorem; one with a workload, another record"
          " or kind, defines (the result's or its build's), include directories, libraries, a generation step, a"
          " driver, a recipe field not recorded, a source from outside the repository, another source or digest,"
          " or none recorded, has none",
          gen.theorem_of(thr_, okr_) is not None
          and gen.theorem_of(thr_, dict(okr_, bench=["rgb"])) is None
          and gen.theorem_of(thr_, dict(okr_, record="zlib")) is None
          and gen.theorem_of(thr_, dict(okr_, kind="software")) is None
          and gen.theorem_of(thr_, {k: v for k, v in okr_.items() if k != "record"}) is None
          and gen.theorem_of(thr_, dict(okr_, defs=["-DN=1"])) is None
          and gen.theorem_of(thr_, dict(okr_, units=["c/other.c"])) is None
          and gen.theorem_of(thr_, dict(okr_, unit_sha256=["b" * 64])) is None
          and gen.theorem_of(thr_, {k: v for k, v in okr_.items() if k != "bench"}) is None
          and gen.theorem_of(thr_, {k: v for k, v in okr_.items() if k != "build"}) is None
          and all(gen.theorem_of(thr_, dict(okr_, build=dict(bld_, **{f: x}))) is None
                  for f, x in (("incs", [{"repo": "sdk"}]), ("libs", ["-lm"]), ("gen", [{"repo": "g.sh"}]),
                               ("flags_str", True), ("driver", [{"repo": "d.c"}]), ("driver_calls", "x"),
                               ("defs", ["-DN=1"]),
                               ("sources", [dict(other="rgb.c", unit="c/rgb.c")]),
                               ("sources", [dict(repo="c/x.c", unit="c/rgb.c")]),
                               ("sources", [dict(repo="c/rgb.c", unit="c/rgb.c"), dict(repo="c/x.c", unit="c/x.c")])))
          and all(gen.theorem_of(thr_, dict(okr_, build={k: v for k, v in bld_.items() if k != f})) is None
                  for f in bld_))
    # A workload row's theorem is not a repository classic's: Fib's with no
    # workload, though every other field (its plain recipe too) is its own.
    fbld_ = dict(bld_, sources=[dict(repo="f.c", unit="f.c")], defs=["-DN=1"])
    check("theorem_of: a workload row's theorem is not shown for a result of no workload built by the plain recipe",
          gen.theorem_of(thf_, dict(okp_, kind="classic", record="repo", build=fbld_)) is not None
          and gen.theorem_of(thf_, dict(okp_, kind="classic", bench=[], record="repo", build=fbld_)) is None)
    # theorem-proofs.py's verdicts that need no Lean: a proved row needs its
    # math module and fact, and its program to be linked and run (a bench
    # workload is linked); a libc listing a function with no contract in
    # this revision is refused, a draft's too.
    import importlib.util
    tps_ = importlib.util.spec_from_file_location("theorem_proofs_", os.path.join(ROOT, "scripts", "tracker",
                                                                                 "theorem-proofs.py"))
    tpm_ = importlib.util.module_from_spec(tps_)
    tps_.loader.exec_module(tpm_)
    tpr_ = dict(program="g", namespace="TrackerTheorems.G", ast="TrackerTheorems/Fib/Program.lean",
                file="TrackerTheorems/G/Spec.lean", statements=["CSpec", "MachineSpec"], proofs=["c", "m"],
                libc=["putchar"], math="TrackerTheorems/G/Math.lean", fact="fact")
    tpo_ = [tpm_.row_verdicts({k: v for k, v in tpr_.items() if k not in ("math", "fact")}, dict(run=True, link=True)),
            tpm_.row_verdicts(tpr_, dict(run=False)),
            tpm_.row_verdicts(tpr_, dict(run=True, link=False)),
            tpm_.row_verdicts(dict(tpr_, libc=["putchar", "memset"]), dict(run=True, link=True)),
            tpm_.row_verdicts(dict(tpr_, proofs=[], libc=["strlen"]), dict(run=True, link=True)),
            tpm_.row_verdicts(dict(tpr_, proofs=[], libc=["putchar", "free"], world="TrackerTheorems/G/World.lean"),
                              dict(run=True, link=True))]
    check("theorem-proofs: a proved row without math and fact, a program not run, or run without link, a libc"
          " listing a function with no contract in this revision (a draft too), and one listing free without"
          " malloc, are a FAIL of both statements; a bench workload is linked",
          all([v_[0] for v_ in t_] == ["FAIL", "FAIL"] for t_ in tpo_)
          and "math" in tpo_[0][0][3] and "not linked and run" in tpo_[1][0][3] and "not linked and run" in tpo_[2][0][3]
          and "memset, with no contract" in tpo_[3][0][3] and "strlen, with no contract" in tpo_[4][0][3]
          and "free without malloc" in tpo_[5][0][3]
          and tpm_.runnable(dict(run=True, bench=["fib"])))
    # Each function this revision gives a contract is registered, not
    # only absent from the refusal's wording: a draft (no proofs) listing it,
    # with a world (as the row loader asks of a libc other than putchar's) and
    # Lean's pair probe accepting the row (stubbed), is a SKIP of both
    # statements, where a putchar-only list would refuse it as having no
    # contract.
    saved_lo_, saved_rp_ = tpm_.lean_output, tpm_.run_probe
    tpm_.run_probe = lambda text_: ("", None)
    tpm_.lean_output = lambda text_: (0, "PROBE-PAIR-OK\n")
    try:
        tpd_ = {f_: tpm_.row_verdicts(dict(tpr_, proofs=[], libc=["putchar", *f_.split()],
                                           world="TrackerTheorems/G/World.lean"),
                                     dict(run=True, link=True))
                for f_ in ("printf", "puts", "fputs", "malloc", "malloc free")}
    finally:
        tpm_.lean_output, tpm_.run_probe = saved_lo_, saved_rp_
    check("theorem-proofs: a draft listing printf, puts, fputs or malloc, or malloc and free (each with putchar),"
          " is a SKIP of both statements, not a refusal for a function with no contract",
          all([v_[0] for v_ in t_] == ["SKIP", "SKIP"] and all(v_[3] is None for v_ in t_) for t_ in tpd_.values()))
    # getchar (section 4.6): a draft listing it, whose programs.toml row has
    # a committed stdin file, is a SKIP of both statements, and the pair
    # probe is given that file's bytes (its hexadecimal digits and SHA-256)
    # to compare with the world's stdin; a row with no stdin file is given
    # none, and the probe refuses a world with one. Refused before Lean
    # (neither the math closure's probe nor the pair probe runs, counted
    # around each refusal): getchar with no stdin file, a stdin file
    # without getchar, getchar beside fputs, and a stdin that is absolute,
    # climbs out with '..', or is missing.
    wc_in_ = "scripts/tracker/classics/wc.input"
    wc_bytes_ = subprocess.run(["git", "-C", ROOT, "show", f"HEAD:{wc_in_}"], stdout=subprocess.PIPE,
                               check=True).stdout
    gq_ = dict(run=True, link=True, stdin=wc_in_)
    gr_ = dict(tpr_, proofs=[], libc=["getchar", "printf"], world="TrackerTheorems/G/World.lean")
    texts_, probes_ = [], []
    saved_lo_, saved_rp_ = tpm_.lean_output, tpm_.run_probe
    tpm_.run_probe = lambda text_: (probes_.append(text_), ("", None))[1]
    tpm_.lean_output = lambda text_: (texts_.append(text_), (0, "PROBE-PAIR-OK\n"))[1]

    def before_lean_(r_, q_):
        """The verdicts of the row, and whether no probe ran for them."""
        n_ = (len(texts_), len(probes_))
        v_ = tpm_.row_verdicts(r_, q_)
        return v_, (len(texts_), len(probes_)) == n_
    # The stdin file is read from git, at HEAD, in a scratch repository
    # with a tracked control file (in/fixture1.input): refused before Lean,
    # a tracked symbolic link to a file outside the repository and one to
    # an untracked file inside it, an untracked file named
    # in/fixture[1].input (a glob that matches the control file), and an
    # untracked file; the control file, whose checkout bytes were edited
    # after the commit, is given its committed bytes.
    gs_ = tempfile.mkdtemp(prefix="vcc-stdin-git-", dir=os.environ.get("TMPDIR") or "/var/tmp")
    try:
        gok_ = tpm_.row_verdicts(gr_, gq_)
        n_probes_ = len(probes_)
        gnone_ = tpm_.row_verdicts(dict(tpr_, proofs=[]), dict(run=True, link=True))
        gbad_ = [before_lean_(dict(gr_, libc=["getchar"]), dict(run=True, link=True)),
                 before_lean_(dict(gr_, libc=["printf"]), gq_),
                 before_lean_(dict(gr_, libc=["getchar", "fputs"]), gq_),
                 before_lean_(gr_, dict(gq_, stdin=os.path.join(ROOT, wc_in_))),
                 before_lean_(gr_, dict(gq_, stdin="scripts/../scripts/tracker/classics/wc.input")),
                 before_lean_(gr_, dict(gq_, stdin="scripts/tracker/classics/no-such.input"))]
        n_texts_ = len(texts_)
        # Spellings of wc's committed file with redundant '/' and '.'
        # components read its committed bytes; one ending in '/' or '/.'
        # is refused before Lean.
        gspell_ = []
        for x_ in ("./" + wc_in_, wc_in_.replace("/", "//", 1), wc_in_.replace("/", "/./", 1)):
            gspell_.append((tpm_.row_verdicts(gr_, dict(gq_, stdin=x_)), texts_[-1]))
        gtrail_ = [before_lean_(gr_, dict(gq_, stdin=wc_in_ + x_)) for x_ in ("/", "/.")]
        # A missing path with a line feed is reported on one line.
        gnl_ = before_lean_(gr_, dict(gq_, stdin="missing\npart.input"))
        grepo_ = os.path.join(gs_, "repo")
        os.makedirs(os.path.join(grepo_, "in"))
        for fn_, b_ in ((os.path.join(gs_, "outside.input"), b"outside"),
                        (os.path.join(grepo_, "in", "fixture1.input"), b"committed"),
                        (os.path.join(grepo_, "in", "fixture[1].input"), b"untracked glob"),
                        (os.path.join(grepo_, "in", "untracked.input"), b"untracked"),
                        (os.path.join(grepo_, "in", "lit[1].input"), b"literal"),
                        (os.path.join(grepo_, "in", "empty.input"), b""),
                        (os.path.join(grepo_, "in", "a\u2028b.input"), b"sep")):
            with open(fn_, "wb") as f_:
                f_.write(b_)
        os.chmod(os.path.join(grepo_, "in", "empty.input"), 0o755)
        os.symlink("lit[1].input", os.path.join(grepo_, "in", "l\x85.input"))
        os.symlink(os.path.join("..", "..", "outside.input"), os.path.join(grepo_, "in", "out.input"))
        os.symlink("untracked.input", os.path.join(grepo_, "in", "inner.input"))
        genv_ = dict(os.environ, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
        for a_ in (["init", "-q"], ["add", "--", "in/fixture1.input", "in/out.input", "in/inner.input",
                                           "in/lit[1].input", "in/empty.input", "in/a\u2028b.input", "in/l\x85.input"],
                   ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "-m", "fixtures"]):
            subprocess.run(["git", "-C", grepo_] + a_, check=True, env=genv_, stdout=subprocess.DEVNULL)
        # A replacement object for in/lit[1].input's blob, which the
        # checker ignores (git --no-replace-objects).
        grb_ = subprocess.run(["git", "-C", grepo_, "hash-object", "-w", "--stdin"], input=b"replaced", check=True,
                              env=genv_, stdout=subprocess.PIPE).stdout.decode().strip()
        glo_ = subprocess.run(["git", "-C", grepo_, "rev-parse", "HEAD:in/lit[1].input"], check=True, env=genv_,
                              stdout=subprocess.PIPE).stdout.decode().strip()
        subprocess.run(["git", "-C", grepo_, "replace", glo_, grb_], check=True, env=genv_)
        with open(os.path.join(grepo_, "in", "fixture1.input"), "wb") as f_:
            f_.write(b"edited")
        saved_repo_ = tpm_.REPO
        tpm_.REPO = grepo_
        try:
            ggit_ = [before_lean_(gr_, dict(gq_, stdin=x_))
                     for x_ in ("in/out.input", "in/inner.input", "in/fixture[1].input", "in/untracked.input")]
            gedit_ = tpm_.row_verdicts(gr_, dict(gq_, stdin="in/fixture1.input"))
            gedit_text_ = texts_[-1]
            # Accepted: a committed file whose name holds brackets, with
            # its own bytes, and an empty executable file (mode 100755),
            # as an empty stdin. A path with a line separator is shown
            # escaped, on one line: a file without getchar, a symbolic
            # link.
            glit_ = (tpm_.row_verdicts(gr_, dict(gq_, stdin="in/lit[1].input")), texts_[-1])
            gempty_ = (tpm_.row_verdicts(gr_, dict(gq_, stdin="in/empty.input")), texts_[-1])
            gsep_ = [before_lean_(dict(gr_, libc=["printf"]), dict(gq_, stdin="in/a\u2028b.input")),
                     before_lean_(gr_, dict(gq_, stdin="in/l\x85.input"))]
        finally:
            tpm_.REPO = saved_repo_
    finally:
        tpm_.lean_output, tpm_.run_probe = saved_lo_, saved_rp_
        shutil.rmtree(gs_, ignore_errors=True)
    check("theorem-proofs: a getchar draft with a committed stdin file is a SKIP of both statements, its probe"
          " comparing the world's stdin with the file's bytes; a row with no stdin file is probed for none",
          [v_[0] for v_ in gok_] == ["SKIP", "SKIP"] and [v_[0] for v_ in gnone_] == ["SKIP", "SKIP"]
          and n_texts_ == 2 and n_probes_ >= 1 and f'got == "{wc_bytes_.hex()}"' in texts_[0]
          and hashlib.sha256(wc_bytes_).hexdigest() in texts_[0] and "Option.some 2" in texts_[0]
          and "sd.isAppOf ``Option.none" in texts_[1] and wc_bytes_.hex() not in texts_[1])
    check("theorem-proofs: getchar without a stdin file, a stdin file without getchar, getchar beside fputs, and a"
          " stdin that is absolute, has '..' or is missing are a FAIL of both statements, before Lean",
          all([v_[0] for v_ in t_] == ["FAIL", "FAIL"] and nl_ for t_, nl_ in gbad_)
          and "has no stdin file" in gbad_[0][0][0][3] and "does not list getchar" in gbad_[1][0][0][3]
          and "beside fputs" in gbad_[2][0][0][3] and "not a relative path" in gbad_[3][0][0][3]
          and "not a relative path" in gbad_[4][0][0][3]
          and "not a file committed at this repository's HEAD" in gbad_[5][0][0][3])
    check("theorem-proofs: a stdin file is HEAD's regular blob, read from git: a tracked symbolic link (out of the"
          " repository, or to an untracked file in it), an untracked file whose name is a glob matching a tracked"
          " one, and an untracked file are a FAIL of both statements before Lean; an edited checkout is probed"
          " with the committed bytes",
          all([v_[0] for v_ in t_] == ["FAIL", "FAIL"] and nl_ for t_, nl_ in ggit_)
          and all("is a symbolic link at this repository's HEAD" in ggit_[k_][0][0][3] for k_ in (0, 1))
          and all("not a file committed at this repository's HEAD" in ggit_[k_][0][0][3] for k_ in (2, 3))
          and [v_[0] for v_ in gedit_] == ["SKIP", "SKIP"]
          and f'got == "{b"committed".hex()}"' in gedit_text_ and b"edited".hex() not in gedit_text_
          and hashlib.sha256(b"committed").hexdigest() in gedit_text_)
    one_line_ = lambda why_: len(why_.splitlines()) == 1
    check("theorem-proofs: a stdin path with redundant '/' and '.' components reads the committed file's bytes, one"
          " ending in '/' or '/.' is refused before Lean; a bracketed name committed is read literally, its"
          " replacement object ignored, and an empty executable file is an empty stdin",
          all([v_[0] for v_ in t_] == ["SKIP", "SKIP"] and f'got == "{wc_bytes_.hex()}"' in x_ for t_, x_ in gspell_)
          and all([v_[0] for v_ in t_] == ["FAIL", "FAIL"] and nl_ and "ends in '/' or '/.'" in t_[0][3]
                  for t_, nl_ in gtrail_)
          and [v_[0] for v_ in glit_[0]] == ["SKIP", "SKIP"] and f'got == "{b"literal".hex()}"' in glit_[1]
          and b"replaced".hex() not in glit_[1]
          and [v_[0] for v_ in gempty_[0]] == ["SKIP", "SKIP"] and 'got == ""' in gempty_[1]
          and "(0 bytes, SHA-256 " + hashlib.sha256(b"").hexdigest() in gempty_[1])
    check("theorem-proofs: a stdin path's line separators are shown escaped, each refusal on one line (a missing"
          " file, one without getchar, a symbolic link)",
          all([v_[0] for v_ in t_] == ["FAIL", "FAIL"] and nl_ and one_line_(t_[0][3])
              for t_, nl_ in [gnl_] + gsep_)
          and "missing\\x0apart.input is not a file committed" in gnl_[0][0][3]
          and "in/a\\u2028b.input, and the row's libc does not list getchar" in gsep_[0][0][0][3]
          and "in/l\\x85.input is a symbolic link" in gsep_[1][0][0][3])
    # The probe's messages naming the stdin path are whole Lean string
    # literals, in theorem-ast.py's escapes: a path with '"', a backslash
    # and braces is written escaped, and reads back as itself.
    tas_q_ = importlib.util.spec_from_file_location("theorem_ast_q_", os.path.join(ROOT, "scripts", "tracker",
                                                                                 "theorem-ast.py"))
    tam_q_ = importlib.util.module_from_spec(tas_q_)
    tas_q_.loader.exec_module(tam_q_)
    qpath_ = 'in/a "b" \\x{c}.input'
    qtext_ = tpm_.pair_text(gr_, "TrackerTheorems.Fib.Program", ["TrackerTheorems"], "TrackerTheorems.G.World",
                            gr_["libc"], None, (qpath_, b"ab"))
    qlits_ = [ln_.strip()[len("throwError (toMessageData "):-1] for ln_ in qtext_.splitlines()
              if ln_.strip().startswith("throwError (toMessageData ")]
    qsamples_ = [qpath_, "tab\there\nnl \x7f ext" + "ern {x}"]
    check("theorem-proofs: the probe's messages naming the stdin path are Lean string literals that read back as"
          " the message, the path's quotes, backslash and braces included",
          [tam_q_.lean_unstring(l_) for l_ in qlits_]
          == ["PROBE-PAIR-FAIL the world has no stdin, and the row's programs.toml row has the stdin file " + qpath_,
              "PROBE-PAIR-FAIL the world's stdin is not the bytes of the row's stdin file " + qpath_
              + f" (2 bytes, SHA-256 {hashlib.sha256(b'ab').hexdigest()})"]
          and qpath_ not in qtext_
          and all(tpm_.lean_string(x_) == tam_q_.lean_string(x_) for x_ in qsamples_))
    # A bench row is linked only if it resolves to one bench workload:
    # `bench = []`, two workloads or an unknown one builds no linked
    # program, and is a FAIL of both statements as not run.
    tpb_ = [dict(run=True, bench=[]), dict(run=True, bench=["fib", "hanoi"]), dict(run=True, bench=["no-such"]),
            dict(run=True, bench="fib"), dict(run=True, bench=[], link=True)]
    check("theorem-proofs: a bench row that is not one known workload (bench = [], two, an unknown one, not a"
          " list, even with link = true) is not linked and run",
          not any(tpm_.runnable(q_) for q_ in tpb_)
          and all([v_[:1] for v_ in tpm_.row_verdicts(tpr_, q_)] == [("FAIL",), ("FAIL",)]
                  and "not linked and run" in tpm_.row_verdicts(tpr_, q_)[0][3] for q_ in tpb_))
    # A row whose module check was a SKIP (theorem-ast.py) is passed with
    # --skip: its statements are a SKIP, not checked (no Lean runs).
    sk_rows_ = tpm_.load_rows(tpm_.THEOREMS)
    sk_buf_ = io.StringIO()
    with contextlib.redirect_stdout(sk_buf_):
        sk_rc_ = tpm_.main([x_ for r_ in sk_rows_ for x_ in ("--skip", r_["program"])])
    sk_lines_ = sk_buf_.getvalue().splitlines()
    check("theorem-proofs: each statement of a row passed with --skip (its module check a SKIP) is a SKIP, unchecked",
          sk_rc_ == 0 and len(sk_lines_) == sum(len(r_["statements"]) for r_ in sk_rows_)
          and all(l_.startswith("SKIP ") and "its program module's check (theorem-ast.py) was a SKIP" in l_
                  for l_ in sk_lines_))
    # Lean's exit status is kept: a nonzero exit is accepted only when
    # every error it reports is a tagged rejection of a check (which fails
    # its own verdict, the sibling's PASS kept); otherwise, with every
    # marker and axiom report printed, both verdicts are a FAIL.
    ok_out_ = ("PROBE-PAIR-OK\nPROBE-P0-OK\n'TrackerTheorems.G.c' depends on axioms: [propext]\nPROBE-P1-OK\n"
               "'TrackerTheorems.G.m' depends on axioms: [propext]\n")
    one_out_ = ("PROBE-PAIR-OK\nProbe.lean:9:0: error: PROBE-P0-FAIL the proof's declared type is not the statement\n"
                "PROBE-P1-OK\n'TrackerTheorems.G.m' depends on axioms: [propext]\n")
    saved_lo_, saved_rp_ = tpm_.lean_output, tpm_.run_probe
    tpm_.run_probe = lambda text_: ("", None)
    lo_got_ = []
    try:
        for rc_, o_ in ((0, ok_out_), (1, ok_out_), (1, ok_out_ + "Probe.lean:3:0: error: unknown identifier 'x'\n"),
                        (1, one_out_), (-9, one_out_), (2, one_out_),
                        (1, ok_out_ + "Probe.lean:5:0: error: PROBE-P2-FAIL unexpected error\n"),
                        (1, ok_out_ + "Probe.lean:5:0: error: see PROBE-P0-FAIL x\n")):
            tpm_.lean_output = lambda text_, rc_=rc_, o_=o_: (rc_, o_)
            lo_got_.append([v_[0] for v_ in tpm_.row_verdicts(tpr_, dict(run=True, link=True))])
    finally:
        tpm_.lean_output, tpm_.run_probe = saved_lo_, saved_rp_
    check("theorem-proofs: a nonzero Lean exit not accounted for by a tagged rejection fails both verdicts, though"
          " every marker printed; one tagged proof rejection keeps the other proof's PASS under Lean's ordinary"
          " status 1 only, not after a signal (-9) or another status; a tag of no command that ran (P2), or one"
          " not at the start of the error's body, accounts for nothing",
          lo_got_ == [["PASS", "PASS"], ["FAIL", "FAIL"], ["FAIL", "FAIL"], ["FAIL", "PASS"], ["FAIL", "FAIL"],
                      ["FAIL", "FAIL"], ["FAIL", "FAIL"], ["FAIL", "FAIL"]])
    # theorem-ast.py --check under --gate: a committed row whose host header
    # differs is a SKIP without --gate and a FAIL with it, as a missing
    # prerequisite.
    tas_ = importlib.util.spec_from_file_location("theorem_ast_", os.path.join(ROOT, "scripts", "tracker",
                                                                              "theorem-ast.py"))
    tam_ = importlib.util.module_from_spec(tas_)
    tas_.loader.exec_module(tam_)
    # generate.py's theorem_of on a row of several units (#1534): the module
    # theorem-ast.py writes for a stand-in row (a fetched record's two
    # units, a driver of this repository, an include directory of each, a
    # define and an input), read back (units_header), attaches to the
    # result collect.py records for a build of exactly that, and to no
    # build that differs in any unit, digest, flag or input.
    tu_row_ = dict(name="fx-units", title="t", kind="software", record="fx", root="fx/src", srcs=["lib.c", "util.c"],
                   repo_srcs=["tests/tracker-units/driver.c"], incs=["."], repo_incs=["tests/tracker-units/include"],
                   defs=["-DSCALE=3"], inputs=["tests/tracker-units/include/cfg.h"], link=True, run=True,
                   driver_calls="lib_scale once")
    tu_rr_ = theoremrows.units_recipe("fx-units", tu_row_)
    tu_shas_, tu_ins_ = ["a" * 64, "b" * 64, "c" * 64], ["e" * 64]

    # The checkout's tests/MANIFEST (its text, and its digest a results
    # file records), and the record's pin in it, which the module records.
    tu_mtext_ = "[fx]\nkind: tool\nupstream: u\nfile: " + "1" * 64 + " src/lib.h\n"
    tu_man_ = hashlib.sha256(tu_mtext_.encode()).hexdigest()
    tu_pin_ = theoremrows.record_pin(tu_mtext_, "fx")

    def tu_text_(rr_=tu_rr_, ins_=tu_ins_, pin_=tu_pin_):
        return tam_.units_module_text(dict(program="fx-units", namespace="TrackerTheorems.FxUnits", recipe=rr_),
                                      ["d0", "d1", "d2"], [("f" * 64, "/usr/include/stdio.h")], tu_shas_, ins_, pin_)
    tu_txt_ = tu_text_()
    tu_u_ = gen.units_header(tu_txt_, "x", tu_row_, "fx-units", tu_mtext_)
    # The results file: its fetched inputs verified against this manifest.
    tu_res_ = dict(inputs_checked=True, inputs=dict(manifest_sha256=tu_man_))
    tu_t_ = {"fx-units": dict(bench=None, src=None, src_sha=None, defs=None, units=tu_u_)}
    tu_prog_ = collect.Program(tu_row_, br, "/c/bench")
    tu_b_ = tu_prog_.describe()
    tu_p_ = dict(name="fx-units", kind="software", record="fx", bench=[],
                 units=[collect.display_path(x_, tu_prog_.roots) for x_ in tu_prog_.srcs], unit_sha256=list(tu_shas_),
                 input_sha256=list(tu_ins_), defs=["-DSCALE=3"], defs_redacted=False, build=tu_b_)

    def tu_of_(t_=tu_t_, res_=tu_res_, **kw_):
        b_ = dict(tu_b_, **kw_.pop("build", {}))
        return gen.theorem_of(t_, dict(tu_p_, build=b_, **kw_), res_) is not None

    def tu_drop_(k_):
        return gen.theorem_of(tu_t_, {x_: v_ for x_, v_ in tu_p_.items() if x_ != k_}, tu_res_) is not None

    def tu_bdrop_(k_):
        return gen.theorem_of(tu_t_, dict(tu_p_, build={x_: v_ for x_, v_ in tu_b_.items() if x_ != k_}),
                              tu_res_) is not None
    tu_srcs_ = tu_b_["sources"]
    # The module without its Input line (a row whose inputs were added after
    # it was written), and one for a row with no inputs.
    tu_noin_rr_ = dict(tu_rr_, inputs=[])
    tu_noin_t_ = {"fx-units": dict(tu_t_["fx-units"], units=gen.units_header(tu_text_(tu_noin_rr_, []), "x",
                                                                             dict(tu_row_, inputs=[]), "fx-units",
                                                                             tu_mtext_))}
    tu_noin_b_ = collect.Program(dict(tu_row_, inputs=[]), br, "/c/bench").describe()
    # A module of an older row (without the input the row now has, or with
    # another define) is stale: no result attaches, an input-free one
    # (from an older programs file) included.
    tu_stale_ = [gen.units_header(tu_text_(tu_noin_rr_, []), "x", tu_row_, "fx-units", tu_mtext_),
                 gen.units_header(tu_text_(dict(tu_rr_, defs=["-DSCALE=4"])), "x", tu_row_, "fx-units", tu_mtext_),
                 gen.units_header(tu_text_(dict(tu_rr_, units=[tu_rr_["units"][1], tu_rr_["units"][0],
                                                               tu_rr_["units"][2]])), "x", tu_row_, "fx-units",
                                  tu_mtext_),
                 gen.units_header(tu_txt_, "x", dict(tu_row_, inputs=["tests/tracker-units/include/other.h"]),
                                  "fx-units", tu_mtext_),
                 # Of another pin of the record (its header's checksum
                 # changed in tests/MANIFEST), or with no Record line.
                 gen.units_header(tu_txt_, "x", tu_row_, "fx-units", tu_mtext_.replace("1" * 64, "2" * 64)),
                 gen.units_header(re.sub(r"\nRecord: .*", "", tu_txt_), "x", tu_row_, "fx-units", tu_mtext_),
                 gen.units_header(tu_txt_, "x", tu_row_, "fx-units", None),
                 # A module of one unit (the row's before it had several).
                 gen.units_header("Source: " + "a" * 64 + "  f.c\nDocument: " + "b" * 64 + "\n", "x", tu_row_,
                                  "fx-units", tu_mtext_)]
    # A row of a record whose units are all this repository's (no cache
    # path in its module) attaches by the row's record.
    tu_ro_row_ = dict(name="fx-units", title="t", kind="software", record="fx", root="fx",
                      repo_srcs=["tests/tracker-units/driver.c", "tests/tracker-units/second.c"],
                      repo_incs=["tests/tracker-units/include"], inputs=["tests/tracker-units/include/cfg.h"],
                      link=True, run=True, driver_calls="lib_scale once")
    tu_ro_rr_ = theoremrows.units_recipe("fx-units", tu_ro_row_)
    tu_ro_txt_ = tam_.units_module_text(dict(program="fx-units", namespace="TrackerTheorems.FxUnits",
                                             recipe=tu_ro_rr_), ["d0", "d1"], [], tu_shas_[:2], tu_ins_,
                                        tu_pin_)
    tu_ro_t_ = {"fx-units": dict(tu_t_["fx-units"], units=gen.units_header(tu_ro_txt_, "x", tu_ro_row_, "fx-units",
                                                                           tu_mtext_))}
    tu_ro_prog_ = collect.Program(tu_ro_row_, br, "/c/bench")
    tu_ro_p_ = dict(tu_p_, units=[collect.display_path(x_, tu_ro_prog_.roots) for x_ in tu_ro_prog_.srcs],
                    unit_sha256=tu_shas_[:2], defs=[], build=tu_ro_prog_.describe())
    # A row with no driver calls (not run), whose build records none: the
    # field must be recorded all the same.
    tu_nd_row_ = dict(tu_row_, run=False, driver_calls=None)
    tu_nd_t_ = {"fx-units": dict(tu_t_["fx-units"], units=gen.units_header(tu_txt_, "x", tu_nd_row_, "fx-units",
                                                                           tu_mtext_))}
    tu_nd_b_ = collect.Program(tu_nd_row_, br, "/c/bench").describe()
    # A row with a standard input attaches to no result (its bytes are not
    # compared).
    tu_si_row_ = dict(tu_row_, stdin="tests/tracker-units/include/cfg.h")
    tu_si_t_ = {"fx-units": dict(tu_t_["fx-units"], units=gen.units_header(tu_txt_, "x", tu_si_row_, "fx-units",
                                                                           tu_mtext_))}
    tu_si_b_ = collect.Program(tu_si_row_, br, "/c/bench").describe()
    tu_neg_ = {
        "order": tu_of_(build=dict(sources=[tu_srcs_[1], tu_srcs_[0], tu_srcs_[2]]),
                        unit_sha256=[tu_shas_[1], tu_shas_[0], tu_shas_[2]]),
        "order-digests": tu_of_(unit_sha256=[tu_shas_[1], tu_shas_[0], tu_shas_[2]]),
        "unit-missing": tu_of_(build=dict(sources=tu_srcs_[:2]), unit_sha256=tu_shas_[:2]),
        "unit-extra": tu_of_(build=dict(sources=tu_srcs_ + [{"repo": "x.c", "unit": "x.c"}]),
                             unit_sha256=tu_shas_ + ["a" * 64]),
        "unit-other-record": tu_of_(build=dict(sources=[dict(tu_srcs_[0], record="other")] + tu_srcs_[1:])),
        "unit-other-kind": tu_of_(build=dict(sources=[{"other": "lib.c", "unit": "lib.c"}] + tu_srcs_[1:])),
        "digest": tu_of_(unit_sha256=["a" * 64, "b" * 64, "0" * 64]),
        "digest-none": tu_of_(unit_sha256=["a" * 64, None, "c" * 64]),
        "flags_str": tu_of_(build=dict(flags_str=True)),
        "extra-define": tu_of_(build=dict(defs=["-DSCALE=3", "-DX"]), defs=["-DSCALE=3", "-DX"]),
        "libs": tu_of_(build=dict(libs=["-lm"])),
        "gen": tu_of_(build=dict(gen=[{"repo": "g.sh"}])),
        "gen_inputs": tu_of_(build=dict(gen_inputs=[{"repo": "g.h"}])),
        "args": tu_of_(build=dict(args=["x"])),
        "stdin": tu_of_(build=dict(stdin={"repo": "in.txt"})),
        "unset_env": tu_of_(build=dict(unset_env=["HOME"])),
        "no-run": tu_of_(build=dict(run=False)),
        "redacted": tu_of_(build=dict(redacted=["-DROOT=x"])),
        "incs-order": tu_of_(build=dict(incs=list(reversed(tu_b_["incs"])))),
        "incs-extra": tu_of_(build=dict(incs=tu_b_["incs"] + [{"repo": "sdk"}])),
        "incs-missing": tu_of_(build=dict(incs=tu_b_["incs"][:1])),
        "defs-build": tu_of_(build=dict(defs=["-DSCALE=4"])),
        "defs-result": tu_of_(defs=["-DSCALE=4"]),
        "defs-both": tu_of_(build=dict(defs=["-DSCALE=4"]), defs=["-DSCALE=4"]),
        "defs-redacted": tu_of_(defs_redacted=True),
        "driver": tu_of_(build=dict(driver=[])),
        "driver-other": tu_of_(build=dict(driver=[{"repo": "tests/tracker-units/other.c"}])),
        "driver_calls": tu_of_(build=dict(driver_calls="other")),
        "input-digest": tu_of_(input_sha256=["0" * 64]),
        "input-digest-none": tu_of_(input_sha256=[None]),
        "input-missing-file": tu_of_(build=dict(inputs=[])),
        "input-extra-file": tu_of_(build=dict(inputs=tu_b_["inputs"] + [{"repo": "x.h"}]), input_sha256=tu_ins_ * 2),
        "input-line-missing": tu_of_(t_=tu_noin_t_),
        "not-verified": tu_of_(res_=dict(tu_res_, inputs_checked=False)),
        "verified-unrecorded": tu_of_(res_={k_: v_ for k_, v_ in tu_res_.items() if k_ != "inputs_checked"}),
        "other-manifest": tu_of_(res_=dict(tu_res_, inputs=dict(manifest_sha256="8" * 64))),
        "no-manifest": tu_of_(res_=dict(tu_res_, inputs={})),
        "no-results": gen.theorem_of(tu_t_, tu_p_) is not None,
        "module-no-manifest": tu_of_(t_={"fx-units": dict(tu_t_["fx-units"], units=dict(tu_u_, manifest_sha256=None))},
                                     res_=dict(tu_res_, inputs=dict(manifest_sha256=None))),
        "roster-missing": tu_of_(units=[]),
        "roster-short": tu_of_(units=tu_p_["units"][:2]),
        "roster-other": tu_of_(units=["x.c"] + tu_p_["units"][1:]),
        "no-units": tu_drop_("units"),
        "no-driver-calls-key": gen.theorem_of(tu_nd_t_, dict(tu_p_, build={k_: v_ for k_, v_ in tu_nd_b_.items()
                                                                          if k_ != "driver_calls"}), tu_res_)
        is not None,
        "stdin-row": gen.theorem_of(tu_si_t_, dict(tu_p_, build=tu_si_b_), tu_res_) is not None,
        # (A result collected without the row's standard input: the row's
        # own guard.)
        "stdin-row-unrecorded": gen.theorem_of(tu_si_t_, tu_p_, tu_res_) is not None,
        "roster-null": tu_of_(build=dict(sources=[dict(tu_srcs_[0], unit=None)] + tu_srcs_[1:]),
                              units=[None] + tu_p_["units"][1:]),
        "roster-no-unit": tu_of_(build=dict(sources=[{k_: v_ for k_, v_ in tu_srcs_[0].items() if k_ != "unit"}]
                                            + tu_srcs_[1:]), units=[None] + tu_p_["units"][1:]),
        "stdin-other": tu_of_(build=dict(stdin={"other": "data.txt"})),
        "gen_root": tu_of_(build=dict(gen_root={"repo": "x"})),
        "no-link": tu_of_(build=dict(link=False)),
        "bench": tu_of_(bench=["fx"]),
        "record": tu_of_(record="repo"),
        "kind": tu_of_(kind="classic"),
        "one-unit-rule": gen.theorem_of(tu_t_, dict(tu_p_, units=[tu_p_["units"][0]], unit_sha256=tu_shas_[:1])) is not None,
        "no-input_sha256": tu_drop_("input_sha256"),
        "no-unit_sha256": tu_drop_("unit_sha256"),
        "no-defs_redacted": tu_drop_("defs_redacted"),
        "no-build": tu_drop_("build"),
    }
    tu_neg_.update({f"build-no-{k_}": tu_bdrop_(k_) for k_ in tu_b_ if k_ != "verified"})
    check("theorem_of (#1534): a row of several units attaches to a result built as its module records (its units in"
          " link order with their digests, include directories, defines, driver and inputs with their digests, the"
          " row's run); a result that differs in any (another order, digest, unit, include directory or define, an"
          " extra flag, library, generation step or argument, another driver, input digest or input file, a module"
          " without the input's line or of an older row, no workload, record or kind of the row's, a field not"
          " recorded, a unit list not its sources', a standard input, a collection that did not verify its record"
          " against this checkout's manifest) has none"
          + "".join(f" [{k_}: attached]" for k_, v_ in tu_neg_.items() if v_),
          tu_of_() and not any(tu_neg_.values())
          and tu_u_["srcs"] == [("record", "fx", "src/lib.c"), ("record", "fx", "src/util.c"),
                                ("repo", "tests/tracker-units/driver.c")]
          and tu_u_["incs"] == [("repo", "tests/tracker-units/include"), ("record", "fx", "src")]
          and tu_u_["inputs"] == [("repo", "tests/tracker-units/include/cfg.h")] and tu_u_["input_shas"] == tu_ins_
          and "\nInput: " + "e" * 64 + "  repo/tests/tracker-units/include/cfg.h\n" in tu_txt_
          # A row with no inputs: the result records none (an empty list).
          and gen.theorem_of(tu_noin_t_, dict(tu_p_, input_sha256=[], build=tu_noin_b_), tu_res_) is not None
          and gen.theorem_of(tu_noin_t_, dict(tu_p_, build=tu_noin_b_), tu_res_) is None
          and tu_stale_ == [None] * 8 and "\nRecord: " + tu_pin_ + "  fx\n" in tu_txt_
          # The pin is of the lines that fix the record's files only.
          and theoremrows.record_pin(tu_mtext_.replace("upstream: u", "upstream: v"), "fx") == tu_pin_
          and theoremrows.record_pin(tu_mtext_ + "note: n\n", "fx") == tu_pin_
          and theoremrows.record_pin(tu_mtext_.replace("kind: tool", "kind: bench"), "fx") != tu_pin_
          and theoremrows.record_pin(tu_mtext_, "fy") is None
          and gen.theorem_of(tu_ro_t_, tu_ro_p_, tu_res_) is not None
          and gen.theorem_of(tu_ro_t_, dict(tu_ro_p_, record="repo"), tu_res_) is None
          and gen.theorem_of(tu_nd_t_, dict(tu_p_, build=tu_nd_b_), tu_res_) is not None)
    # Through load_theorems (the page's loader), from a scratch checkout: a
    # row of several units exposes no one-unit metadata (src, src_sha and
    # defs None, so the one-unit rule cannot match it), and its theorem
    # attaches to the result through both of the page's entry points'
    # rule (theorem_of with the results file).
    tu_lt_ = os.path.join(work, "lt-units")
    os.makedirs(os.path.join(tu_lt_, "TrackerTheorems", "FxUnits"))
    os.makedirs(os.path.join(tu_lt_, "tests"))
    with open(os.path.join(tu_lt_, "tests", "MANIFEST"), "w", encoding="utf-8") as f:
        f.write(tu_mtext_)
    with open(os.path.join(tu_lt_, "TrackerTheorems", "FxUnits", "Program.lean"), "w", encoding="utf-8") as f:
        f.write(tu_txt_)
    with open(os.path.join(tu_lt_, "TrackerTheorems", "FxUnits", "Spec.lean"), "w", encoding="utf-8") as f:
        f.write("namespace TrackerTheorems.FxUnits\n\ndef CSpec : Prop :=\n  True\n\ndef MachineSpec : Prop :=\n"
                "  True\n\nend TrackerTheorems.FxUnits\n")
    with open(os.path.join(tu_lt_, "programs.toml"), "w", encoding="utf-8") as f:
        f.write('[[program]]\nname = "fx-units"\ntitle = "t"\nkind = "software"\nrecord = "fx"\nroot = "fx/src"\n'
                'srcs = ["lib.c", "util.c"]\nrepo_srcs = ["tests/tracker-units/driver.c"]\nincs = ["."]\n'
                'repo_incs = ["tests/tracker-units/include"]\ndefs = ["-DSCALE=3"]\n'
                'inputs = ["tests/tracker-units/include/cfg.h"]\nlink = true\nrun = true\n'
                'driver_calls = "lib_scale once"\n')
    with open(os.path.join(tu_lt_, "theorems.toml"), "w", encoding="utf-8") as f:
        f.write('[[theorem]]\nprogram = "fx-units"\nnamespace = "TrackerTheorems.FxUnits"\n'
                'ast = "TrackerTheorems/FxUnits/Program.lean"\nfile = "TrackerTheorems/FxUnits/Spec.lean"\n'
                'statements = ["CSpec", "MachineSpec"]\nsummary = "A scratch row"\n')
    tu_here_ = gen.HERE
    gen.HERE = tu_lt_
    try:
        tu_lt_thms_ = gen.load_theorems(os.path.join(tu_lt_, "theorems.toml"), tu_lt_)
    finally:
        gen.HERE = tu_here_
    tu_lt_r_ = tu_lt_thms_.get("fx-units", {})
    check("theorem_of (#1534): through load_theorems, a row of several units exposes no one-unit metadata and its"
          " theorem attaches to the matching result with its results file, and to none without it",
          tu_lt_r_.get("src") is None and tu_lt_r_.get("src_sha") is None and tu_lt_r_.get("defs") is None
          and tu_lt_r_.get("units") == tu_u_
          and gen.theorem_of(tu_lt_thms_, tu_p_, tu_res_) is tu_lt_r_
          and gen.theorem_of(tu_lt_thms_, tu_p_) is None)
    # collect.py refuses a '..' component in an include directory, the
    # standard input or an input, as in a source: the path shown (and
    # matched) could name another file than the one used.
    def tu_dots_(**kw_):
        try:
            collect.Program(dict(tu_row_, **kw_), br, "/c/bench")
            return None
        except SystemExit as e:
            return str(e)
    tu_dots_got_ = [tu_dots_(repo_incs=["tests/x/../tracker-units/include"]), tu_dots_(incs=["../src"]),
                    tu_dots_(stdin="tests/x/../in.txt"), tu_dots_(inputs=["tests/x/../cfg.h"])]
    check("collect (#1534): an include directory, standard input or input with a '..' component is refused",
          all(x_ is not None and "has a '..' component" in x_ for x_ in tu_dots_got_)
          and tu_dots_(inputs=["tests/./cfg.h"]) is None)
    # A module that is not theorem-ast.py's form is a data error, not a
    # silent mismatch.
    tu_cmd_ = "    lean-cc -O1 -std=gnu17 -Irepo/tests/tracker-units/include -Icache/fx/src -DSCALE=3 -c -x c "

    def tu_bad_(t_):
        try:
            gen.units_header(t_, "M.lean", tu_row_)
            return None
        except gen.DataError as e:
            return str(e)
    tu_bads_ = {
        "defs-differ": tu_txt_.replace(tu_cmd_ + "cache/fx/src/util.c",
                                       tu_cmd_.replace("-DSCALE=3", "-DSCALE=4") + "cache/fx/src/util.c"),
        "source-differs": tu_txt_.replace(tu_cmd_ + "cache/fx/src/util.c", tu_cmd_ + "cache/fx/src/lib.c"),
        "no-document": re.sub(r"(Source: [0-9a-f]{64}  cache/fx/src/util.c\n)Document: [0-9a-f]{64}\n", r"\1",
                              tu_txt_),
        "level": tu_txt_.replace(tu_cmd_ + "cache/fx/src/util.c", tu_cmd_.replace("-O1", "-O2") + "cache/fx/src/util.c"),
        "other-arg": tu_txt_.replace(tu_cmd_ + "cache/fx/src/util.c",
                                     tu_cmd_.replace("-DSCALE=3", "-DSCALE=3 -fcommon") + "cache/fx/src/util.c"),
        "abs-inc": tu_txt_.replace("-Icache/fx/src -DSCALE=3", "-I/usr/include -DSCALE=3"),
        "abs-input": tu_txt_.replace("  repo/tests/tracker-units/include/cfg.h\n", "  /etc/cfg.h\n"),
        "cache-input": tu_txt_.replace("  repo/tests/tracker-units/include/cfg.h\n", "  cache/fx/src/lib.h\n"),
        "bad-input-line": tu_txt_.replace("\nInput: " + "e" * 64, "\nInput: " + "e" * 63),
        "two-records": tu_txt_.replace("cache/fx/src/util.c", "cache/fy/src/util.c"),
        "no-units": "",
    }
    tu_bad_got_ = {k_: tu_bad_(v_) for k_, v_ in tu_bads_.items()}
    check("theorem_of (#1534): a module of several units whose Unit blocks or Input lines are not theorem-ast.py's"
          " form (units with other defines, a command of another source, level or argument, a block without its"
          " Document line, a path outside the repository and the cache, an input not of the repository, a malformed"
          " Input line, units of two records, no units) is a data error"
          + "".join(f" [{k_}: accepted]" for k_, v_ in tu_bad_got_.items() if v_ is None),
          all(v_ is not None and "move the malformed module aside, then regenerate it" in v_
              for v_ in tu_bad_got_.values()))
    # The record reader refuses what lean-cc's JSON reader refuses, and reads
    # a number as lean-cc's form checks do (load_record).
    def lr_(t_):
        try:
            return tam_.load_record(io.StringIO(t_))
        except RuntimeError as e:
            return "refused: " + str(e)
    lr_bad_ = [lr_(t_) for t_ in ('{"a":1,"a":1}', '{"source":{"reads":[],"reads":[]}}',
                                  '{"l":[{"name":"x","name":"x"}]}', '{"s":"\\udc80"}', '{"\\ud800":1}',
                                  '{"l":["\\udfff"]}', '{"n":NaN}', '{"n":-Infinity}', '{"n":' + "1" * 1001 + '}',
                                  '{"n":1e' + "1" * 1001 + '}')]
    lr_ok_ = [lr_(t_) for t_ in ('{"n":0e0}', '{"n":-0}', '{"n":1.0e1}', '{"n":7E+0}', '{"n":10e-1}', '{"n":0.0}',
                                 '{"n":' + "1" * 1000 + '}', '{"s":"\\ud83d\\ude00"}')]
    check("theorem-ast load_record: a repeated member (at any depth), a lone surrogate (in a value or a member"
          " name), NaN, Infinity and a number past the reader's digit limit are refused",
          all(isinstance(x_, str) and x_.startswith("refused: ") for x_ in lr_bad_))
    check("theorem-ast load_record: a number is lean-cc's .num, an integer when its exponent less its fraction's"
          " length is 0; a surrogate pair is one character",
          lr_ok_[:4] == [{"n": 0}, {"n": 0}, {"n": 10}, {"n": 7}] and all(type(x_["n"]) is int for x_ in lr_ok_[:4])
          and type(lr_ok_[4]["n"]) is float and type(lr_ok_[5]["n"]) is float and lr_ok_[6] == {"n": int("1" * 1000)}
          and lr_ok_[7] == {"s": "\U0001F600"})
    real_sha_ = tam_.sha256_file
    tam_.sha256_file = lambda p_: ("0" * 64 if p_.startswith("/usr/") else real_sha_(p_))
    try:
        cg_ = []
        for args_ in (["--check", "rgb"], ["--check", "--gate", "rgb"]):
            buf_ = io.StringIO()
            with contextlib.redirect_stdout(buf_):
                cg_.append((tam_.main(args_), buf_.getvalue()))
    finally:
        tam_.sha256_file = real_sha_
    check("theorem-ast: a committed row whose host header differs is a SKIP, and under --gate a FAIL as a missing"
          " prerequisite",
          cg_[0][0] == 0 and "SKIP rgb: this host's system headers" in cg_[0][1]
          and cg_[1][0] == 1 and "FAIL rgb: a missing prerequisite: this host's system headers" in cg_[1][1])
    # A row whose program has a generation step is that row's FAIL, and the
    # other rows are still checked (settled: refused explicitly).
    # gen and gen_srcs each alone.
    gprogs_ = os.path.join(work, "gen-step-programs.toml")
    with open(tam_.PROGRAMS, encoding="utf-8") as f:
        ptext_ = f.read()
    saved_p_ = tam_.PROGRAMS
    gouts_ = []
    for gkey_ in ('gen = ["scripts/none.sh"]', 'gen_srcs = ["g.c"]'):
        with open(gprogs_, "w", encoding="utf-8") as f:
            f.write(ptext_.replace('name = "rgb"\n', f'name = "rgb"\n{gkey_}\n', 1))
        tam_.PROGRAMS = gprogs_
        # fib's headers said to differ here, so its check is a SKIP with no compile.
        tam_.sha256_file = lambda p_: ("0" * 64 if p_.startswith("/usr/") else real_sha_(p_))
        try:
            gbuf_ = io.StringIO()
            with contextlib.redirect_stdout(gbuf_):
                gouts_.append((tam_.main(["--check", "rgb", "fib"]), gbuf_.getvalue()))
        finally:
            tam_.PROGRAMS = saved_p_
            tam_.sha256_file = real_sha_
    check("theorem-ast: a row whose program has a generation step (gen alone, gen_srcs alone) is its own FAIL, and"
          " the other rows are checked",
          ptext_.count('name = "rgb"\n') == 1 and len(gouts_) == 2
          and all(rc_ == 1 and "FAIL rgb: rgb: a generation step (gen, gen_srcs) is not supported" in o_
                  and "SKIP fib: this host's system headers" in o_ for rc_, o_ in gouts_))
    # The workload rule the replay and the proof checker share
    # (theoremrows.workload_recipe): defines and undefines joined to their
    # operand only, so no level, no dialect, no separate operand; and no
    # two programs.toml rows of one name.
    wr_ws_ = {w_["name"]: w_ for w_ in br.WORKLOADS}
    wr_bad_ = []
    for defs_ in (["-DFIB_MAX=38", "-O3"], ["-std=c99"], ["-D", "N=1"], ["-UX", "-I/tmp"], ["-D1X"]):
        try:
            theoremrows.workload_recipe("fib", dict(bench=["w"]), dict(wr_ws_, w=dict(wr_ws_["fib"], defs=defs_)))
            wr_bad_.append(None)
        except ValueError as e:
            wr_bad_.append(str(e))
    wr_ok_ = theoremrows.workload_recipe("fib", dict(bench=["w"]),
                                         dict(wr_ws_, w=dict(wr_ws_["fib"], defs=["-DA", "-DB=x y", "-UC"])))
    wr_run_ = [tpm_.runnable(dict(run=True, bench=["w"]), dict(wr_ws_, w=dict(wr_ws_["fib"], defs=d_)))
               for d_ in (["-O3"], ["-std=c99"], ["-DN=1"])]
    # A workload with a library: replay refuses it, the proof checker
    # does not take it as run, and the page attaches no theorem to its
    # result (one rule, so the three agree).
    lm_ws_ = dict(wr_ws_, fib=dict(wr_ws_["fib"], libs=["-lm"]))
    try:
        theoremrows.workload_recipe("fib", dict(bench=["fib"]), lm_ws_)
        lm_replay_ = None
    except ValueError as e:
        lm_replay_ = str(e)
    lm_src_ = wr_ws_["fib"]["srcs"][0][1]
    lm_thm_ = {"fib": dict(bench=["fib"], src=lm_src_, src_sha="a" * 64, defs=list(wr_ws_["fib"]["defs"]))}
    lm_res_ = dict(name="fib", bench=["fib"], units=[lm_src_], unit_sha256=["a" * 64],
                   defs=list(wr_ws_["fib"]["defs"]), defs_redacted=False,
                   build=dict(sources=[dict(repo=lm_src_, unit=lm_src_)], incs=[], defs=list(wr_ws_["fib"]["defs"]),
                              flags_str=False, libs=["-lm"], gen=[], driver=[], driver_calls=None))
    check("theorem rows: a workload with libs = [\"-lm\"] is refused by the replay, not run for the proof checker,"
          " and its result has no theorem; without the library all three accept it",
          lm_replay_ is not None and "libraries" in lm_replay_
          and not tpm_.runnable(dict(run=True, bench=["fib"]), lm_ws_)
          and gen.theorem_of(lm_thm_, lm_res_) is None
          and theoremrows.workload_recipe("fib", dict(bench=["fib"]), wr_ws_)[0] == lm_src_
          and tpm_.runnable(dict(run=True, bench=["fib"]), wr_ws_)
          and gen.theorem_of(lm_thm_, dict(lm_res_, build=dict(lm_res_["build"], libs=[]))) is not None)
    dprogs_ = os.path.join(work, "dup-programs.toml")
    with open(dprogs_, "w", encoding="utf-8") as f:
        f.write(ptext_ + '\n[[program]]\nname = "fib"\ntitle = "again"\nkind = "classic"\nbench = ["fib"]\n'
                'run = true\n')
    try:
        theoremrows.programs(dprogs_)
        dup_err_ = None
    except ValueError as e:
        dup_err_ = str(e)
    saved_tp_ = tpm_.PROGRAMS
    tpm_.PROGRAMS = dprogs_
    try:
        with contextlib.redirect_stderr(io.StringIO()), contextlib.redirect_stdout(io.StringIO()):
            dup_rc_ = tpm_.main(["--skip", "fib"])
    finally:
        tpm_.PROGRAMS = saved_tp_
    check("theorem rows: a workload with a level, a dialect, a separate operand, an include directory or a bad name"
          " is refused by the replay's rule and is not run for the proof checker; defines and undefines are"
          " accepted; two programs.toml rows of one name are refused",
          all(x_ is not None and "not a define" in x_ for x_ in wr_bad_)
          and wr_ok_ == (wr_ws_["fib"]["srcs"][0][1], ["-DA", "-DB=x y", "-UC"])
          and wr_run_ == [False, False, True]
          and dup_err_ is not None and "two [[program]] rows are named 'fib'" in dup_err_ and dup_rc_ == 2)
    # The module's doc comment shows its metadata escaped: a define or path
    # holding `-/` or `/-` (or a backslash, or a line break: a newline, a
    # carriage return, U+2028 or U+2029) neither closes nor opens a comment,
    # nor breaks its line, and reads back as given (theorem-ast's header
    # list, generate.py's source and defines).
    erow_ = dict(program="x", namespace="TrackerTheorems.X", src="scripts/a-/b.c",
                 defs=['-DTEXT="a-/b\\c"', '-DOPEN="/-x\ny\rz\u2028w\u2029\\u0041"'])
    etext_ = tam_.module_text(erow_, "d", [("1" * 64, "/usr/include/x-/y.h")], tam_.command_of(erow_), "0" * 64)
    ebody_ = etext_.split("/-!", 1)[1].split("\n-/\n", 1)[0]
    ecmd_ = re.search(r"^    (lean-cc .*)$", etext_, re.M).group(1)
    esrc_ = re.search(r"^Source: [0-9a-f]{64}  (.+)$", etext_, re.M).group(1)
    check("theorem-ast: a program module's command, source and header paths are escaped in its doc comment, which"
          " they cannot close or open, and read back as given",
          "-/" not in ebody_ and "/-" not in ebody_
          and not any(c_ in etext_ for c_ in "\r\u2028\u2029") and len(ecmd_.splitlines()) == 1
          and gen.encoded(ecmd_) and gen.encoded(esrc_)
          and not gen.encoded('lean-cc -DTEXT="a\\b" x.c') and not gen.encoded("a-/b")
          and not gen.encoded("a\\-b.c") and not gen.encoded("a\u2028b") and gen.encoded("a\\u2028b")
          and tam_.listed_headers(etext_) == [("1" * 64, "/usr/include/x-/y.h")]
          and gen.uncomment(esrc_) == "scripts/a-/b.c"
          and [x_ for x_ in shlex.split(gen.uncomment(ecmd_)) if x_.startswith("-D")] == erow_["defs"])
    check("statement_lines: a plain comment is no doc comment; a blank line inside a body does not end it;"
          " the next top-level item does",
          gen.statement_lines(src_, "S", "x") == (2, 5) and gen.statement_lines(src_, "T", "x") == (7, 10))
    lits_ = [("namespace A\ndef quote : Char := '\"'\ndef S : Prop := True\nend A\n", (3, 3)),
             ('namespace A\ndef r := r#"a " \ndef S : Prop := False"#\ndef S : Prop :=\n  True\nend A\n', (4, 5)),
             ("namespace A\nmutual\ndef f : Nat := 0\nend\ndef S : Prop := True\nend A\n", (5, 5)),
             ("namespace A\n/-- doc\n  /- note -/\n-/\ndef S : Prop := True\nend A\n", (2, 5)),
             ("namespace A\ndef x' := 1\ndef S : Prop := x' = 1\nend A\n", (3, 3)),
             ("namespace O\ndef S : Prop := True\nend O\nnamespace A\ndef S : Prop := True\nend A\n", (5, 5))]
    check("statement_lines: a character or raw string literal, a mutual block, a comment nested in the doc"
          " comment, a primed name and another namespace's definition are read right",
          all(gen.statement_lines(t, "S", "x", "A") == want for t, want in lits_))
    check("generate: an unstable gcc reference shows why",
          "unstable (timed run crashed)" in gen.program_html(
              dict(name="u", title="U", kind="classic", record="repo", units=[], diagnostics=[], other_errors=[],
                   results={"gcc": {"-O1": dict(status="ok", run="unstable",
                                                runtime=dict(median=None, samples=[], failed="crashed"))}}),
              dict(results, levels=["-O1"]), {}, ubs, {}, "https://github.com/x/y"))
    # Codex #642 round 3: one diagnostic under two unblockers counts once
    # in a row without diagnostics_total (its repeats counted).
    vrow_ = dict(name="v", title="V", kind="classic", record="repo", units=[], other_errors=[],
                 results={"lean-cc": {"-O1": dict(status="refused", units={})}},
                 diagnostics=[dict(code="slice.type", message=ty_.format("pointer to volatile __int128"),
                                   file="a.c", line=1, col=1, repeats=3)])
    vhtml_ = gen.program_html(vrow_, dict(results, levels=["-O1"]), {}, ubs, gen.reasons(vrow_, rules),
                              "https://github.com/x/y")
    check("generate: a diagnostic under two unblockers counts once in the fallback total",
          "3 diagnostics at -O1" in vhtml_ and "6 diagnostics" not in vhtml_ and "2 diagnostics" not in vhtml_)
    check("generate: a run's verdict shown at a level other than -O1 (lean-cc -O0 differs)",
          re.search(r'<tr><td>lean-cc</td><td class="num">differs</td><td class="num"><a href="#host-measured">300 ms</a></td>',
                    text["p/fib.html"]) is not None)
    idx = text["index.html"]
    # The index's two programs tables (Kim, 2026-12-19): Compiles, with
    # the Theorem and the ratio columns and no Blocked by; Refused (with
    # the programs not collected or failed otherwise), with Blocked by and
    # no Theorem or ratio column.
    ctab_ = re.search(r'(?s)<h2 id="compiles">Compiles</h2>.*?<table[^>]*>(.*?)</table>', idx)
    rtab_ = re.search(r'(?s)<h2 id="refused">Refused</h2>.*?<table[^>]*>(.*?)</table>', idx)
    def heads_(t_):
        return [re.sub(r"<[^>]*>", "", h_) for h_ in re.findall(r"(?s)<th[^>]*>(.*?)</th>",
                                                               re.search(r"(?s)<thead>(.*?)</thead>", t_).group(1))]
    def rows_(t_):
        return re.findall(r'href="p/([a-z0-9-]+)\.html"', t_)
    check("generate: the index's Compiles table: the compiling programs, with Theorem, compile-time and runtime"
          " columns and no Blocked by",
          ctab_ is not None and rows_(ctab_.group(1)) == ["fib"]
          and heads_(ctab_.group(1))[:4] == ["Program", "Kind", "lean-cc", "Theorem"]
          and "compile time vs" in heads_(ctab_.group(1)) and "host runtime vs" in heads_(ctab_.group(1))
          and "Blocked by" not in heads_(ctab_.group(1)) and 'class="tags"' not in ctab_.group(1))
    check("generate: the index's Refused table: the refused programs, then those not collected or failed"
          " otherwise, with Blocked by and no Theorem, compile-time or runtime column",
          rtab_ is not None and rows_(rtab_.group(1)) == ["evil", "coremark"]
          and heads_(rtab_.group(1)) == ["Program", "Kind", "lean-cc", "Blocked by", ""]
          and 'class="num"' not in rtab_.group(1) and 'class="thm"' not in rtab_.group(1)
          and '<th colspan=5>Refused, ordered by observed blockers</th>' in rtab_.group(1)
          and '<th colspan=5>Not collected, or failed otherwise</th>' in rtab_.group(1)
          and 'class="tags"><a class="tag" href="#u-' in rtab_.group(1)
          and idx.find('<h2 id="compiles">') < idx.find('<h2 id="refused">'))
    check("generate: compiling programs first, then refused, then not collected",
          0 <= idx.find('href="p/fib.html"') < idx.find('href="p/evil.html"') < idx.find('href="p/coremark.html"'))
    check("generate: the headline counts refusals only, not missing results",
          ">1 compile<" in idx and ">1 refused<" in idx and ">1 other<" in idx)
    check("generate: the programs table's name cells and the unblockers table's code cells wrap (class name, codes)",
          '<td class="name"><a href="p/fib.html">' in idx and '<td class="codes"><code>' in idx)
    check("generate: the index notes that a frontend refusal hides the unit's later intake reasons",
          "refuses shows only the frontend's reasons: lean-cc's own intake reasons for it are hidden, "
          "and may appear once the frontend accepts it." in idx)
    check("generate: the Apache License is published and linked",
          os.path.isfile(os.path.join(outdir, "static", "LICENSE-Apache-2.0.txt"))
          and 'href="static/LICENSE-Apache-2.0.txt"' in idx)

    def prog(name, kind, status, codes):
        return dict(name=name, kind=kind,
                    results={"lean-cc": {"-O1": dict(status=status)}},
                    diagnostics=[dict(code=c, message=m) for c, m in codes])
    ps = [prog("a-late", "benchmark", "refused", [("slice.vla", "x")]),
          prog("b-ok", "classic", "ok", []),
          prog("c-soon", "software", "refused", [("slice.string", "x")]),
          prog("d-ok", "benchmark", "ok", []),
          prog("e-soon2", "benchmark", "refused", [("slice.string", "x"), ("slice.pun", "x")]),
          prog("f-soon", "benchmark", "refused", [("slice.string", "x")])]
    pp = {p["name"]: gen.reasons(p, rules) for p in ps}
    order = [[p["name"] for p in g] for _, g in gen.program_groups(ps, pp, ubs)]
    check("program_groups: compiling first (by kind, then file order); refused ordered by observed blockers",
          order == [["d-ok", "b-ok"], ["f-soon", "c-soon", "e-soon2", "a-late"]])
    check("generate: without lean-cc benchmark results, no runtime columns and a note",
          '">runtime</a> vs<' not in text["index.html"] and "No lean-cc benchmark results yet" in text["index.html"]
          and '">host runtime</a> vs<' in text["index.html"])
    # A lean-cc results file (here gcc -O1's, relabelled): ratios against gcc -O1 are 1.
    with open(os.path.join(ROOT, "bench", "results", "gcc-O1.json")) as f:
        fake = json.load(f)
    fake.update(cc="lean-cc", cc_version="lean-cc 0.1.0")
    fpath = os.path.join(work, "lean-O1.json")
    with open(fpath, "w") as f:
        json.dump(fake, f)
    results["programs"][2].pop("missing")
    # Compiled now, so in the Compiles table, the only one with runtime
    # columns (the Refused table has none).
    results["programs"][2]["results"] = {"lean-cc": {"-O1": dict(status="ok", compile_seconds=0.2, units={})}}
    with open(rpath, "w") as f:
        json.dump(results, f)
    out2 = os.path.join(work, "site2")
    gen.main(["--results", rpath, "--out", out2, "--bench"] + benchfiles + clangfiles + [fpath])
    idx2 = open(os.path.join(out2, "index.html"), encoding="utf-8").read()
    row = re.search(r'(?s)<a href="p/coremark.html">.*?</tr>', idx2).group(0)
    cells = [re.sub(r"<[^>]*>", "", c_) for c_ in re.findall(r'<td class="num">(.*?)</td>', row)]
    # The lean-cc file is gcc -O1's, so against clang -O1 the ratio is
    # gcc -O1's median over clang -O1's, from the committed files.
    with open(os.path.join(ROOT, "bench", "results", "clang-O1.json")) as f:
        cm_clang_ = json.load(f)["workloads"]["coremark"]["runtime"]["median"]
    cm_vs_clang_ = f'{fake["workloads"]["coremark"]["runtime"]["median"] / cm_clang_:.2f}×'
    # (The committed files are bench/run-all.sh's, from the shared
    # development host: every ratio is marked †, with its reasons.)
    sup_ = r'<sup title="not protocol-grade: ([^"]*)"><a href="#runtime-files">†</a></sup></td>'
    m4_ = re.search(r'<td class="num"><a href="p/coremark\.html#bench-measured-coremark">1\.00×</a>' + sup_, row)
    m5_ = re.search(rf'<td class="num"><a href="p/coremark\.html#bench-measured-coremark">{re.escape(cm_vs_clang_)}</a>'
                    + sup_, row)
    check("generate: with lean-cc benchmark results, the index's runtime ratios against gcc -O1 and clang -O1",
          '">runtime</a> vs<' in idx2 and len(cells) == 6 and cells[4] == "1.00×†" and cells[5] == cm_vs_clang_ + "†"
          and m4_ and m5_
          and "lean-cc -O1: measured on the shared development host, not the pinned machine" in m4_.group(1)
          and "gcc -O1: measured on the shared development host, not the pinned machine" in m4_.group(1)
          and "clang -O1: measured on the shared development host, not the pinned machine" in m5_.group(1))
    rtab2_ = re.search(r'(?s)<h2 id="refused">Refused</h2>.*?<table[^>]*>(.*?)</table>', idx2)
    check("generate: with lean-cc benchmark results, the Refused table still has no runtime or compile-time column",
          rtab2_ is not None and "evil" in rtab2_.group(1) and 'class="num"' not in rtab2_.group(1)
          and "runtime" not in rtab2_.group(1) and "compile time" not in rtab2_.group(1))
    cmrow2_ = re.search(r'(?s)<tr><td class="name"><a href="p/coremark.html">.*?</tr>', idx2)
    cmcells2_ = re.findall(r"(?s)<td[^>]*>(.*?)</td>", cmrow2_.group(0)) if cmrow2_ else []
    check("generate: a compiling program with no theorem shows a dash in the Theorem column (the fourth)",
          len(cmcells2_) > 4 and "CoreMark" in cmcells2_[0] and cmcells2_[2] == "compiles" and cmcells2_[3] == "—")
    # A collection of compiling programs only, or of refused ones only:
    # each table keeps its headings, with a row saying it has none.
    def only_idx_(names_, tag_):
        r_ = dict(results, programs=[p_ for p_ in results["programs"] if p_["name"] in names_])
        rp_ = os.path.join(work, f"only-{tag_}.json")
        with open(rp_, "w") as f:
            json.dump(r_, f)
        od_ = os.path.join(work, f"site-only-{tag_}")
        gen.main(["--results", rp_, "--out", od_, "--bench"] + benchfiles)
        return open(os.path.join(od_, "index.html"), encoding="utf-8").read()
    only_fib_, only_evil_ = only_idx_({"fib"}, "fib"), only_idx_({"evil"}, "evil")
    def tab_(idx_, id_):
        m_ = re.search(rf'(?s)<h2 id="{id_}">[^<]*</h2>.*?<table[^>]*>(.*?)</table>', idx_)
        return m_.group(1) if m_ else ""
    check("generate: an empty Compiles or Refused table keeps its headings, with a row saying it has no programs",
          "<th>Blocked by</th>" in tab_(only_fib_, "refused") and "<td colspan=5>None.</td>" in tab_(only_fib_, "refused")
          and "Theorem</th>" in tab_(only_evil_, "compiles") and "None yet.</td>" in tab_(only_evil_, "compiles")
          and not table_problems(only_fib_) and not table_problems(only_evil_)
          and 'href="p/fib.html"' in tab_(only_fib_, "compiles") and 'href="p/evil.html"' in tab_(only_evil_, "refused"))
    # Settled ruling 12: with benchmark results the index keeps the summary
    # columns only (lean-cc -O1 against gcc -O1 and clang -O1), so the
    # programs table fits the 1165 px of the content column (measured in
    # headless Chromium when it had four numeric columns: they left 227
    # px at 1280 px; this check counts columns, it measures no width);
    # every level is on the program pages. The fourth text
    # column is the Theorem column (#698); Blocked by is the Refused
    # table's.
    thead2 = re.search(r"(?s)<h2 id=.compiles.>Compiles</h2>.*?<thead>(.*?)</thead>", idx2).group(1)
    heads2 = re.findall(r"<th[ >]", thead2)
    nums2 = re.findall(r'<th class="num">', thead2)
    check("generate: with benchmark results, the index's programs table has at most 6 numeric columns "
          "(ruling 12)" + ("" if len(nums2) <= 6 else f": {len(nums2)}"),
          len(nums2) == 6 and "-O0" not in thead2 and "-Os" not in thead2 and "size vs" not in idx2
          and len(heads2) == 4 + 3 + 6 + 1)
    pg2 = open(os.path.join(out2, "p", "coremark.html"), encoding="utf-8").read()
    per2 = re.search(r"(?s)<th>lean-cc -O1 against</th>.*?</table>", pg2)
    rows2 = {m.group(1): [re.sub(r"<[^>]*>", "", c_) for c_ in re.findall(r'<td class="num">(.*?)</td>', m.group(2))]
             for m in re.finditer(r"<tr><td>([a-z ]+)</td>(.*?)</tr>", per2.group(0) if per2 else "")}
    check("offered_pairs: runtimes against -O0 to -O3 only, sizes against gcc -O1 and -Os; documented",
          (("gcc", "-Os"), True) not in gen.offered_pairs() and (("gcc", "-Os"), False) in gen.offered_pairs()
          and "a timed `-Os` baseline's median is shown, but not" in open(os.path.join(ROOT, "docs", "TRACKER.md"), encoding="utf-8").read().replace("\n", " "))
    check("generate: a program page shows lean-cc -O1 against every baseline level",
          per2 is not None and set(rows2) == {"gcc runtime", "clang runtime", "gcc size"}
          and all(len(v) == 5 for v in rows2.values())
          # (every ratio from the committed files is marked †: they are
          # from the shared development host, host.note)
          and rows2["gcc runtime"][1] == "1.00×†" and rows2["gcc size"][1] == "1.00×†"
          and rows2["gcc size"][0] == "" and rows2["gcc size"][4] != "")
    for d_ in (outdir, out2):
        for page in sorted(glob.glob(os.path.join(d_, "**", "*.html"), recursive=True)):
            name_ = os.path.relpath(page, work)
            with open(page, encoding="utf-8") as f:
                probs_ = table_problems(f.read())
            check(f"generate: {name_}: every table's heading and cells line up (columns, alignment)"
                  + (f": {probs_[0]}" if probs_ else ""), not probs_)
    check("generate: the results files read are named on the benchmark page",
          "<code>lean-O1.json</code>" in open(os.path.join(out2, "p", "coremark.html"), encoding="utf-8").read())
    # --- What the runtimes measure: every runtime cell links to the exact
    # sources at the revision measured, and the build, run and timing.
    rt_cache_ = "/c/bench"
    # The collection's revision: another commit than this checkout's, where
    # there is one, so that a link at the checkout's HEAD is caught.
    # A commit of HEAD's tree whose parent is HEAD (an unreferenced object,
    # the same every run): never this checkout's HEAD, even in a shallow
    # clone, and it has every path HEAD has.
    rt_commit_ = subprocess.run(["git", "-C", ROOT, "commit-tree", "-p", "HEAD", "-m", "tracker_test", "HEAD^{tree}"],
                                capture_output=True, text=True,
                                env=dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
                                         GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t",
                                         GIT_AUTHOR_DATE="2000-01-01T00:00:00Z",
                                         GIT_COMMITTER_DATE="2000-01-01T00:00:00Z")).stdout.strip()
    check("tracker_test: a measured revision other than HEAD", re.fullmatch(r"[0-9a-f]{40}", rt_commit_)
          and rt_commit_ != head_rev_)
    rt_man_ = gen.manifest_file_records(os.path.join(ROOT, "tests", "MANIFEST"))
    rt_rev_ = {n_: m_.group(1) for n_, r_ in rt_man_.items()
               for m_ in [re.match(r"git ([0-9a-f]{40})\b", r_.get("revision", ""))] if m_}

    def rt_build_(name_, gen_srcs_=()):
        # collect.py's description, as after a generation step that wrote GEN_SRCS_.
        # A benchmark row's sources are bench/run.py's, under its cache
        # (collect.py points both at one $BENCH_CACHE).
        p_ = collect.Program(toml_rows_[name_], br, br.CACHE if toml_rows_[name_].get("bench") else rt_cache_)
        if gen_srcs_:
            p_.gendir = "/w/gen"
            p_.srcs += [os.path.join(p_.gendir, s_) for s_ in gen_srcs_]
        return verified_build_(toml_rows_[name_], p_.describe())

    def rt_row_(name_, kind_, timed_=True, gen_srcs_=()):
        row_ = toml_rows_[name_]
        run_ = lambda m_: dict(status="ok", compile_seconds=0.1, units={}, run="same",
                               runtime=dict(median=m_, samples=[m_] * 5))
        res_ = {"lean-cc": {"-O1": run_(0.3)}, "gcc": {"-O1": dict(run_(0.2), run="reference")},
                "clang": {"-O1": run_(0.25)}} if timed_ else {}
        return dict(name=name_, title=row_["title"], kind=kind_, record=row_.get("record", "repo"),
                    bench=row_.get("bench", []), units=[], results=res_, diagnostics=[], other_errors=[],
                    build=rt_build_(name_, gen_srcs_))
    rt_res_ = dict(results, levels=["-O1"], commit=rt_commit_, run_reps=5, inputs=br.input_fingerprints(),
                   compilers=dict(results["compilers"], clang=dict(version="clang 18", available=True)),
                   programs=[rt_row_("fib", "classic"), rt_row_("hanoi", "classic"),
                             rt_row_("bcon-sha256", "software"), rt_row_("linux-lib", "software", gen_srcs_=()),
                             rt_row_("sqlite3-shell", "software"),
                             rt_row_("lean-binarytrees", "software", gen_srcs_=("binarytrees.c",)),
                             rt_row_("lua", "benchmark", timed_=False),
                             rt_row_("embench-md5sum", "benchmark", timed_=False)])
    rt_path_ = os.path.join(work, "rt.json")
    with open(rt_path_, "w") as f:
        json.dump(rt_res_, f)
    rt_out_ = os.path.join(work, "site-rt")
    # Every committed results file: the gcc, clang and lean-cc ones.
    rt_benchfiles_ = sorted(glob.glob(os.path.join(ROOT, "bench", "results", "*.json")))
    rt_rc_ = gen.main(["--results", rt_path_, "--out", rt_out_, "--bench"] + rt_benchfiles_)
    rt_idx_ = open(os.path.join(rt_out_, "index.html"), encoding="utf-8").read()
    rt_pages_ = {n_: open(os.path.join(rt_out_, "p", n_ + ".html"), encoding="utf-8").read()
                 for n_ in ("fib", "hanoi", "bcon-sha256", "linux-lib", "sqlite3-shell", "lean-binarytrees",
                            "lua", "embench-md5sum")}
    REPO_LINK_ = re.compile(re.escape(gen.REPO_URL) + r"/(?:blob|tree)/([^/\"]+)/([^\"#]+)")
    UP_LINK_ = re.compile(r"https://github\.com/([^/\"]+)/([^/\"]+)/blob/([^/\"]+)/([^\"#]+)")

    def rt_section_(page_, anchor_):
        # From the anchor's heading to the next heading of the same or a higher level.
        m_ = re.search(rf'<h([2-4]) id="{re.escape(anchor_)}">', page_)
        if not m_:
            return ""
        end_ = re.compile(rf"<h[2-{m_.group(1)}][ >]").search(page_, m_.end())
        return page_[m_.start():end_.start() if end_ else len(page_)]

    def rt_bad_links_(sec_):
        # A repository link not at the measured revision, or to a path that
        # revision lacks; an upstream GitHub link not at its record's commit.
        bad_ = []
        for rev_, path_ in REPO_LINK_.findall(sec_):
            path_ = urllib.parse.unquote(html.unescape(path_))
            ok_ = rev_ == rt_commit_ and subprocess.run(["git", "-C", ROOT, "cat-file", "-e", f"{rev_}:{path_}"],
                                                       capture_output=True).returncode == 0
            if not ok_:
                bad_.append(path_)
        for o_, r_, ref_, path_ in UP_LINK_.findall(sec_):
            if (o_, r_) == tuple(gen.REPO_URL.split("/")[-2:]):
                # This repository's own links: checked above, so only at the revision.
                if ref_ != rt_commit_:
                    bad_.append(f"{path_}@{ref_}")
                continue
            recs_ = [n_ for n_, x_ in rt_man_.items() if x_.get("upstream", "").rstrip("/").lower()
                     == f"https://github.com/{o_}/{r_}".lower() or any(
                         f"/{o_}/{r_}/" in u_ for u_ in x_["fetch"].values())]
            # The exact ref the record pins: the commit or tag of its fetch URLs.
            refs_ = set()
            for n_ in recs_:
                for u_ in rt_man_[n_]["fetch"].values():
                    m_ = (re.search(r"raw\.githubusercontent\.com/[^/]+/[^/]+/([^/]+)/", u_)
                          or re.search(r"/archive/(?:refs/tags/)?([^/]+?)\.(?:tar\.gz|zip)$", u_))
                    if m_:
                        refs_.add(m_.group(1))
            if ref_ not in refs_:
                bad_.append(f"{o_}/{r_}@{ref_}")
        return bad_
    # The programs table's runtime cells, by column (host runtime vs, runtime vs).
    rt_thead_ = re.search(r"(?s)<h2 id=.compiles.>Compiles</h2>.*?<thead><tr>(.*?)</tr>", rt_idx_).group(1)
    rt_cols_, j_ = {}, 0
    for attrs_, inner_ in re.findall(r"<th([^>]*)>(.*?)</th>", rt_thead_):
        span_ = int((re.search(r"colspan=(\d+)", attrs_) or re.match("()", "")).group(1) or 1)
        label_ = re.sub(r"<[^>]*>", "", inner_)
        if label_ in ("host runtime vs", "runtime vs"):
            rt_cols_.update({j_ + k_: label_ for k_ in range(span_)})
        j_ += span_
    rt_cells_, rt_unlinked_, rt_badsec_, rt_cellcols_ = [], [], [], set()
    for row_ in re.findall(r'(?s)<tr><td class="name">.*?</tr>', rt_idx_):
        name_ = re.search(r'href="p/([a-z0-9-]+)\.html"', row_).group(1)
        for k_, cell_ in enumerate(re.findall(r"(?s)<td[^>]*>(.*?)</td>", row_)):
            if k_ not in rt_cols_ or cell_ in ("—", ""):
                continue
            rt_cells_.append((name_, rt_cols_[k_]))
            rt_cellcols_.add((name_, k_))
            # A ratio that is not protocol-grade carries its † mark.
            m_ = re.fullmatch(r'<a href="p/([a-z0-9-]+)\.html#([a-z0-9-]+)">[0-9.]+×</a>'
                              r'(?:<sup title="not protocol-grade: [^"<>]*"><a href="#runtime-files">†</a></sup>)?', cell_)
            want_ = ("host-measured" if rt_cols_[k_] == "host runtime vs"
                     else "bench-measured-" + toml_rows_[name_].get("bench", ["?"])[0])
            if not m_ or m_.group(1) != name_ or m_.group(2) != want_:
                rt_unlinked_.append((name_, cell_))
                continue
            sec_ = rt_section_(rt_pages_.get(name_, ""), m_.group(2))
            # The link of the first source measured: the row's build's, or
            # the workload's in bench/run.py's table.
            first_ = (next(p_ for p_ in rt_res_["programs"] if p_["name"] == name_)["build"]["sources"][0]
                      if rt_cols_[k_] == "host runtime vs" else
                      gen.bench_source(collect.workload_table(br)[want_[len("bench-measured-"):]]["target"]["srcs"][0]))
            needle_ = ('href="' + html.escape(f"{gen.REPO_URL}/blob/{rt_commit_}/{first_['repo']}") + '"' if "repo" in first_
                       else 'href="' + html.escape((gen.record_link(rt_man_, first_["record"], first_["path"]) or ("?",))[0]) + '"'
                       if "record" in first_ else f"<code>generated/{first_.get('generated')}</code>")
            if not sec_ or needle_ not in sec_ or rt_bad_links_(sec_):
                rt_badsec_.append((name_, m_.group(2), rt_bad_links_(sec_)))
    check("generate: every runtime cell on the index links to its program page's account of what was measured, "
          "with source links at the measured revision that it has"
          + (f": unlinked {rt_unlinked_}, bad {rt_badsec_}" if rt_unlinked_ or rt_badsec_ else ""),
          rt_rc_ == 0 and {c_[1] for c_ in rt_cells_} == {"host runtime vs", "runtime vs"}
          and ("fib", "runtime vs") in rt_cells_ and ("bcon-sha256", "host runtime vs") in rt_cells_
          # Both baselines of both columns (gcc and clang), host and protocol.
          and all((n_, k_) in rt_cellcols_ for n_ in ("fib", "hanoi") for k_ in rt_cols_)
          and len(rt_cols_) == 4
          and not rt_unlinked_ and not rt_badsec_)
    check("generate: both runtime column headings link to the index's section on what the runtimes measure",
          rt_thead_.count('<a href="#runtimes">') == 2
          and all('<a href="#runtimes">' in inner_ for _, inner_ in re.findall(r"<th([^>]*)>(.*?)</th>", rt_thead_)
                  if re.sub(r"<[^>]*>", "", inner_) in ("host runtime vs", "runtime vs"))
          and '<h2 id="runtimes">What the runtimes measure</h2>' in rt_idx_
          and not rt_bad_links_(rt_section_(rt_idx_, "runtimes"))
          and all(f"/tree/{rt_commit_}/bench/{d_}\"" in rt_idx_ for d_ in ("embench", "lua"))
          and f"/blob/{rt_commit_}/docs/BENCHMARKS.md\"" in rt_idx_)
    # Codex round 16: gcc -O1 is a reference only if its timed runs agree.
    check("generate: the index says gcc -O1's run is the reference only if it exits 0 and its timed runs match it",
          gen.esc("(the reference, if that run exits 0 and its timed runs all match it)")
          in rt_section_(rt_idx_, "runtimes"))
    # Each program page: its sources, defines, arguments, inputs and driver.
    fibw_ = next(w_ for w_ in br.WORKLOADS if w_["name"] == "fib")
    sha_sec_ = rt_section_(rt_pages_["bcon-sha256"], "host-measured")
    lnx_sec_ = rt_section_(rt_pages_["linux-lib"], "host-measured")
    rt_blob_ = lambda p_: f'href="{gen.REPO_URL}/blob/{rt_commit_}/{p_}"'
    check("generate: a program page's host runtimes give its sources, defines and arguments at the measured "
          "revision (fib's defines are bench/run.py's)",
          fibw_["defs"] and all(d_ in rt_section_(rt_pages_["fib"], "host-measured") for d_ in fibw_["defs"])
          and rt_blob_("scripts/tracker/classics/fib.c") in rt_section_(rt_pages_["fib"], "host-measured")
          and "./PROGRAM -noinit :memory:" in rt_section_(rt_pages_["sqlite3-shell"], "host-measured")
          # The amalgamation's members, by their paths in its zip (its top
          # directory is the zip's name).
          and all(re.search(re.escape(f'<a href="{u_}">{u_.rsplit("/", 1)[-1]}</a>: ') + r"[^<]*(<code>[^<]*</code>, )*"
                            + re.escape(f"<code>{u_.rsplit('/', 1)[-1][:-4]}/{m_}</code>"),
                            rt_section_(rt_pages_["sqlite3-shell"], "host-measured"))
                  for u_ in [next(u_ for u_ in rt_man_["sqlite"]["fetch"].values() if "amalgamation" in u_)]
                  for m_ in ("shell.c", "sqlite3.c"))
          and rt_blob_("scripts/tracker/packages/sqlite3-shell.sql") in rt_pages_["sqlite3-shell"])
    check("generate: a library run through a driver links the driver and the library's upstream file at its "
          "record's commit, and says what the driver calls",
          rt_blob_("bench/libs/bcon-sha256.c") in sha_sec_
          and f"https://github.com/B-Con/crypto-algorithms/blob/{rt_rev_['b-con-crypto']}/sha256.c" in sha_sec_
          and gen.HARNESS_CALLS["bench/libs/bcon-sha256.c"] in sha_sec_
          and rt_blob_("scripts/tracker/packages/linux/driver.c") in lnx_sec_
          and rt_blob_("scripts/tracker/packages/linux/inflate-data.h") in lnx_sec_
          and f"https://github.com/torvalds/linux/blob/{rt_rev_['linux-lib']}/lib/gen_crc32table.c" in lnx_sec_
          and rt_blob_("scripts/tracker/packages/linux/gen-crc32table.sh") in lnx_sec_
          # Every upstream unit at its exact path, from the row's srcs (not the link helper).
          and all(f'href="https://github.com/torvalds/linux/blob/{rt_rev_["linux-lib"]}/{u_}"' in lnx_sec_
                  for u_ in toml_rows_["linux-lib"]["srcs"])
          # Include directories: a record's fetched headers under it, a GitHub
          # archive's root as its tree, another archive's as its member path.
          and f"https://github.com/torvalds/linux/blob/{rt_rev_['linux-lib']}/include/linux/zlib.h" in lnx_sec_
          and f'href="https://github.com/B-Con/crypto-algorithms/tree/{rt_rev_["b-con-crypto"]}"' in sha_sec_
          and "its headers are that archive" in rt_section_(rt_pages_["sqlite3-shell"], "host-measured"))
    lbt_sec_ = rt_section_(rt_pages_["lean-binarytrees"], "host-measured")
    check("generate: a generated unit names its generation step and the record file it is generated from",
          "<code>generated/binarytrees.c</code>" in lbt_sec_ and rt_blob_("scripts/tracker/packages/lean/emit.sh") in lbt_sec_
          and f"https://github.com/leanprover/lean4/blob/{rt_rev_['lean4-compile-bench']}/tests/compile_bench/binarytrees.lean"
          in lbt_sec_ and "/w/gen" not in json.dumps(rt_res_["programs"][5]["build"]))
    # Protocol numbers on a program page (gcc baselines too): bench/'s own
    # inputs linked, checked against the results files' fingerprints.
    rt_bsec_ = {n_: rt_section_(rt_pages_[n_], "bench-measured") for n_ in ("fib", "lua", "embench-md5sum")}
    check("generate: a program page's protocol runtimes link docs/BENCHMARKS.md, bench/run.py and the workload's "
          "sources and inputs in bench/ at the measured revision, which the results files' fingerprints match",
          all(rt_blob_("docs/BENCHMARKS.md") in s_ and rt_blob_("bench/run.py") in s_
              and "so those linked files are the ones measured" in s_ and not rt_bad_links_(s_)
              for s_ in rt_bsec_.values())
          # The third-party files: claimed as measured only with the same manifest.
          and all(("the manifest the results were measured with" in rt_bsec_[n_])
                  == (g1_["protocol"]["inputs"]["manifest_sha256"] == rt_res_["inputs"]["manifest_sha256"])
                  and ("measured with another tests/MANIFEST" in rt_bsec_[n_])
                  != (g1_["protocol"]["inputs"]["manifest_sha256"] == rt_res_["inputs"]["manifest_sha256"])
                  for n_ in ("lua", "embench-md5sum"))
          and "tests/MANIFEST" not in rt_bsec_["fib"].split("so those linked files")[1].split("</li>")[0]
          # Only the fingerprinted inputs are claimed: fib's source, Lua's two scripts.
          and "(<code>scripts/tracker/classics/fib.c</code>) are the collection revision" in rt_bsec_["fib"]
          and all(f"(<code>bench/lua/{w_}.lua</code>) are" in rt_section_(rt_pages_["lua"], f"bench-measured-lua-{w_}")
                  for w_ in ("tables", "objects"))
          # Embench's harness: what it calls.
          and "<code>warm_caches(WARMUP_HEAT)</code>" in rt_bsec_["embench-md5sum"]
          and "<code>verify_benchmark</code>" in rt_bsec_["embench-md5sum"]
          and rt_blob_("bench/lua/tables.lua") in rt_bsec_["lua"] and rt_blob_("bench/lua/objects.lua") in rt_bsec_["lua"]
          and all(rt_blob_("bench/expected.tsv") in s_ for s_ in rt_bsec_.values())
          and {"bench/expected.tsv", "bench/run.py", "docs/BENCHMARKS.md", "scripts/tracker/collect.py",
               "scripts/tracker/programs.toml", "bench/embench", "bench/lua", "scripts/tracker/classics"}
          <= set(collect.method_paths(br, "scripts/tracker/programs.toml"))
          and rt_blob_("bench/embench/harness.c") in rt_bsec_["embench-md5sum"]
          and rt_blob_("bench/embench/support.h") in rt_bsec_["embench-md5sum"]
          and f"https://github.com/embench/embench-iot/blob/{rt_rev_['embench-iot']}/src/md5sum/md5.c"
          in rt_bsec_["embench-md5sum"]
          and "-DGLOBAL_SCALE_FACTOR=3000" in rt_bsec_["embench-md5sum"]
          and "the recorded median of 5 timed runs (by its recorded samples) after 1 warm-up" in rt_bsec_["fib"])
    # The fingerprint check can fail: a revision whose fib.c is not the one
    # measured says so instead.
    rt_res2_ = dict(rt_res_, inputs=dict(rt_res_["inputs"], repo=dict(rt_res_["inputs"]["repo"],
                                                                     **{"scripts/tracker/classics/fib.c": "0" * 64})))
    rt_fib2_ = rt_section_(gen.program_html(rt_res2_["programs"][0], rt_res2_, gen.load_bench(benchfiles + leanfiles),
                                            ubs, {}, gen.REPO_URL), "bench-measured")
    def rt_bench_with_manifest_(sha_):
        # The committed results files, each with its manifest fingerprint replaced.
        paths_ = []
        for f_ in benchfiles + leanfiles:
            with open(f_) as g_:
                d_ = json.load(g_)
            d_["protocol"]["inputs"]["manifest_sha256"] = sha_
            q_ = os.path.join(work, "rtm-" + sha_[:4] + "-" + os.path.basename(f_))
            with open(q_, "w") as g_:
                json.dump(d_, g_)
            paths_.append(q_)
        return gen.load_bench(paths_)
    with open(benchfiles[0]) as g_:
        sur_ = json.load(g_)
    sur_["host"]["os"] = "Linux \ud800"
    sur_p_ = os.path.join(work, "surrogate-" + os.path.basename(benchfiles[0]))
    with open(sur_p_, "w") as g_:
        json.dump(sur_, g_)
    try:
        gen.load_bench([sur_p_])
        sur_ok_ = False
    except gen.DataError as e_:
        sur_ok_ = "not UTF-8" in str(e_)
    check("generate: a results file with text that is not UTF-8 (a lone surrogate) is a data error, not a crash "
          "while the page is written", sur_ok_)
    rt_md5_ = lambda r_, b_: rt_section_(gen.program_html(r_["programs"][7], r_, b_, ubs, {}, gen.REPO_URL),
                                         "bench-measured")
    rt_same_ = rt_md5_(rt_res_, rt_bench_with_manifest_(rt_res_["inputs"]["manifest_sha256"]))
    rt_diff_ = rt_md5_(rt_res_, rt_bench_with_manifest_("0" * 64))
    rt_nolink_ = rt_md5_(dict(rt_res_, inputs=dict(rt_res_["inputs"], manifest_sha256="1" * 64)),
                         rt_bench_with_manifest_("1" * 64))
    check("generate: protocol sources whose fingerprints differ from the measured ones are not claimed as measured, "
          "nor third-party files under another manifest, nor linked without the collection's manifest",
          "does not establish that the recipe and files above are what they measured" in rt_fib2_ and "its scripts/tracker/classics/fib.c differs from the collection checkout" in rt_fib2_
          and "are the ones measured" not in rt_fib2_
          and "the manifest the results were measured with" in rt_same_ and "another tests/MANIFEST" not in rt_same_
          and "the manifest the results were measured with" not in rt_diff_
          and "gcc -O1" in rt_diff_.split("measured with another tests/MANIFEST")[0].rsplit("pins;", 1)[-1]
          and "The third-party files are not linked" in rt_nolink_ and "github.com/embench" not in rt_nolink_
          and "linked at the collection" not in rt_nolink_)
    rt_nob_ = dict(rt_res_, programs=[{k_: v_ for k_, v_ in rt_res_["programs"][0].items() if k_ != "build"}])
    check("generate: a row with host runtimes but no build description is a data error",
          raises(lambda: gen.check_build_rows(rt_nob_)) and not raises(lambda: gen.check_build_rows(rt_res_)))
    rt_other_ = gen.link_context(dict(rt_res_, inputs=dict(rt_res_["inputs"], manifest_sha256="0" * 64)), gen.REPO_URL)
    rt_sha_src_ = next(s_ for s_ in rt_res_["programs"][2]["build"]["sources"] if "record" in s_)
    check("generate: with another tests/MANIFEST than the collection's, record files are not linked",
          rt_other_["recs"] is None and "<a " not in gen.source_html(rt_sha_src_, rt_other_)
          and "<a " in gen.source_html(rt_sha_src_, gen.link_context(rt_res_, gen.REPO_URL)))
    # The link and command helpers: paths URL-encoded, the manifest read as
    # bench/fetch.sh reads it, arguments quoted unless placeholders.
    rt_hash_ctx_ = dict(gen.link_context(rt_res_, gen.REPO_URL), verified={"a#b c.c"})
    # The link checker decodes the path: a correct encoded link to a file
    # the revision has passes, one to a file it lacks does not.
    rt_enc_ = gen.source_html({"repo": "scripts/tracker/classics/fib.c"},
                              dict(rt_hash_ctx_, verified={"scripts/tracker/classics/fib.c"}))
    check("tracker_test: the link checker decodes URL paths",
          not rt_bad_links_(rt_enc_.replace("fib.c", "f%69b.c"))
          and rt_bad_links_(rt_enc_.replace("fib.c", "f%23b.c")))
    rt_mrec_ = gen.manifest_records("[r1]  \nupstream: https://x/y\nfetch: " + "0" * 64 + "  a.c   https://x/a.c\n"
                                    "  # c\n[r2]\nrevision: v1\n")
    check("generate: a linked path is URL-encoded; a manifest header with trailing spaces starts its record; "
          "every real argument is quoted (one with a space stays one) and placeholders are not",
          gen.repo_url(rt_hash_ctx_, "a#b c.c").endswith("/a%23b%20c.c")
          and rt_mrec_.get("r1", {}).get("upstream") == "https://x/y" and rt_mrec_["r1"]["fetch"] == {"a.c": "https://x/a.c"}
          and rt_mrec_.get("r2", {}).get("revision") == "v1" and "revision" not in rt_mrec_["r1"]
          and gen.cmd_html([gen.Ph("./PROGRAM"), "A B", "-DX=\"y\""]) == "<code>" + gen.esc("./PROGRAM 'A B' '-DX=\"y\"'") + "</code>"
          and " -IDIR " in lnx_sec_ and "-I DIR" not in lnx_sec_
          and "from the repository's top directory with <code>CC</code> set to the collection's gcc" in lnx_sec_)
    # Every run row of programs.toml: a driver row says what its driver
    # calls; every third-party unit, generation input and repository input
    # resolves to a link.
    rt_unres_, rt_nodrv_ = [], []
    for n_, row_ in toml_rows_.items():
        if not row_.get("run"):
            continue
        if row_.get("repo_srcs") and not row_.get("driver_calls"):
            rt_nodrv_.append(n_)
        b_ = collect.Program(row_, br, br.CACHE if row_.get("bench") else rt_cache_).describe()
        for s_ in b_["sources"] + b_["gen_inputs"]:
            if "record" in s_ and gen.record_link(rt_man_, s_["record"], s_["path"]) is None:
                rt_unres_.append(f"{n_}: {s_['record']}/{s_['path']}")
            if "other" in s_:
                rt_unres_.append(f"{n_}: {s_['other']}")
            if "repo" in s_ and not os.path.isfile(os.path.join(ROOT, s_["repo"])):
                rt_unres_.append(f"{n_}: {s_['repo']}")
        for s_ in b_["inputs"] + ([b_["stdin"]] if b_["stdin"] else []) + b_["driver"] + b_["gen"][:1]:
            if "repo" not in s_ or not os.path.isfile(os.path.join(ROOT, s_["repo"])):
                rt_unres_.append(f"{n_}: input {s_}")
    check("programs.toml: every row run through a driver says what it calls (driver_calls), and every file a "
          f"run row is built or run from resolves to a link (unresolved: {rt_unres_}; no driver_calls: {rt_nodrv_})",
          not rt_unres_ and not rt_nodrv_)
    # A file the collection did not check (verified) is not linked at the
    # revision, nor claimed as measured; nor is any repository file when
    # nothing is recorded as checked.
    rt_unv_ = lambda v_: [x_ for x_ in v_ if x_ != "scripts/tracker/classics/fib.c"]
    rt_fibu_ = dict(rt_res_["programs"][0], build=dict(rt_res_["programs"][0]["build"],
                                                       verified=rt_unv_(rt_res_["programs"][0]["build"]["verified"])))
    rt_modp_ = gen.program_html(rt_fibu_, dict(rt_res_, verified=rt_unv_(rt_res_["verified"])),
                                gen.load_bench(benchfiles + leanfiles), ubs, {}, gen.REPO_URL)
    rt_unk_ = gen.link_context(dict(rt_res_, verified=None), gen.REPO_URL)
    check("generate: a source the collection did not check is not linked at the revision nor claimed as measured",
          rt_blob_("scripts/tracker/classics/fib.c") not in rt_modp_
          and "not checked to be the revision's in the collection's checkout" in rt_section_(rt_modp_, "host-measured")
          and "does not establish that the recipe and files above are what they measured" in rt_section_(rt_modp_, "bench-measured")
          and "scripts/tracker/classics/fib.c was not checked" in rt_section_(rt_modp_, "bench-measured")
          and rt_blob_("scripts/tracker/collect.py") in rt_modp_
          and gen.repo_url(rt_unk_, "scripts/tracker/collect.py") is None
          and rt_blob_("scripts/tracker/classics/fib.c") in rt_pages_["fib"])
    # The collector's check (clean_at): a path at the commit with nothing
    # changed under it, with HEAD still the commit.
    rt_probe_ = os.path.join(ROOT, "scripts", "tracker", "classics", f".clean-at-probe-{os.getpid()}")
    rt_cl_ = ["scripts/tracker/classics", "scripts/tracker/classics/fib.c", "build/fib.c", "no/such/file.c"]
    rt_fibclean_ = subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--ignored", "--",
                                   "scripts/tracker/classics"], capture_output=True, text=True).stdout == ""
    rt_before_ = collect.clean_at(head_rev_, rt_cl_)
    with open(rt_probe_, "w") as f:
        f.write("x")
    try:
        rt_during_ = collect.clean_at(head_rev_, rt_cl_)
    finally:
        os.remove(rt_probe_)
    check("collect: clean_at keeps only paths that are at the commit, unchanged in the checkout (an untracked "
          "file under a directory changes it), with HEAD the commit",
          (not rt_fibclean_ or rt_before_ == {"scripts/tracker/classics", "scripts/tracker/classics/fib.c"})
          and "scripts/tracker/classics" not in rt_during_ and "build/fib.c" not in rt_before_ | rt_during_
          and "no/such/file.c" not in rt_before_ and collect.clean_at(rt_commit_, rt_cl_) == set()
          and collect.clean_at(None, rt_cl_) == set())
    # The program page's own runtime numbers link to their sections.
    rt_fibp_ = rt_pages_["fib"]
    rt_hostrow_ = re.search(r"(?s)<h2>Host runtime</h2>.*?<tr><td>lean-cc</td>(.*?)</tr>", rt_fibp_)
    rt_benchrow_ = re.search(r"(?s)<h3>fib</h3>.*?<tr><td>gcc</td>(.*?)</tr>", rt_fibp_)
    rt_ratiorow_ = re.search(r"(?s)<tr><td>gcc runtime</td>(.*?)</tr>", rt_fibp_)
    check("generate: a program page's host and protocol medians and runtime ratios link to what was measured",
          rt_hostrow_ and '<a href="#host-measured">300 ms</a>' in rt_hostrow_.group(1)
          and rt_benchrow_ and re.search(r'<a href="#bench-measured-fib">[0-9.]+ (ms|s)</a> / [0-9]+ B', rt_benchrow_.group(1))
          and rt_ratiorow_ and re.search(r'<a href="#bench-measured-fib">[0-9.]+×</a>', rt_ratiorow_.group(1))
          and '<div id="bench-measured-fib"' not in rt_fibp_ and '<h4 id="bench-measured-fib">' in rt_fibp_)
    # An unpinned results file is not described as pinned; a smoke-mode
    # file is described by the smoke recipe and checked against it; a file
    # of unrecorded mode against none.
    cmt_ = collect.workload_table(br)["coremark"]
    rt_smoke_ = json.loads(json.dumps(g1_))
    rt_smoke_["host"]["pinned_cpu"] = None
    rt_smoke_["protocol"]["mode"] = "smoke"
    rt_smoke_["workloads"]["coremark"].update(args=cmt_["smoke"]["recorded_args"], build_id=cmt_["smoke"]["build_id"])
    rt_smoke_["workloads"]["coremark"]["validation_run"]["args"] = cmt_["smoke"]["validate"]["args"]
    rt_smoke_["_file"] = "smoke.json"
    rt_cm_ = dict(rt_row_("fib", "classic", timed_=False), name="coremark", bench=["coremark"])

    def rt_cmsec_of_(gcc_file_):
        b_ = dict(gen.load_bench(benchfiles))
        b_[("gcc", "-O1")] = {"runtime": [gcc_file_], "size": [gcc_file_]}
        return rt_section_(gen.program_html(rt_cm_, rt_res_, b_, ubs, {}, gen.REPO_URL), "bench-measured")
    rt_cmsec_ = rt_cmsec_of_(rt_smoke_)
    rt_smokebad_ = json.loads(json.dumps(rt_smoke_))
    rt_smokebad_["workloads"]["coremark"]["args"] = cmt_["target"]["recorded_args"]
    check("generate: an unpinned file is said to be unpinned, and a smoke-mode file gets the smoke recipe and is "
          "checked against it",
          "not pinned to a CPU" in rt_cmsec_ and "pinned to CPU None" not in rt_cmsec_
          and "Run (smoke mode)" in rt_cmsec_ and "Run (target mode)" in rt_cmsec_
          and " ".join(cmt_["smoke"]["recorded_args"]) in rt_cmsec_ and " ".join(cmt_["target"]["recorded_args"]) in rt_cmsec_
          and "gcc -O1: it ran" not in rt_cmsec_ and "gcc -O1: its untimed" not in rt_cmsec_
          and "gcc -O1: it ran " + " ".join(cmt_["target"]["recorded_args"]) in rt_cmsec_of_(rt_smokebad_))
    rt_nomode_ = json.loads(json.dumps(g1_))
    del rt_nomode_["protocol"]["mode"]
    del rt_nomode_["host"]["pinned_cpu"]
    rt_nomsec_ = rt_cmsec_of_(rt_nomode_)
    check("generate: a file of unrecorded mode is shown with both recipes and checked against neither; an "
          "unrecorded pinning is not an unpinned run",
          "mode not recorded" in rt_nomsec_ and "gcc -O1: its mode is not recorded" in rt_nomsec_
          and " ".join(cmt_["target"]["recorded_args"]) in rt_nomsec_.split("gcc -O1: its mode is not recorded")[1]
          and "Run (smoke mode)" in rt_nomsec_ and "Run (target mode)" in rt_nomsec_
          and "LUA_INIT_5_4" in rt_section_(rt_pages_["lua"], "bench-measured-lua-tables")
          and "LUA_INIT_5_4" not in rt_nomsec_
          and "<code>REPO/</code><a href=" in rt_section_(rt_pages_["lua"], "bench-measured-lua-tables")
          and "./PROGRAM</code> <code>REPO/</code>" in rt_section_(rt_pages_["lua"], "bench-measured-lua-tables")
          # The displayed run is bench/run.py's: its script, then its other arguments.
          and all(re.search(re.escape(f"/{x_[1]}\"><code>{x_[1]}</code></a> ")
                            + re.escape(" ".join(a_ for a_ in w_["args"] if isinstance(a_, str))) + r"[ ,.]",
                            rt_section_(rt_pages_["lua"], f"bench-measured-{w_['name']}"))
                  for w_ in br.WORKLOADS if w_["name"] in ("lua-tables", "lua-objects")
                  for x_ in [next(a_ for a_ in w_["args"] if not isinstance(a_, str))])
          and "its CPU pinning not recorded" in rt_nomsec_ and "not pinned to a CPU" not in rt_nomsec_
          and "are the ones measured" not in rt_nomsec_)
    # The untimed runs: a recorded reference file other than the recipe's
    # is a discrepancy; an argument-only one is not called a file one.
    rt_nb_ = dict(rt_row_("fib", "classic", timed_=False), name="bg-nbody", bench=["bg-nbody"])
    rt_g1f_ = next(f_ for f_ in benchfiles if os.path.basename(f_) == "gcc-O1.json")

    def rt_wlsec_(row_, wl_, edit_):
        with open(rt_g1f_) as g_:
            d_ = json.load(g_)
        edit_(d_["workloads"][wl_])
        q_ = os.path.join(work, f"rt-edit-{wl_}.json")
        with open(q_, "w") as g_:
            json.dump(d_, g_)
        return rt_section_(gen.program_html(row_, rt_res_, gen.load_bench([q_]), ubs, {}, gen.REPO_URL),
                           "bench-measured")
    rt_nbok_ = rt_wlsec_(rt_nb_, "bg-nbody", lambda w_: None)
    rt_nbref_ = rt_wlsec_(rt_nb_, "bg-nbody", lambda w_: w_["reference_check"].update(file="benchmarksgame/fasta-output.txt"))

    def rt_samemanifest_(edit_):
        with open(rt_g1f_) as g_:
            d_ = json.load(g_)
        d_["protocol"]["inputs"]["manifest_sha256"] = rt_res_["inputs"]["manifest_sha256"]
        edit_(d_["workloads"]["bg-nbody"])
        q_ = os.path.join(work, "rt-same-nb.json")
        with open(q_, "w") as g_:
            json.dump(d_, g_)
        return rt_section_(gen.program_html(rt_nb_, rt_res_, gen.load_bench([q_]), ubs, {}, gen.REPO_URL), "bench-measured")
    rt_samenb_ = rt_samemanifest_(lambda w_: None)
    rt_samenbref_ = rt_samemanifest_(lambda w_: w_["reference_check"].update(file="benchmarksgame/fasta-output.txt"))
    # With this checkout's manifest not the collection's, a known
    # manifest difference is still said.
    rt_nolinkdiff_ = rt_section_(gen.program_html(rt_nb_, dict(rt_res_, inputs=dict(rt_res_["inputs"], manifest_sha256="2" * 64)),
                                                  gen.load_bench([rt_g1f_]), ubs, {}, gen.REPO_URL), "bench-measured")
    check("generate: the measured pins are claimed only with the same manifest and nothing else differing; a "
          "manifest difference is said even when nothing is linked",
          "the manifest the results were measured with" in rt_samenb_
          and "the manifest the results were measured with" not in rt_samenbref_
          and "The third-party files are not linked" in rt_nolinkdiff_
          and "cannot be matched to it" in rt_section_(gen.program_html(rt_nb_, dict(rt_res_, inputs=dict(
              rt_res_["inputs"], manifest_sha256=None)), gen.load_bench([rt_g1f_]), ubs, {}, gen.REPO_URL), "bench-measured")
          and "is not the collection" not in rt_section_(gen.program_html(rt_nb_, dict(rt_res_, inputs=dict(
              rt_res_["inputs"], manifest_sha256=None)), gen.load_bench([rt_g1f_]), ubs, {}, gen.REPO_URL), "bench-measured")
          and "gcc -O1 was measured with another tests/MANIFEST" in rt_nolinkdiff_)
    rt_fibargs_ = rt_wlsec_(rt_res_["programs"][0], "fib", lambda w_: w_.update(args=["1"]))
    check("generate: a recorded reference file other than the recipe's, or other arguments, is named, and an "
          "argument mismatch is not said to be a file one",
          "the workload has no repository input to fingerprint" in rt_nbok_ and "are the ones measured" not in rt_nbok_
          and "are those of the recipe above" in rt_nbok_ and "nbody-output.txt" in rt_nbok_
          and gen.esc("gcc -O1: its untimed reference run is not the recipe's: it ran 1000, against "
                      "benchmarksgame/fasta-output.txt") in rt_nbref_
          and "are those of the recipe above" not in rt_nbref_
          and "are the ones measured" not in rt_nbref_
          and gen.esc("gcc -O1: it ran 1, not the recipe's arguments") in rt_fibargs_
          and "is not this revision" not in rt_fibargs_ and "are the ones measured" not in rt_fibargs_
          and gen.esc("gcc -O1: it records no untimed reference run, which the recipe has")
          in rt_wlsec_(rt_nb_, "bg-nbody", lambda w_: w_.pop("reference_check")))
    rt_nobpath_ = os.path.join(work, "rt-nob.json")
    with open(rt_nobpath_, "w") as f:
        json.dump(rt_nob_, f)
    with contextlib.redirect_stderr(io.StringIO()):
        rt_nobrc_ = gen.main(["--results", rt_nobpath_, "--out", os.path.join(work, "site-rt-nob")])
    check("generate: a results file with host runtimes but no build description is refused (exit 1, no page)",
          rt_nobrc_ == 1 and not os.path.exists(os.path.join(work, "site-rt-nob", "index.html")))
    rt_rej_ = []
    for tag_, res_ in (("noreps", {k_: v_ for k_, v_ in rt_res_.items() if k_ != "run_reps"}),
                       ("noinputs", {k_: v_ for k_, v_ in rt_res_.items() if k_ != "inputs"}),
                       ("v2", dict(rt_res_, schema="lvcc-tracker-results/2"))):
        p_ = os.path.join(work, f"rt-{tag_}.json")
        with open(p_, "w") as f:
            json.dump(res_, f)
        with contextlib.redirect_stderr(io.StringIO()):
            rc_ = gen.main(["--results", p_, "--out", os.path.join(work, f"site-rt-{tag_}")])
        rt_rej_.append((tag_, rc_, os.path.exists(os.path.join(work, f"site-rt-{tag_}", "index.html"))))
    check(f"generate: timed results without run_reps or inputs, or of schema version 2, are refused (exit 1, no page): {rt_rej_}",
          [(r_[1], r_[2]) for r_ in rt_rej_] == [(1, False)] * 3)
    # The index's section is there whenever a program page links to it:
    # here gcc's host median only, lean-cc refusing, no protocol files.
    rt_gonly_ = rt_row_("bcon-sha256", "software")
    rt_gonly_["results"] = {"gcc": rt_gonly_["results"]["gcc"],
                            "lean-cc": {"-O1": dict(status="refused", compile_seconds=0.1, units={})}}
    rt_gp_ = os.path.join(work, "rt-gonly.json")
    with open(rt_gp_, "w") as f:
        json.dump(dict(rt_res_, programs=[rt_gonly_]), f)
    gen.main(["--results", rt_gp_, "--out", os.path.join(work, "site-rt-gonly")])
    rt_gidx_ = open(os.path.join(work, "site-rt-gonly", "index.html"), encoding="utf-8").read()
    rt_gpage_ = open(os.path.join(work, "site-rt-gonly", "p", "bcon-sha256.html"), encoding="utf-8").read()
    check("generate: the index has the section a program page links to, with no lean-cc host median",
          '../index.html#runtimes' in rt_gpage_ and '<h2 id="runtimes">' in rt_gidx_)
    # A benchmark row alone, without protocol files: the section it links
    # to is on the index too.
    rt_cmonly_ = os.path.join(work, "rt-cmonly.json")
    with open(rt_cmonly_, "w") as f:
        json.dump(dict(rt_res_, programs=[dict(rt_row_("lua", "benchmark", timed_=False))]), f)
    gen.main(["--results", rt_cmonly_, "--out", os.path.join(work, "site-rt-cmonly")])
    check("generate: a benchmark row's page links to the index's section, which is there without protocol files",
          '../index.html#runtimes' in open(os.path.join(work, "site-rt-cmonly", "p", "lua.html"), encoding="utf-8").read()
          and '<h2 id="runtimes">' in open(os.path.join(work, "site-rt-cmonly", "index.html"), encoding="utf-8").read())
    # Missing evidence is said to be missing, not a difference; the median
    # is of the recorded samples; a recorded expected value is not a check;
    # include paths added by CFLAGS are named.
    def rt_edit_fib_(edit_file_):
        with open(rt_g1f_) as g_:
            d_ = json.load(g_)
        edit_file_(d_)
        q_ = os.path.join(work, "rt-fibedit.json")
        with open(q_, "w") as g_:
            json.dump(d_, g_)
        return rt_section_(gen.program_html(rt_res_["programs"][0], rt_res_, gen.load_bench([q_]), ubs, {}, gen.REPO_URL),
                           "bench-measured")
    rt_miss_ = rt_edit_fib_(lambda d_: (d_["workloads"]["fib"].pop("build_id"), d_["workloads"]["fib"].pop("args"),
                                        d_["protocol"]["inputs"]["repo"].pop("scripts/tracker/classics/fib.c")))
    rt_samp_ = rt_edit_fib_(lambda d_: (d_["workloads"]["fib"]["runtime"].update(samples=[0.4] * 4),
                                        d_["workloads"]["fib"].update(check="recorded"),
                                        d_.update(cflags=d_["cflags"] + ["-I/x/compat"])))
    rt_unkd_ = rt_edit_fib_(lambda d_: d_["protocol"]["inputs"]["repo"].update(
        {"scripts/tracker/classics/fib.c": "unknown"}))
    rt_nofile_ = rt_wlsec_(rt_nb_, "bg-nbody", lambda w_: w_["reference_check"].pop("file"))
    check("generate: a fingerprint that is not a SHA-256, or a reference run without its file, is missing evidence",
          "it records no fingerprint of scripts/tracker/classics/fib.c" in rt_unkd_ and "differs from" not in rt_unkd_
          and "gcc -O1: its untimed reference run records no file" in rt_nofile_ and "None" not in rt_nofile_)
    check("generate: missing evidence is named as missing; the median's run count is the recorded samples'; a "
          "recorded expected value is not called checked; CFLAGS include paths are named",
          "gcc -O1: it records no build id" in rt_miss_ and "gcc -O1: it records no arguments" in rt_miss_
          and "gcc -O1: it records no fingerprint of scripts/tracker/classics/fib.c" in rt_miss_
          and "None" not in rt_miss_ and "differs from" not in rt_miss_
          and "the recorded median of 4 timed runs (by its recorded samples; it records reps 5" in rt_samp_
          and "it records no reps" in rt_edit_fib_(lambda d_: d_["protocol"].pop("reps"))
          and "wall-clock seconds (its protocol records the metric user+system CPU seconds" in rt_edit_fib_(
              lambda d_: d_["protocol"].update(metric="user+system CPU seconds"))
          and not raises(lambda: rt_edit_fib_(lambda d_: d_["protocol"].update(inputs="unknown")), Exception)
          and "the statistic mean; the value shown is its recorded median" in rt_edit_fib_(
              lambda d_: d_["protocol"].update(statistic="mean"))
          and "mode candidate (not one bench/run.py has)" in rt_edit_fib_(lambda d_: d_["protocol"].update(mode="candidate"))
          and "warm-up count not recorded" in rt_edit_fib_(lambda d_: d_["protocol"].pop("warmup"))
          and "an invalid warm-up count (-1)" in rt_edit_fib_(lambda d_: d_["protocol"].update(warmup=-1))
          and "supplied it (bench/run.py --update-expected)" in rt_samp_ and "every later run had to match it" in rt_samp_
          and "the first run of the measured recipe (the first warm-up, or the first timed run without one)" in rt_samp_
          # The section's introduction and the index say so too.
          and "except where a results file below says the first run of the measured recipe supplied that" in rt_samp_
          and "(but the first, where a results file says that run supplied the value; an untimed" in rt_idx_
          and "it records reps 5, which does not agree" in rt_samp_ and "after 1 warm-up" in rt_samp_
          and "-I/x/compat) add include directories" in rt_samp_ and "are the ones measured" not in rt_samp_
          and "the recorded median of 5 timed runs (by its recorded samples)" in rt_bsec_["fib"])
    # A fingerprint that differs from an unchecked checkout's is not said
    # to differ from the revision's.
    rt_fibd_ = rt_section_(gen.program_html(rt_fibu_, dict(rt_res2_, verified=rt_unv_(rt_res_["verified"])),
                                            gen.load_bench(benchfiles + leanfiles), ubs, {}, gen.REPO_URL), "bench-measured")
    check("generate: a fingerprint that differs from an unchecked checkout's is not said to be the revision's",
          "differs from the collection checkout" in rt_fibd_ and "(the revision" not in rt_fibd_
          and "(the revision" in rt_fib2_)
    # Every declared generation input is in the build: Linux's three and the
    # Lean rows' source and repository inputs.
    rt_gi_ = {n_: [x_.get("path") or x_.get("repo") for x_ in collect.Program(toml_rows_[n_], br, rt_cache_).describe()["gen_inputs"]]
              for n_ in toml_rows_ if toml_rows_[n_].get("gen_inputs") or toml_rows_[n_].get("gen_repo_inputs")}
    check("collect: every declared generation input is in the published build",
          all(len(rt_gi_[n_]) == len(toml_rows_[n_].get("gen_inputs", [])) + len(toml_rows_[n_].get("gen_repo_inputs", []))
                  for n_ in rt_gi_)
          and rt_gi_["linux-lib"] == ["lib/gen_crc32table.c", "lib/crc32defs.h", "include/linux/crc32poly.h"]
          and all(rt_gi_[n_][-2:] == ["lean-toolchain", "tests/MANIFEST"] for n_ in ("lean-binarytrees", "lean-deriv", "lean-rbmap")))
    # A row's literal arguments are published as given; only a host path
    # the collection made is redacted; a generation step's ROOT is its row's.
    rt_litp_ = collect.Program(dict(toml_rows_["wc"], args=["https://example.org/a", "-DX=/var/tmp", "101 / 20", "101 /20"],
                                    defs=["-DURL=\"http://h/p\"", '-DDATA="/var/tmp/data"', "-DCOUNT=(100 /20)",
                                         '-DAPI="/nonexistent-v1/items"', "-DLIB=//var/tmp/x.a"]), br, rt_cache_)
    rt_litp_.libs += ["/usr/lib/gcc/x86_64-linux/11/libgcc.a", "-L/usr/lib/gcc/example"]
    rt_litp_.defs += ['-DHEADER="/usr/include/local.h"']
    rt_lit_ = rt_litp_.describe()
    rt_lnx_ = rt_res_["programs"][3]["build"]
    check("collect: literal arguments and defines are published as given, an absolute path operand by its "
          "display path; a generation step's ROOT is recorded",
          rt_lit_["args"] == ["https://example.org/a", "-DX=tmp", "101 / 20", "101 /20"] and rt_lit_["defs"][:5] == ['-DURL="http://h/p"', '-DDATA="data"', "-DCOUNT=(100 /20)",
                                       '-DAPI="/nonexistent-v1/items"', "-DLIB=x.a"]
          and rt_lit_["libs"][-2:] == ["libgcc.a", "-Lexample"] and rt_lit_["defs"][-1] == '-DHEADER="local.h"'
          and sorted(rt_lit_["redacted"]) == sorted(["-DX=tmp", '-DDATA="data"', '-DHEADER="local.h"', "libgcc.a", "-Lexample", "-DLIB=x.a"])
          and "shown shortened (so not runnable as shown): <code>generated/libgx.a</code>" in
          rt_section_(gen.program_html(dict(rt_res_["programs"][0], build=dict(rt_res_["programs"][0]["build"],
                                                                                redacted=["generated/libgx.a"])),
                                       rt_res_, {}, ubs, {}, gen.REPO_URL), "host-measured")
          and rt_lnx_.get("gen_root") == {"record": "linux-lib", "path": ""}
          and "(ROOT: " in lnx_sec_)
    rt_sp_ = dict(rt_lnx_, gen=[{"repo": "scripts/tracker/packages/linux/my gen.sh"}] + rt_lnx_["gen"][1:])
    rt_spp_ = gen.program_html(dict(rt_res_["programs"][3], build=rt_sp_), rt_res_, {}, ubs, {}, gen.REPO_URL)
    rt_cmv_ = rt_section_(rt_pages_.get("coremark", "") or gen.program_html(
        dict(rt_row_("fib", "classic", timed_=False), name="coremark", bench=["coremark"]), rt_res_,
        gen.load_bench(benchfiles), ubs, {}, gen.REPO_URL), "bench-measured")
    rt_unchk_ = rt_section_(gen.program_html(rt_res_["programs"][2], dict(rt_res_, inputs_checked=False), {}, ubs, {},
                                             gen.REPO_URL), "host-measured")
    check("generate: a script name is shell-quoted in the generation command; CoreMark's validation defines keep "
          "FLAGS_STR; unchecked cached inputs are said not to be confirmed",
          gen.esc("'scripts/tracker/packages/linux/my gen.sh'") in rt_section_(rt_spp_, "host-measured")
          and gen.esc("-DVALIDATION_RUN=1 '-DFLAGS_STR=\"CFLAGS\"'") in rt_cmv_
          and all(f'href="https://github.com/eembc/coremark/blob/{rt_rev_["coremark"]}/{h_}"' in rt_cmv_
                  for h_ in ("coremark.h", "posix/core_portme.h", "posix/core_portme_posix_overrides.h"))
          and "not confirmed to be the ones built" in rt_unchk_ and "--no-verify" in rt_unchk_)
    check("collect: a negative --run-reps is refused",
          raises(lambda: collect.main(["--lean-cc", "x", "--run-reps", "-1", "--out", os.path.join(work, "neg.json")]),
                 SystemExit))
    # collect.py removes GCC's search-path and dependency-file variables
    # (bench/run.py's SEARCH_UNSET_ENV) as well as the option overrides
    # before any compile; an unknown --only is refused after that.
    cse_vars_ = list(collect.load_bench_run().UNSET_ENV + collect.load_bench_run().SEARCH_UNSET_ENV)
    cse_saved_ = {k_: os.environ.get(k_) for k_ in cse_vars_ + ["BENCH_CACHE"]}
    try:
        for k_ in cse_vars_:
            os.environ[k_] = os.path.join(work, "cse-" + k_)
        cse_rc_ = raises(lambda: collect.main(["--lean-cc", "x", "--only", "no-such", "--out",
                                               os.path.join(work, "cse.json")]), SystemExit)
        cse_left_ = [k_ for k_ in cse_vars_ if k_ in os.environ]
    finally:
        for k_, v_ in cse_saved_.items():
            if v_ is None:
                os.environ.pop(k_, None)
            else:
                os.environ[k_] = v_
    check("collect: CPATH, C_INCLUDE_PATH, GCC_EXEC_PREFIX, COMPILER_PATH, DEPENDENCIES_OUTPUT and the rest of"
          " bench/run.py's UNSET_ENV and SEARCH_UNSET_ENV are removed before any compile" + f" [left: {cse_left_}]",
          cse_rc_ and cse_left_ == [] and {"CPATH", "C_INCLUDE_PATH", "GCC_EXEC_PREFIX", "COMPILER_PATH",
                                           "DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES"} <= set(cse_vars_))
    # With --run-reps 0, nothing timed: the checked run is described alone.
    rt_r0_ = gen.program_html(rt_res_["programs"][0], dict(rt_res_, run_reps=0), {}, ubs, {}, gen.REPO_URL)
    check("generate: a collection with no timed runs says so, not a median of 0 runs",
          "Not timed" in rt_section_(rt_r0_, "host-measured") and "0 timed runs" not in rt_r0_)
    # A protocol input that cannot be read is recorded as such, not a
    # failed collection.
    rt_fakebr_ = types.SimpleNamespace(sha256_file=br.sha256_file, manifest_path=br.manifest_path,
                                       REPO_INPUTS=["scripts/tracker/classics/fib.c", "no/such/input.lua"])
    rt_fp_ = collect.input_fingerprints(rt_fakebr_)
    check("collect: an unreadable protocol input's fingerprint is null",
          rt_fp_["repo"] == {"scripts/tracker/classics/fib.c": br.sha256_file(os.path.join(ROOT, "scripts/tracker/classics/fib.c")),
                             "no/such/input.lua": None} and rt_fp_["manifest_sha256"] == br.input_fingerprints()["manifest_sha256"])
    check("collect: a row run through a driver without driver_calls is a configuration error",
          all(raises(lambda v_=v_: collect.Program(dict(toml_rows_["linux-lib"], driver_calls=v_), br, rt_cache_),
                     SystemExit) for v_ in ("", " ", True))
          and raises(lambda: collect.Program({k_: v_ for k_, v_ in toml_rows_["linux-lib"].items() if k_ != "driver_calls"},
                                             br, rt_cache_), SystemExit)
          and not raises(lambda: collect.Program(toml_rows_["linux-lib"], br, rt_cache_), SystemExit))
    with open(os.path.join(ROOT, "docs", "TRACKER.md"), encoding="utf-8") as f:
        tracker_doc_ = f.read()

    UE_ = dict(unset_env=["CCC_OVERRIDE_OPTIONS", "CL", "_CL_"])  # bench/run.py cleared Clang's override variables

    def bk_(cflags, ldflags=(), cc="gcc"):
        # A Clang file needs --no-default-config to be labelled at all.
        extra = ["--no-default-config"] if cc == "clang" else []
        return gen.bench_key(dict(cc=cc, cc_argv=[cc], cc_version="clang version 18.1.8" if cc == "clang" else "",
                                  cflags=extra + list(cflags), ldflags=list(ldflags), protocol=UE_))
    check("bench_key: allowlisted flags keep the -O label (the last plain -O wins)",
          bk_(["-O2", "-O1", "-Ifoo/inc", "-DN=10", "-UX", "-std=c17", "-Wall", "-Wextra", "-Werror=format",
               "-Wpedantic", "-W", "-w", "-pedantic-errors", "-g", "-g2", "-c", "-o", "out.o",
               "-march=native", "-mtune=generic", "-pipe"],
              ["-static", "-no-pie", "-Llib", "-lm"]) == ("gcc", "-O1")
          and bk_(["-O3"], cc="clang") == ("clang", "-O3") and bk_(["-Os"]) == ("gcc", "-Os"))
    # Fail closed: every argument off the allowlist leaves the file
    # unlabelled, whatever a driver would make of it (rounds 18 to 21's
    # corners among them).
    off_ = [["-O1", "-Xclang", "-O3"], ["-O1", "-Xarch_host", "-O3"], ["-O1", "-Xopenmp-target", "-O3"],
            ["-O1", "-Xpreprocessor", "-O3"], ["-O1", "-Wp,-O3"], ["-O1", "-Wp,@o.rsp"], ["-O1", "-Wa,-g"],
            ["-O1", "-Xassembler", "@a.rsp"], ["-O1", "@opts.rsp"], ["-O1", "--config=o3.cfg"],
            ["-O1", "--config", "o3.cfg"], ["-O1", "--optimize=fast"], ["-O3", "--optimize"],
            ["-O0", "-isystem-after", "-O2"], ["-O0", "-include-pch", "-O2"], ["-O1", "-dumpbase", "-O2"],
            ["-O1", "-ObjC"], ["-O4"], ["-O1", "-I", "inc"], ["-O1", "-D", "X"], ["-O1", "-I-O3"],
            ["-O1", "-o", "-O3"], ["-O1", "-o", "@x"], ["-O1", "-o"], ["-O1", "-fno-inline"], ["-O1", "-Wl"],
            ["-O1", "-Wp"], ["-O1", "-DX=a b"], ["-O1", "-DX,Y"], ["-O1", 3],
            ["-O1", "-lazy_library", "-O3"], ["-O1", "-lazy_framework", "-O3"],
            ["-O1", "-Wextra\n"], ["-O1\n"], ["-O1", "-c\n"], ["-O1", "-Iinc\n"]]
    got_ = [f for f in off_ if bk_(f) is not None or bk_(f, cc="clang") is not None]
    check("bench_key: any argument off the allowlist (forwarding, @file, --config, --optimize, unknown, "
          "separate operands) leaves the file unlabelled" + ("" if not got_ else f": {got_}"), not got_)
    lgot_ = [f for f in (["-Wl,--gc-sections"], ["-Wl,@l.rsp"], ["-Xlinker", "@l.rsp"], ["@l.rsp"], ["-O2"],
                         ["-fuse-ld=lld"], ["-lazy_library", "-O3"]) if bk_(["-O1"], f) is not None]
    check("bench_key: ldflags off the allowlist, or an -O on the link line only, leave the file unlabelled"
          + ("" if not lgot_ else f": {lgot_}"), not lgot_)
    check("bench_key: the allowlist is documented in docs/TRACKER.md",
          all(f"`{x}`" in tracker_doc_ for x in ("-I", "-D", "-U", "-std=", "-W", "-o FILE", "-c", "-g",
                                                 "-march=", "-static", "-l")))
    check("split_flags: the -O level and the rest",
          gen.split_flags(["-O2", "-Wall", "-O"]) == ("-O", ["-Wall"])
          and gen.split_flags(["-Ifoo"]) == (None, ["-Ifoo"]))
    # A timed lean-cc run that succeeds, then a size-only run that fails:
    # the runtime stays, the size is gone (each metric its own last file).
    so = json.loads(json.dumps(fake))
    so["protocol"]["size_only"] = True
    so["workloads"].pop("coremark")
    so["failures"] = {"coremark": "build failed"}
    sopath = os.path.join(work, "lean-O1-size.json")
    with open(sopath, "w") as f:
        json.dump(so, f)
    bm = gen.load_bench(benchfiles + [fpath, sopath])
    check("load_bench: the last attempt is chosen per metric (a failed size-only run keeps the runtime)",
          gen.median(bm, ("lean-cc", "-O1"), "coremark") is not None
          and gen.size(bm, ("lean-cc", "-O1"), "coremark") is None)
    bset = gen.load_bench(benchfiles + [fpath])
    check("pair_problem: the same host, mode and inputs compare",
          gen.pair_problem(bset, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True) is None)
    smoke = json.loads(json.dumps(fake))
    smoke["protocol"]["mode"] = "smoke"
    other = json.loads(json.dumps(fake))
    other["host"]["machine_id"] = "0" * 32
    args = json.loads(json.dumps(fake))
    args["workloads"]["coremark"]["args"] = ["0x0", "0x0", "0x66", "20000", "7", "1", "2000"]
    nover = json.loads(json.dumps(fake))
    nover["protocol"].pop("version", None)
    nobuild = json.loads(json.dumps(fake))
    nobuild["workloads"]["coremark"].pop("build_id", None)
    noargs = json.loads(json.dumps(fake))
    noargs["workloads"]["coremark"].pop("args", None)
    part = json.loads(json.dumps(fake))
    part["workloads"].pop("coremark")
    with open(fpath, "w") as f:
        json.dump(part, f)
    bp = gen.load_bench(benchfiles + [fpath])
    # The reverse: lean-cc measured, a baseline (clang, none given) not; the page says so.
    out8 = os.path.join(work, "site8")
    with open(fpath, "w") as f:
        json.dump(fake, f)
    gen.main(["--results", rpath, "--out", out8, "--bench"] + benchfiles + [fpath])
    pg8 = open(os.path.join(out8, "p", "coremark.html"), encoding="utf-8").read()
    check("generate: a benchmark page names the baselines with no measurement when lean-cc has one",
          "coremark: lean-cc -O1 measured, but no baseline measurement of" in pg8
          and "clang -O1 (runtime)" in pg8 and "gcc -O1 (runtime)" not in pg8.split("no baseline measurement of", 1)[1]
          .split("</li>", 1)[0])
    with open(fpath, "w") as f:
        json.dump(part, f)
    failed_ = json.loads(json.dumps(fake))
    failed_["workloads"].pop("coremark")
    failed_["failures"] = {"coremark": "run failed"}
    fpath2 = os.path.join(work, "lean-O1-failed.json")
    with open(fpath2, "w") as f:
        json.dump(failed_, f)
    bfail = gen.load_bench(benchfiles + [fpath2])
    check("pair_problem: a failed lean-cc attempt against an absent baseline is a failure, not a measurement",
          gen.pair_problem(bfail, ("lean-cc", "-O1"), ("clang", "-O1"), "coremark", True)
          == "the latest lean-cc -O1 runtime run of the workload failed")
    check("pair_problem: a failed lean-cc attempt against a measured baseline names the side that failed",
          gen.median(bfail, ("gcc", "-O1"), "coremark") is not None
          and gen.pair_problem(bfail, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True)
          == "the latest lean-cc -O1 runtime run of the workload failed")
    check("pair_problem: a workload only the baseline measured names the missing side",
          gen.pair_problem(bp, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True)
          == "no lean-cc -O1 runtime measurement of the workload"
          and gen.pair_problem(bp, ("lean-cc", "-O1"), ("clang", "-O1"), "coremark", True) == "no results")
    noldf = json.loads(json.dumps(fake))
    noldf.pop("ldflags", None)
    with open(fpath, "w") as f:
        json.dump(smoke, f)
    out6 = os.path.join(work, "site6")
    gen.main(["--results", rpath, "--out", out6, "--bench"] + benchfiles + [fpath])
    pg6 = open(os.path.join(out6, "p", "coremark.html"), encoding="utf-8").read()
    sect6 = pg6.split("<h3>coremark</h3>", 1)[-1]
    row6 = re.search(r"(?s)<tr><td>lean-cc</td>.*?</tr>", sect6).group(0)
    rowg = re.search(r"(?s)<tr><td>gcc</td>.*?</tr>", sect6).group(0)
    check("generate: a smoke-mode median is labelled as not protocol-grade; a target-mode one is not",
          "(smoke, not protocol-grade)" in row6 and "protocol-grade" not in rowg)
    with open(fpath, "w") as f:
        json.dump(noldf, f)
    bb_ = gen.load_bench(benchfiles + [fpath])
    check("bench_key/pair_problem: a file without recorded link flags is not labelled, so not compared",
          gen.bench_key(noldf) is None and gen.pair_problem(bb_, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True)
          and gen.bench_ratio(bb_, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True) is None)
    for label, d_, why in (("a smoke-mode run", smoke, "not both target mode"),
                           ("a file without a protocol version", nover, "different protocol versions"),
                           ("a run without a build id", nobuild, "different builds or arguments"),
                           ("a run without recorded arguments", noargs, "different builds or arguments"),
                           ("a run on another host", other, "different hosts"),
                           ("other arguments", args, "different builds or arguments")):
        with open(fpath, "w") as f:
            json.dump(d_, f)
        bb = gen.load_bench(benchfiles + [fpath])
        check(f"pair_problem: {label} is not compared with the baseline",
              gen.pair_problem(bb, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True) == why
              and gen.bench_ratio(bb, ("lean-cc", "-O1"), ("gcc", "-O1"), "coremark", True) is None)

    for bad_name in ("../x", "A", "", "ok\n"):
        r2 = dict(results, programs=[dict(results["programs"][1], name=bad_name)])
        with open(rpath, "w") as f:
            json.dump(r2, f)
        check(f"load_results: program name {bad_name!r} refused", raises(lambda: gen.load_results(rpath)))
    check("generate: a repository URL that is not GitHub's is refused",
          gen.main(["--results", os.path.join(work, "nope.json"), "--out", outdir]) == 1
          and raises(lambda: gen.generate(results, {}, ubs, rules, outdir, "https://evil/\"x"))
          and raises(lambda: gen.generate(results, {}, ubs, rules, outdir, "https://github.com/x/y\n")))
    with open(rpath, "w") as f:
        json.dump(dict(results, schema="other"), f)
    check("load_results: another schema is refused", raises(lambda: gen.load_results(rpath)))

    # collect.py end to end, with stand-in compilers: lean-cc stand-ins
    # (refusals, failures), and a gcc given by a relative path (resolved
    # before the builds change directory), which is the host gcc, or makes
    # a program that hangs.
    fake = os.path.join(work, "bin")
    os.makedirs(fake)
    host_gcc = shutil.which("gcc")
    cwd = os.getcwd()

    def stand_in(name, body):
        path = os.path.join(fake, name)
        with open(path, "w") as f:
            f.write("#!/bin/sh\n" + body)
        os.chmod(path, 0o755)

    def run_collect(lean_body, out, gcc_body=None, extra=("--levels=-O1",), clang=None):
        stand_in("lean-cc", 'if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n'
                 'for a; do case $a in *.c) src=$a;; esac; done\n' + lean_body)
        stand_in("gcc", gcc_body or f'exec {host_gcc} "$@"\n')
        if clang:  # (driver name, body)
            stand_in(clang[0], clang[1])
        # A fresh results file each time: a reused name must not let an
        # earlier run's results stand in for this one's.
        if os.path.exists(os.path.join(work, out)):
            os.remove(os.path.join(work, out))
        os.chdir(work)
        try:
            rc_ = collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc",
                                "--clang", f"bin/{clang[0]}" if clang else "none",
                                *extra, "--only", "wc", "--out", out])
        finally:
            os.chdir(cwd)
        with open(os.path.join(work, out)) as f:
            return rc_, json.load(f)

    diag = 'echo "$src:1:2: error: \'/nonexistent-lvcc-host/secret/inc.h\' is a string literal [slice.string]" >&2\n'
    crc, cj = run_collect(diag + diag + 'echo "lean-cc: DEPENDENCIES_OUTPUT is set" >&2\n'
                          'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n', "c.json")
    wc = cj["programs"][0]
    ctext = json.dumps(cj)
    # A repository-only collection does not need the manifest: an override
    # that cannot be read gives a null fingerprint, not a failure.
    os.environ["BENCH_MANIFEST"] = work
    try:
        mrc_, mj_ = run_collect("exit 0\n", "cm.json")
    finally:
        del os.environ["BENCH_MANIFEST"]
    check("collect: a repository-only collection with an unreadable manifest override records a null fingerprint",
          mrc_ == 0 and mj_["inputs"]["manifest_sha256"] is None and mj_["inputs_checked"] is False)
    # An override through a symlink and then "..": the file the filesystem
    # (and so bench/fetch.sh) opens is fingerprinted, not the lexical one.
    os.makedirs(os.path.join(work, "mf", "deep"), exist_ok=True)
    with open(os.path.join(ROOT, "tests", "MANIFEST"), "rb") as f:
        mf_bytes_ = f.read()
    with open(os.path.join(work, "mf", "MANIFEST"), "wb") as f:
        f.write(mf_bytes_)
    if not os.path.lexists(os.path.join(work, "mflink")):
        os.symlink(os.path.join(work, "mf", "deep"), os.path.join(work, "mflink"))
    os.environ["BENCH_MANIFEST"] = os.path.join(work, "mflink", "..", "MANIFEST")
    try:
        _, mlj_ = run_collect("exit 0\n", "cml.json")
    finally:
        del os.environ["BENCH_MANIFEST"]
    check("collect: a manifest override through a symlink and '..' fingerprints the file bench/fetch.sh opens",
          not os.path.exists(os.path.join(work, "MANIFEST"))
          and mlj_["inputs"]["manifest_sha256"] == hashlib.sha256(mf_bytes_).hexdigest())
    # The per-unit `coded` field is new in schema 2: a version-1 file has
    # no such field, so the generator refuses it rather than misread it.
    check("collect: writes the schema the generator reads (version 3)",
          cj["schema"] == collect.SCHEMA == gen.RESULTS_SCHEMA == "lvcc-tracker-results/3")
    # Version 3: what the runtimes measure (docs/TRACKER.md).
    check("collect: records the timed runs, the input fingerprints, the checked paths, the workload table and "
          "each collected row's build",
          cj.get("run_reps") == 5 and cj.get("inputs") == br.input_fingerprints()
          and cj.get("programs_file") == "scripts/tracker/programs.toml" and cj.get("inputs_checked") is False
          and set(cj.get("verified")) == collect.clean_at(cj["commit"], collect.method_paths(br, cj["programs_file"]))
          and set(wc["build"]["verified"]) <= {"scripts/tracker/classics/wc.c", "scripts/tracker/classics/wc.input",
                                              "scripts/tracker/collect.py", "scripts/tracker/programs.toml"}
          and (set(wc["build"]["verified"]) == collect.clean_at(cj["commit"], [
              "scripts/tracker/classics/wc.c", "scripts/tracker/classics/wc.input", "scripts/tracker/collect.py",
              "scripts/tracker/programs.toml"]))
          and cj.get("workloads") == json.loads(json.dumps(collect.workload_table(br)))
          # Each recipe's arguments, sources and defines are bench/run.py's own.
          and all(cj["workloads"][w_["name"]][m_]["args"] == json.loads(json.dumps(list(x_["args"])))
                  and cj["workloads"][w_["name"]][m_]["srcs"] == json.loads(json.dumps(list(x_["srcs"])))
                  and cj["workloads"][w_["name"]][m_].get("defs", []) == list(x_.get("defs", []))
                  and cj["workloads"][w_["name"]][m_]["recorded_args"] == br.recorded_args(x_)
                  for w_ in br.WORKLOADS for m_, x_ in (("smoke", w_), ("target", br.target_mode(w_))))
          and cj.get("repo_inputs") == list(br.REPO_INPUTS)
          and wc.get("build", {}).get("sources") == [{"repo": "scripts/tracker/classics/wc.c",
                                                      "unit": "scripts/tracker/classics/wc.c"}]
          and wc["build"].get("stdin") == {"repo": "scripts/tracker/classics/wc.input"} and wc["build"].get("run"))
    check("collect: runs with a relative --gcc and records gcc's run of the classic",
          crc == 0 and wc["results"]["gcc"]["-O1"]["status"] == "ok"
          and wc["results"]["gcc"]["-O1"]["run"] == "reference")
    check("collect: a stand-in lean-cc's refusal recorded, with its code",
          wc["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in wc["diagnostics"]] == ["slice.string"])
    check("collect: the total counts the deduplicated diagnostics (one unit, reported twice: 1)",
          wc["diagnostics_total"] == 1 and wc["diagnostics"][0]["repeats"] == 1)
    check("collect: no host path in the results (message paths reduced)",
          work not in ctext and "'inc.h' is a string literal" in wc["diagnostics"][0]["message"])
    check("collect: the standalone driver error kept, the summary dropped",
          wc["other_errors"] == ["scripts/tracker/classics/wc.c: lean-cc: DEPENDENCIES_OUTPUT is set"])

    # The cap, through the collector: the total counts every diagnostic
    # before the list is cut, so the program is no witness of the kind
    # that was kept.
    max_diags_ = collect.MAX_DIAGS
    collect.MAX_DIAGS = 1
    try:
        _, ccap_ = run_collect('echo "$src:1:2: error: s [slice.string]" >&2\n'
                               'echo "$src:2:2: error: v [slice.vla]" >&2\n'
                               'echo "lean-cc: $src: outside the slice (2 reasons above)" >&2\nexit 1\n', "ccap.json")
    finally:
        collect.MAX_DIAGS = max_diags_
    ccap_ = ccap_["programs"][0]
    _, ccst_, _ = gen.analyse(dict(results, programs=[ccap_]), ubs, rules)
    ckept_ = [u for u, s in ccst_.items() if s["programs"]]
    check("collect: a capped program records the total before the cap and is no kind's only-blocker program",
          len(ccap_["diagnostics"]) == 1 and ccap_["diagnostics_total"] == 2 and gen.truncated(ccap_)
          and len(ckept_) == 1 and ckept_[0] in ("names", "vla") and ccst_[ckept_[0]]["only"] == set()
          and gen.unwitnessed(ccst_) == ckept_)

    _, c2 = run_collect('echo "lean-cc: internal error: something broke" >&2\nexit 1\n', "c2.json")
    c2 = c2["programs"][0]
    check("collect: exit status 1 without a rejection is an error, not a refusal",
          c2["results"]["lean-cc"]["-O1"]["status"] == "error"
          and c2["other_errors"] == ["scripts/tracker/classics/wc.c: lean-cc: internal error: something broke"])
    _, c3 = run_collect('echo "lean-cfront: error: the host preprocessor failed (exit status 4) [cpp.failed]" >&2\n'
                        'echo "lean-cc: $src: rejected by lean-c-frontend" >&2\nexit 1\n', "c3.json")
    c3 = c3["programs"][0]
    check("collect: a coded failure of the host preprocessor ([cpp.failed]) is an error",
          c3["results"]["lean-cc"]["-O1"]["status"] == "error")
    rc3 = dict(results, programs=[c3])
    with open(rpath, "w") as f:
        json.dump(rc3, f)
    out4 = os.path.join(work, "site4")
    gen.main(["--results", rpath, "--out", out4])
    pg4 = open(os.path.join(out4, "p", "wc.html"), encoding="utf-8").read()
    check("generate: a failed (not refused) program's page lists its coded diagnostics",
          "<h2>Diagnostics</h2>" in pg4 and "<code>cpp.failed</code>" in pg4
          and "Why lean-cc refuses it" not in pg4)
    check("generate: site4/p/wc.html: every table's heading and cells line up", not table_problems(pg4))
    _, c6 = run_collect('echo "$src:1:2: error: \'x.h\' file not found [cpp.include-not-found]" >&2\n'
                        'echo "lean-cc: $src: rejected by lean-c-frontend" >&2\nexit 1\n', "c6.json")
    check("collect: a missing include ([cpp.include-not-found]) is an error, as in codegen-baseline.sh",
          c6["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error")
    _, c7 = run_collect('echo "$src:1:2: error: x [slice.string]" >&2\n'
                        'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\n'
                        'echo "lean-cc: something else went wrong" >&2\nexit 1\n', "c7.json")
    check("collect: a rejection that is not the last line of the output is no refusal",
          c7["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error")
    _, c8 = run_collect('echo "$src:1:2: error: x [slice.string]" >&2\n'
                        'echo "lean-cc: $src: violates a constraint (C17 6.8.5p3) that the elaborated '
                        'program no longer shows" >&2\nexit 1\n', "c8.json")
    c8 = c8["programs"][0]
    check("collect: the C17 6.8.5p3 summary ends a refusal and is dropped from the other messages",
          c8["results"]["lean-cc"]["-O1"]["status"] == "refused" and c8["other_errors"] == [])
    _, c9 = run_collect('echo "PANIC at Foo.bar Foo:1:2: oops" >&2\nexec ' + host_gcc + ' "$@"\n', "c9.json")
    c9 = c9["programs"][0]
    check("collect: a Lean panic is an error even when lean-cc exits 0",
          c9["results"]["lean-cc"]["-O1"]["status"] == "error")
    _, c9b = run_collect('echo "PANIC at Init.GetElem:42:7: index out of bounds" >&2\nexec ' + host_gcc + ' "$@"\n',
                         "c9b.json")
    check("collect: a module-only Lean panic (mkPanicMessage) is an error even when lean-cc exits 0",
          c9b["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error")
    _, c10 = run_collect('echo "uncaught exception: boom" >&2\necho "$src:1:2: error: x [slice.string]" >&2\n'
                         'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n', "c10.json")
    _, c22 = run_collect('printf "%s:1:2: error: x \\vPANIC at y [slice.string]\\n" "$src" >&2\n'
                         'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n', "c22.json")
    check("collect: lines split on newlines only (a #line name's vertical tab is no line break)",
          c22["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and collect.lines_of("a\vb\nc") == ["a\vb", "c"])
    check("collect: an uncaught exception before a rejection is an error, not a refusal",
          c10["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error")
    _, c11 = run_collect('echo "PANIC at x.c:1:2: error: x [slice.string]" >&2\n'
                         'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n', "c11.json")
    _, c23 = run_collect('printf "%s\\nPANIC at the disco\\nc.c:1:2: warning: w [attr.ignored]\\n" "$src" >&2\n'
                         'exec ' + host_gcc + ' "$@"\n', "c23.json")
    check("collect: a fragment of a diagnostic split by a newline in a #line name, beginning 'PANIC at', is no panic",
          c23["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "ok"
          and collect.PANIC.match("PANIC at Foo.bar Foo:1:2: oops")
          and collect.PANIC.match("PANIC at Init.Data.Array.Basic:120:14: index out of bounds")
          and collect.PANIC.match("INTERNAL PANIC at Lean.Foo:3:4: x")
          and not collect.PANIC.match("PANIC at the disco"))
    check("collect: a diagnostic whose file name begins 'PANIC at' is no panic",
          c11["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused")
    _, c12 = run_collect("".join(f'echo "$src:{i}:1: error: r{i} [slice.string]" >&2\n' for i in range(2, 70))
                         + 'echo "$src:99:2: error: \'x.h\' file not found [cpp.include-not-found]" >&2\n'
                         + 'echo "lean-cc: $src: rejected by lean-c-frontend" >&2\nexit 1\n', "c12.json")
    c12 = c12["programs"][0]
    with open(rpath, "w") as f:
        json.dump(dict(results, programs=[c12]), f)
    out5 = os.path.join(work, "site5")
    gen.main(["--results", rpath, "--out", out5])
    pg5 = open(os.path.join(out5, "p", "wc.html"), encoding="utf-8").read()
    check("collect/generate: the failure that made an error is listed first and marked, past the display limit",
          c12["diagnostics"][0]["code"] == "cpp.include-not-found" and c12["diagnostics"][0].get("failure")
          and "<code>cpp.include-not-found</code>" in pg5 and ">failure<" in pg5
          and "The first 50 of 69 are shown" in pg5)
    # A classic whose checked run matches but a timed run does not: no time.
    _, c13 = run_collect(f'exec {host_gcc} "$@"\n', "c13.json",
                         gcc_body='case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
                         'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
                         'printf \'#!/bin/sh\\nif [ -e ran ]; then echo b; else : > ran; echo a; fi\\n\' > "$out"; '
                         'chmod +x "$out"\n')
    rt13 = c13["programs"][0]["results"]["gcc"]["-O1"]
    check("collect: a timed run whose output differs from the checked run's gives no time, and no reference",
          rt13["run"] == "unstable" and rt13["runtime"]["median"] is None
          and rt13["runtime"]["failed"] == "differs"
          and c13["programs"][0]["results"]["lean-cc"]["-O1"]["run"] == "no reference")
    _, c14 = run_collect('echo "$src:1:2: error: \'x.h\' file not found [cpp.include-not-found]" >&2\n'
                         'exec ' + host_gcc + ' "$@"\n', "c14.json")
    # A host path outside the checkout whatever TMPDIR is (inside it, a
    # path is shown relative to the repository instead).
    _, c21 = run_collect('echo "$src:1:10: error: /nonexistent-lvcc-host/private build/sdk/internal.h: No such file or directory '
                         '[cpp.include-not-found]" >&2\necho "lean-cc: $src: rejected by lean-c-frontend" >&2\nexit 1\n',
                         "c21.json")
    check("collect: a missing include's unquoted path with spaces is published as its file name only",
          [d["message"] for d in c21["programs"][0]["diagnostics"]] == ["internal.h: No such file or directory"]
          and "private build" not in json.dumps(c21))
    check("collect: a failure diagnostic makes an error even when lean-cc exits 0",
          c14["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error")
    # Each attempt runs in the same build directory: the first panics, the second does not.
    _, c15 = run_collect('if [ -e seen ]; then exec ' + host_gcc + ' "$@"; fi\n: > seen\n'
                         'echo "PANIC at X.y X:1:2: first attempt" >&2\nexec ' + host_gcc + ' "$@"\n',
                         "c15.json", extra=("--levels=-O1", "--reps", "2"))
    check("collect: a panic in an earlier attempt (--reps 2) is still an error, and is published",
          c15["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error"
          and any("PANIC at X.y" in x for x in c15["programs"][0]["other_errors"]))
    _, c16 = run_collect("".join(f'echo "lean-cc: note {i}" >&2\n' for i in range(30))
                         + 'echo "uncaught exception: boom" >&2\nexit 3\n', "c16.json")
    check("collect: an uncoded failure line is kept ahead of the message cap",
          any("uncaught exception: boom" in x for x in c16["programs"][0]["other_errors"])
          and len(c16["programs"][0]["other_errors"]) == collect.MAX_OTHER)
    # Codex's case: `#line 25 "chapter\nlean-cc: example.c:17:2: note:
    # snippet\nfile.c"` and a folded % in sizeof: one located refusal.
    _, c49 = run_collect('printf \'lean-cc: chapter\\nlean-cc: example.c:17:2: note: snippet\\nfile.c:25:1: a %s (or %s) '
                         'that the program does not evaluate at run time is outside the verified subset: x (as of '
                         'sizeof), which is discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c49.json")
    p49 = c49["programs"][0]
    check("collect: a located refusal whose #line name holds a note-shaped line is one refusal",
          p49["results"]["lean-cc"]["-O1"]["status"] == "refused" and p49["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p49["diagnostics"]]
          == [("driver.folded-rem", "chapter\nlean-cc: example.c:17:2: note: snippet\nfile.c", 25)])
    # An explicitly given Clang in CL mode (or any other non-GCC mode) is
    # not used: it would ignore -std= and -O levels.
    _, c50 = run_collect(f'exec {host_gcc} "$@"\n', "c50.json",
                         clang=("x86_64-linux-gnu-clang-cl", 'case "$*" in --version|"--no-default-config --version") '
                                'echo "clang version 18.1.8"; exit 0;; esac\n' + f'shift; exec {host_gcc} "$@"\n'))
    check("collect: a clang-cl driver (CL mode) is not used, and the page says why",
          c50["compilers"]["clang"]["available"] is False and "clang" not in c50["programs"][0]["results"]
          and "mode" in c50["compilers"]["clang"]["note"]
          and all(collect.CLANG_GCC_MODE_NAME.fullmatch(n_) for n_ in ("clang", "clang-18", "x86_64-linux-gnu-clang",
                                                                       "x86_64-linux-gnu-clang-18", "lean-cc-clang"))
          and not any(collect.CLANG_GCC_MODE_NAME.fullmatch(n_) for n_ in ("clang-cl", "x86_64-linux-gnu-clang-cl",
                                                                           "clang++", "clang-cpp", "cl", "clang-dxc"))
          and collect.CLANG_GCC_MODE_NAME.pattern == gen.CLANG_GCC_MODE_NAME.pattern)
    # A gcc -O1 run that exits non-zero is no reference: another build
    # failing the same way (both exit 127, say) is no agreement.
    fails_ = ('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
              'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
              'printf "#!/bin/sh\\nexit 127\\n" > "$out"; chmod +x "$out"\n')
    _, c47 = run_collect(fails_, "c47.json", gcc_body=fails_)
    r47 = c47["programs"][0]["results"]
    check("collect: a gcc -O1 run exiting non-zero is no reference; the same failure elsewhere is not 'same'",
          r47["gcc"]["-O1"]["run"] == "exit status 127" and "runtime" not in r47["gcc"]["-O1"]
          and r47["lean-cc"]["-O1"]["run"] == "no reference" and "runtime" not in r47["lean-cc"]["-O1"])
    # A Clang whose config-free probe hangs: the probe times out, the
    # plain banner (a Clang 18) is refused, and the collection goes on.
    old_vt_ = collect.VERSION_TIMEOUT
    collect.VERSION_TIMEOUT = 1
    try:
        _, c48 = run_collect(f'exec {host_gcc} "$@"\n', "c48.json",
                             clang=("clang", 'case "$*" in "--no-default-config --version") sleep 5; exit 0;; '
                                    '--version) echo "clang version 18.1.8"; exit 0;; esac\n' + f'exec {host_gcc} "$@"\n'))
    finally:
        collect.VERSION_TIMEOUT = old_vt_
    check("collect: a Clang probe that times out is a failed probe; the other compilers are still collected",
          c48["compilers"]["clang"]["available"] is False
          and c48["programs"][0]["results"]["gcc"]["-O1"]["status"] == "ok"
          and c48["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "ok")
    # A Clang 15, which rejects --no-default-config, writing bytes that are
    # not text to stderr as it does: a failed probe, and the plain probe
    # still reads its banner.
    _, c54 = run_collect(f'exec {host_gcc} "$@"\n', "c54.json",
                         clang=("clang", 'case "$*" in "--no-default-config --version") printf "\\377\\376 bad\\n" >&2; exit 1;; '
                                '--version) echo "clang version 15.0.7"; exit 0;; esac\n' + f'exec {host_gcc} "$@"\n'))
    check("collect: undecodable output from the config-free Clang probe is a failed probe; the plain probe is used",
          c54["compilers"]["clang"]["available"] is True
          and c54["compilers"]["clang"]["version"] == "clang version 15.0.7"
          and c54["programs"][0]["results"]["clang"]["-O1"]["status"] == "ok")
    bad_ = os.path.join(work, "badver")
    with open(bad_, "w") as f:
        f.write('#!/bin/sh\nprintf "\\377\\376\\n"\n')
    os.chmod(bad_, 0o755)
    check("compiler_version: a first line that is not text is a failed probe", collect.compiler_version(bad_) is None)
    # A Clang found on the host whose two probes both fail: the page says
    # its version could not be read, not that there is no clang.
    _, c52 = run_collect(f'exec {host_gcc} "$@"\n', "c52.json", clang=("clang", "exit 1\n"))
    check("collect: a Clang that is found but answers neither version probe is unreadable, not missing",
          c52["compilers"]["clang"]["available"] is False
          and "its version could not be read" in c52["compilers"]["clang"].get("note", "")
          and "no clang on the host" not in c52["compilers"]["clang"].get("note", "")
          and c52["programs"][0]["results"]["gcc"]["-O1"]["status"] == "ok")
    # A program with a generation step (`gen`), generated sources
    # (`gen_srcs`), a source of this repository (`repo_srcs`) and link
    # arguments from the step (`link-args`).
    genscript_ = os.path.join(work, "gen-test.sh")
    with open(genscript_, "w") as f:
        # Run from the repository (a file of it by a relative path), not
        # from the collection's own working directory.
        # Its stdin is /dev/null.
        f.write('set -eu\n[ -f lean-toolchain ] || exit 7\n[ "$(readlink /proc/self/fd/0)" = /dev/null ] || exit 6\n'
                'root=$1 gen=$2\n[ "$3" = arg1 ]\n[ -d "$root" ]\n'
                '"$CC" --version > /dev/null\n'
                'printf "#define G_VALUE 42\\n" > "$gen/g.h"\n'
                'printf "#include \\"g.h\\"\\nint g_value(void) { return G_VALUE; }\\n" > "$gen/gen.c"\n'
                # A static archive that the program needs, named only in
                # link-args: a collector that dropped them would not link.
                'printf "int gx_value(void) { return 7; }\\n" > "$gen/gx.c"\n'
                '"$CC" -c "$gen/gx.c" -o "$gen/gx.o"\n'
                'ar rcs "$gen/libgx.a" "$gen/gx.o"\n'
                'rm "$gen/gx.c" "$gen/gx.o"\n'
                'printf "%s\\n" "$gen/libgx.a" -lm > "$gen/link-args"\n')
    with open(os.path.join(work, "gen-main.c"), "w") as f:
        f.write('#include <stdio.h>\n#include "g.h"\nint g_value(void);\nint gx_value(void);\n'
                'int main(void) { printf("%d %d %d\\n", g_value(), G_VALUE, gx_value()); return 0; }\n')
    gprog_ = os.path.join(work, "gen-programs.toml")
    def gen_programs(script):
        with open(gprog_, "w") as f:
            f.write('[[program]]\nname = "gentest"\ntitle = "Gen"\nkind = "software"\nrecord = "repo"\n'
                    'root = "scripts/tracker/classics"\n'
                    f'repo_srcs = ["{os.path.join(work, "gen-main.c")}"]\n'
                    f'gen = ["{script}", "arg1"]\ngen_srcs = ["gen.c"]\nlink = true\nrun = true\n'
                    'driver_calls = "g_value and gx_value once each"\n')
    def run_gen(lean_body, out):
        stand_in("lean-cc", 'if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n' + lean_body)
        stand_in("gcc", f'exec {host_gcc} "$@"\n')
        if os.path.exists(os.path.join(work, out)):
            os.remove(os.path.join(work, out))
        os.chdir(work)
        try:
            rc_ = collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                                "--programs", gprog_, "--out", out])
        finally:
            os.chdir(cwd)
        with open(os.path.join(work, out)) as f:
            return rc_, json.load(f)
    gen_programs(genscript_)
    # lean-cc: compiles, but records the include path it was given, and
    # refuses the generated unit with a located diagnostic.
    # The step's capture files are made in the collection's scratch
    # directory (its mkdtemp), not in tempfile's default (/tmp is RAM on
    # some hosts). And the step gets the collection's environment (CC is
    # the configured gcc, not this process's CC, here `false`).
    real_tf_, real_mkd_ = tempfile.TemporaryFile, tempfile.mkdtemp
    tf_dirs_, mkd_ = [], []
    def tf_(*a_, **k_):
        tf_dirs_.append(k_.get("dir"))
        return real_tf_(*a_, **k_)
    def mkd_f_(*a_, **k_):
        mkd_.append(real_mkd_(*a_, **k_))
        return mkd_[-1]
    tempfile.TemporaryFile, tempfile.mkdtemp = tf_, mkd_f_
    old_cc_ = os.environ.get("CC")
    os.environ["CC"] = "false"
    try:
        rcg_, cg_ = run_gen('for a; do case $a in -I*generated) echo "$a" > "' + work + '/gen-inc";; esac; done\n'
                            'for a; do case $a in *gen.c) echo "$a:1:5: error: m in \'$a\' [slice.type]" >&2; '
                            'echo "lean-cc: $a: outside the slice (1 reason above)" >&2; exit 1;; esac; done\n'
                            f'exec {host_gcc} "$@"\n', "cg.json")
    finally:
        tempfile.TemporaryFile, tempfile.mkdtemp = real_tf_, real_mkd_
        if old_cc_ is None:
            del os.environ["CC"]
        else:
            os.environ["CC"] = old_cc_
    check("collect: a generation step's capture files are made in the collection's scratch directory",
          len(mkd_) == 1 and tf_dirs_ == [mkd_[0]] * 3)
    pg_ = cg_["programs"][0]
    check("collect: a generation step's sources and headers are used by gcc, and lean-cc gets the include path",
          rcg_ == 0 and pg_["units"][-1] == "generated/gen.c" and len(pg_["units"]) == 2
          and pg_["results"]["gcc"]["-O1"]["status"] == "ok" and pg_["results"]["gcc"]["-O1"]["run"] == "reference"
          and os.path.isfile(os.path.join(work, "gen-inc")))
    # lean-cc compiles every unit and links with the step's link
    # arguments: without the archive the link fails, so a run that agrees
    # with gcc's shows that lean-cc's link got them too.
    rcl_, cl_ = run_gen('for a; do case $a in *libgx.a) echo "$a" > "' + work + '/gen-link";; esac; done\n'
                        f'exec {host_gcc} "$@"\n', "cl.json")
    pl_ = cl_["programs"][0]["results"]["lean-cc"]["-O1"]
    check("collect: lean-cc's link of a program with a generation step gets the step's link arguments",
          rcl_ == 0 and pl_["status"] == "ok" and pl_["run"] == "same"
          and os.path.isfile(os.path.join(work, "gen-link")))
    # A compile that exits 0 and writes no object has not compiled: each
    # attempt writes its own object, so a later attempt does not inherit an
    # earlier one's. The stand-in writes its object unless OBJMODE says
    # not: "none" never, "once" on its first attempt only, "first" on every
    # attempt but its first (an objectless first attempt is not hidden by
    # the ones after it).
    nob_cc_ = ('if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n'
               'obj=; prev=\nfor a; do [ "$prev" = -o ] && obj=$a; prev=$a; done\n'
               '[ -n "$obj" ] || exit 0\n'
               'n=$(cat "' + work + '/nob-n" 2>/dev/null || echo 0); echo $((n + 1)) > "' + work + '/nob-n"\n'
               '[ "${OBJMODE:-}" = none ] && exit 0\n'
               'case " $* " in *" -c "*) comp=1;; *) comp=;; esac\n'
               '[ "${OBJMODE:-}" = empty ] && [ -n "$comp" ] && { : > "$obj"; exit 0; }\n'
               '[ "${OBJMODE:-}" = emptyfirst ] && [ -n "$comp" ] && [ "$n" -eq 0 ] && { : > "$obj"; exit 0; }\n'
               '[ "${OBJMODE:-}" = emptylink ] && [ -z "$comp" ] && { : > "$obj"; exit 0; }\n'
               'if [ "${OBJMODE:-}" = panicky ]; then i=0; while [ $i -lt 20 ]; do echo "PANIC: p $i" >&2; i=$((i + 1));'
               ' done; exit 0; fi\n'
               'if [ "${OBJMODE:-}" = noisy ]; then i=0; while [ $i -lt 40 ]; do echo "a note $i" >&2; i=$((i + 1)); done;'
               ' exit 0; fi\n'
               '[ "${OBJMODE:-}" = once ] && [ "$n" -ge 1 ] && exit 0\n'
               '[ "${OBJMODE:-}" = first ] && [ "$n" -eq 0 ] && exit 0\n'
               'echo obj > "$obj"\n')
    nob_prog_ = os.path.join(work, "nob-programs.toml")
    with open(nob_prog_, "w") as f:
        f.write('[[program]]\nname = "nob"\ntitle = "T"\nkind = "classic"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\n')

    def run_nob(out, objmode=None, reps="1", progs=None):
        stand_in("lean-cc", nob_cc_)
        stand_in("gcc", f'exec {host_gcc} "$@"\n')
        for x_ in ("nob-n", out):
            if os.path.exists(os.path.join(work, x_)):
                os.remove(os.path.join(work, x_))
        if objmode:
            os.environ["OBJMODE"] = objmode
        os.chdir(work)
        try:
            collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                          "--reps", reps, "--programs", progs or nob_prog_, "--out", out])
        finally:
            os.chdir(cwd)
            os.environ.pop("OBJMODE", None)
        with open(os.path.join(work, out)) as f:
            return json.load(f)["programs"][0]
    nob1_, nob2_, nob3_ = run_nob("nob1.json", "none"), run_nob("nob2.json", "once", "2"), run_nob("nob3.json", None, "2")
    nob4_ = run_nob("nob4.json", "first", "2")
    check("collect: a compile that exits 0 and writes no object is an error, on any attempt, the first too (a later"
          " attempt that writes one does not hide it); two attempts that each write one are ok",
          [x_["results"]["lean-cc"]["-O1"]["status"] for x_ in (nob1_, nob2_, nob3_, nob4_)]
          == ["error", "error", "ok", "error"]
          and "the compile exited 0 but wrote no object" in json.dumps(nob1_.get("other_errors")))
    # Forty ordinary lines before it do not crowd the collector's own
    # reason out of the capped list; a program with two units of one
    # displayed name is refused before it is compiled.
    nob5_ = run_nob("nob5.json", "noisy")
    nob5p_ = run_nob("nob5p.json", "panicky")
    nobd_ = os.path.join(work, "nob-dup-programs.toml")
    with open(nobd_, "w") as f:
        f.write('[[program]]\nname = "nob"\ntitle = "T"\nkind = "classic"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c", "wc.c"]\n')
    try:
        run_nob("nob6.json", None, "1", nobd_)
        nobd_err_ = None
    except SystemExit as e:
        nobd_err_ = str(e)
    # An empty object (every attempt's, or the first of two) is no object;
    # an empty executable from a link that exits 0 is no link.
    nob7_, nob8_ = run_nob("nob7.json", "empty"), run_nob("nob8.json", "emptyfirst", "2")
    nobl_ = os.path.join(work, "nob-link-programs.toml")
    with open(nobl_, "w") as f:
        f.write('[[program]]\nname = "nob"\ntitle = "T"\nkind = "classic"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\nlink = true\n')
    nob9_ = run_nob("nob9.json", "emptylink", "1", nobl_)
    check("collect: an empty object, on any attempt, is a compile error with its reason published; an empty"
          " executable from a link that exits 0 is a failed link",
          [x_["results"]["lean-cc"]["-O1"]["status"] for x_ in (nob7_, nob8_)] == ["error", "error"]
          and all(any("wrote no object" in y_ for y_ in x_.get("other_errors", [])) for x_ in (nob7_, nob8_))
          and nob9_["results"]["lean-cc"]["-O1"].get("link") == "failed"
          and nob9_["results"]["lean-cc"]["-O1"]["status"] == "link-failed")
    check("collect: the no-object reason is kept ahead of forty ordinary lines, and of twenty failure lines; two units"
          " shown under one name are refused",
          nob5_["results"]["lean-cc"]["-O1"]["status"] == "error"
          and any("wrote no object" in x_ for x_ in nob5_.get("other_errors", []))
          and nob5p_["results"]["lean-cc"]["-O1"]["status"] == "error"
          and len(nob5p_.get("other_errors", [])) == collect.MAX_OTHER
          and any("wrote no object" in x_ for x_ in nob5p_.get("other_errors", []))
          and nobd_err_ is not None and "two of its units are shown as" in nobd_err_)
    # theorem-ast.py's committed path: the record is accepted only from a
    # compile that wrote its object, and a unit whose preprocessing read a
    # fetched record's file is refused, though that file gives no system
    # file (a quoted include into .cache/bench, or into $BENCH_CACHE
    # elsewhere). The stand-in writes the record it is given (EREC) and its
    # object unless NOOBJ is set, both read from files beside it (its
    # environment is only what theorem-ast.py gives lean-cc).
    el_cc_ = ('EREC=$(cat "$0.erec"); NOOBJ=$(cat "$0.noobj" 2>/dev/null || :)\n'
              'rec=; obj=; prev=\nfor a; do [ "$prev" = -o ] && obj=$a; case $a in -fvcc-ast-record=*) '
              'rec=${a#-fvcc-ast-record=};; esac; prev=$a; done\n'
              'cp "$EREC" "$rec"\nif [ "${NOOBJ:-}" = empty ]; then : > "$obj"; elif [ -z "${NOOBJ:-}" ]; then'
              ' echo obj > "$obj"; fi\n')
    el_bin_ = os.path.join(work, "el-lean-cc")
    with open(el_bin_, "w") as f:
        f.write("#!/bin/sh\n" + el_cc_)
    os.chmod(el_bin_, 0o755)
    el_cache_ = os.path.join(work, "el-cache")
    os.makedirs(os.path.join(el_cache_, "r"), exist_ok=True)

    def el_(reads, noobj=False, cache=None, src="scripts/tracker/classics/wc.c", source=None, lookups=()):
        doc_ = "unit document"
        rec_ = os.path.join(work, "el-rec.json")
        with open(rec_, "w") as f:
            json.dump({"unit": {"document": doc_, "sha256": hashlib.sha256(doc_.encode()).hexdigest()},
                       "intakeInputs": {"kind": "system-files", "systemFiles": []},
                       "source": dict({"reads": reads, "cpath": "", "cIncludePath": "",
                                       "lookups": list(lookups) if isinstance(lookups, tuple) else lookups},
                                      **(source or {}))}, f)
        saved_ = {k_: os.environ.get(k_) for k_ in ("BENCH_CACHE",)}
        with open(el_bin_ + ".erec", "w") as f:
            f.write(rec_)
        if os.path.exists(el_bin_ + ".noobj"):
            os.remove(el_bin_ + ".noobj")
        if noobj:
            with open(el_bin_ + ".noobj", "w") as f:
                f.write(noobj if isinstance(noobj, str) else "1")
        if cache:
            os.environ["BENCH_CACHE"] = cache
        try:
            tam_.elaborate(dict(program="x", namespace="N", src=src, defs=[]), el_bin_)
            return None
        except RuntimeError as e:
            return str(e)
        finally:
            for k_, v_ in saved_.items():
                if v_ is None:
                    os.environ.pop(k_, None)
                else:
                    os.environ[k_] = v_
    el_ok_ = el_(["/usr/include/stdio.h"])
    el_cpath_ = [el_(["/usr/include/stdio.h"], source={k_: "/opt/inc"}) for k_ in ("cpath", "cIncludePath")]
    check("theorem-ast: a record that says its compile read CPATH or C_INCLUDE_PATH is refused",
          all(x_ is not None and "include-path variable" in x_ for x_ in el_cpath_))
    el_noobj_ = el_(["/usr/include/stdio.h"], noobj=True)
    el_rel_ = el_([".cache/bench/r/x.h"])
    el_abs_ = el_([os.path.join(el_cache_, "r", "x.h")], cache=el_cache_)
    el_none_ = el_(None)
    # A sibling of the cache whose name merely starts with the cache's is
    # no fetched record's; a primary source linked into the cache is.
    el_sib_ = el_([el_cache_ + "2/x.h"], cache=el_cache_)
    with open(os.path.join(el_cache_, "r", "x.c"), "w") as f:
        f.write("int main(void) { return 0; }\n")
    el_link_ = os.path.join(work, "el-link.c")
    if not os.path.lexists(el_link_):
        os.symlink(os.path.join(el_cache_, "r", "x.c"), el_link_)
    el_src_ = el_(["/usr/include/stdio.h"], cache=el_cache_, src=el_link_)
    # A symbolic link at any component inside the cache, pointing outside
    # it, makes the name a fetched record's (bench/run.py refuses such a
    # name too): a record directory, a directory in the middle of the
    # path, or the file itself; for a read and for the primary source. A
    # primary source outside the repository (not in the cache) is refused.
    el_else_ = os.path.join(work, "el-elsewhere")
    os.makedirs(el_else_, exist_ok=True)
    for n_, t_ in (("zlib.h", "#define Z 1\n"), ("x.c", "int main(void) { return 0; }\n")):
        with open(os.path.join(el_else_, n_), "w") as f:
            f.write(t_)
    for l_, t_ in ((os.path.join(el_cache_, "zl"), el_else_), (os.path.join(el_cache_, "r", "sub"), el_else_),
                   (os.path.join(el_cache_, "r", "leaf.h"), os.path.join(el_else_, "zlib.h"))):
        if not os.path.lexists(l_):
            os.symlink(t_, l_)
    el_syml_ = [el_([os.path.join(el_cache_, "zl", "zlib.h")], cache=el_cache_),
                el_([os.path.join(el_cache_, "r", "sub", "zlib.h")], cache=el_cache_),
                el_([os.path.join(el_cache_, "r", "leaf.h")], cache=el_cache_),
                el_([os.path.join(el_cache_, "r", "sub", "..", "x.c")], cache=el_cache_)]
    el_symsrc_ = el_(["/usr/include/stdio.h"], cache=el_cache_, src=os.path.join(el_cache_, "r", "sub", "x.c"))
    el_out_ = el_(["/usr/include/stdio.h"], src=os.path.join(el_else_, "x.c"))
    # Two links: one outside the cache to a link inside it, which points
    # out of the cache, or back into the repository (realpath follows both
    # at once; the kernel's walk sees the inner one). For a read and for the
    # primary source.
    el_in_out_ = os.path.join(el_cache_, "r", "out2")
    el_in_back_ = os.path.join(el_cache_, "r", "back2")
    for l_, t_ in ((el_in_out_, el_else_), (el_in_back_, os.path.join(ROOT, "scripts", "tracker", "classics")),
                   (os.path.join(work, "el-alias-out"), el_in_out_), (os.path.join(work, "el-alias-back"), el_in_back_)):
        if not os.path.lexists(l_):
            os.symlink(t_, l_)
    el_two_ = [el_([os.path.join(work, "el-alias-out", "zlib.h")], cache=el_cache_),
               el_([os.path.join(work, "el-alias-back", "wc.c")], cache=el_cache_)]
    el_two_src_ = [el_(["/usr/include/stdio.h"], cache=el_cache_, src=os.path.join(work, "el-alias-out", "x.c")),
                   el_(["/usr/include/stdio.h"], cache=el_cache_, src=os.path.join(work, "el-alias-back", "wc.c"))]
    check("theorem-ast: a two-link chain (a link outside the cache to one inside it, pointing out of the cache or back"
          " into the repository) is a fetched record's name, for a read and for the primary source",
          all(x_ is not None and "includes a fetched record's file" in x_ for x_ in el_two_)
          and all(x_ is not None and "resolves to a fetched record's file" in x_ for x_ in el_two_src_))
    # A verdict is one line whatever a path in it holds; lean-cc's
    # transcript goes to stderr, indented, outside the verdict stream.
    sy_buf_, sy_err_ = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(sy_buf_), contextlib.redirect_stderr(sy_err_):
        tam_.say("SKIP", "p", "headers differ (/usr/include/a\nFAIL x: b.h, c\u2028d.h)")
        tam_.transcript("PASS q: not a verdict\nsecond")
    check("theorem-ast: a verdict with a line break in a path is one line; the compiler's transcript is indented, on"
          " stderr",
          sy_buf_.getvalue().count("\n") == 1 and len(sy_buf_.getvalue().splitlines()) == 1
          and sy_buf_.getvalue().startswith("SKIP p: ")
          and "\\u000a" in sy_buf_.getvalue() and "\\u2028" in sy_buf_.getvalue()
          and sy_err_.getvalue() == "  | PASS q: not a verdict\n  | second\n")
    # An empty object is no object.
    el_empty_ = el_(["/usr/include/stdio.h"], noobj="empty")
    check("theorem-ast: a compile that writes an empty object is refused, as one that writes none is",
          el_empty_ is not None and "wrote no object, or an empty one" in el_empty_)
    check("theorem-ast: a name through a symbolic link inside the bench cache (a record directory, one in the middle"
          " of the path, the file itself) is a fetched record's, for a read and for the primary source; a primary"
          " source outside the repository is refused",
          all(x_ is not None and "includes a fetched record's file" in x_ for x_ in el_syml_)
          and el_symsrc_ is not None and "resolves to a fetched record's file" in el_symsrc_
          and el_out_ is not None and "resolves outside the repository" in el_out_)
    check("theorem-ast: a committed row's record is refused from a compile that wrote no object, or with no read"
          " list; a unit that read a fetched record's file (under .cache/bench, or the configured cache"
          " elsewhere) is refused though the file gives no system file",
          el_ok_ is None and el_noobj_ is not None and "wrote no object" in el_noobj_
          and el_rel_ is not None and "includes a fetched record's file (.cache/bench/r/x.h)" in el_rel_
          and el_abs_ is not None and "includes a fetched record's file" in el_abs_
          and el_none_ is not None and "source.reads" in el_none_)
    # The file lookups (source.lookups, #1482: __has_include,
    # __has_include_next, __has_embed): a found file is
    # held to a read's rule (a fetched record's file is refused, though
    # nothing read it), an absent lookup is accepted, a lookup of a file of
    # this repository too; a record with no lookup list, or with an entry
    # that is not a lookup, is refused.

    def lk_(name, found, op="__has_include", quoted=True, d="scripts/tracker/classics/", start=0):
        return {"op": op, "name": name, "quoted": quoted, "dir": d, "start": start, "found": found}
    el_lk_ok_ = el_(["/usr/include/stdio.h"], lookups=[lk_("wc.c", "scripts/tracker/classics/wc.c"),
                                                       lk_("absent.h", None, op="__has_include_next", quoted=False,
                                                           d=None)])
    el_lk_abs_ = el_(["/usr/include/stdio.h"], lookups=[lk_(os.path.join(el_cache_, "r", "nothere.h"), None, d=None)],
                     cache=el_cache_)
    el_lk_rel_ = el_(["/usr/include/stdio.h"], lookups=[lk_("x.h", ".cache/bench/r/x.h", d=".cache/bench/r/")])
    el_lk_cache_ = el_(["/usr/include/stdio.h"], cache=el_cache_,
                       lookups=[lk_(os.path.join(el_cache_, "r", "x.c"), os.path.join(el_cache_, "r", "x.c"), d=None)])
    el_lk_link_ = el_(["/usr/include/stdio.h"], cache=el_cache_,
                      lookups=[lk_("zlib.h", os.path.join(el_cache_, "r", "leaf.h"), quoted=False, d=None, start=2)])
    el_lk_emb_ = el_(["/usr/include/stdio.h"], cache=el_cache_,
                     lookups=[lk_("x.c", os.path.join(el_cache_, "r", "x.c"), op="__has_embed", quoted=False, d=None)])
    el_lk_emb_abs_ = el_(["/usr/include/stdio.h"],
                         lookups=[lk_("absent.bin", None, op="__has_embed"),
                                  lk_("wc.c", "scripts/tracker/classics/wc.c", op="__has_embed")])
    el_lk_next_ = el_(["/usr/include/stdio.h"], cache=el_cache_,
                      lookups=[lk_("x.c", os.path.join(el_cache_, "r", "x.c"), op="__has_include_next", quoted=False,
                                   d=None, start=1)])
    # Not in the canonical order (--check-ast-record's): reversed, or one
    # lookup twice.
    el_lk_rev_ = el_(["/usr/include/stdio.h"], lookups=[lk_("b.h", None), lk_("a.h", None)])
    el_lk_dup_ = el_(["/usr/include/stdio.h"], lookups=[lk_("a.h", None), lk_("a.h", None)])
    el_lk_none_ = el_(["/usr/include/stdio.h"], lookups=None)
    el_lk_bad_ = [el_(["/usr/include/stdio.h"], lookups=[b_]) for b_ in (
        dict(lk_("a.h", None), op="#embed"), dict(lk_("a.h", None, op="__has_embed"), answer=1), {k_: v_ for k_, v_ in lk_("a.h", None).items() if k_ != "found"},
        dict(lk_("a.h", None), start=-1), dict(lk_("a.h", None), start=True), dict(lk_("a.h", None), found=1),
        dict(reversed(list(lk_("a.h", None).items()))), "a.h")]
    check("theorem-ast: a file a __has_include, __has_include_next or __has_embed lookup found is held to a read's"
          " rule (a fetched record's file, under .cache/bench, the configured cache or through a link in it, is"
          " refused, though nothing read it, the refusal naming the lookup's operator); an absent lookup is accepted,"
          " in the cache too, and a found file of this repository; a record with no lookup list, an entry that is"
          " not a lookup, or a list reversed or repeating a lookup, is refused",
          el_lk_ok_ is None and el_lk_abs_ is None
          and all(x_ is not None and "whose preprocessing's lookup finds a fetched record's file" in x_
                  for x_ in (el_lk_rel_, el_lk_cache_, el_lk_link_, el_lk_emb_, el_lk_next_))
          and el_lk_emb_abs_ is None
          and el_lk_rel_ is not None and "(.cache/bench/r/x.h by __has_include)" in el_lk_rel_
          and el_lk_emb_ is not None and " by __has_embed)" in el_lk_emb_
          and el_lk_next_ is not None and " by __has_include_next)" in el_lk_next_
          and all(x_ is not None and "not sorted by their JSON text, each once" in x_ for x_ in (el_lk_rev_, el_lk_dup_))
          and el_lk_none_ is not None and "source.lookups" in el_lk_none_
          and all(x_ is not None and "file lookup that is not one" in x_ for x_ in el_lk_bad_))
    check("theorem-ast: a read under a sibling of the bench cache whose name starts with the cache's is no"
          " fetched file; a primary source that resolves (by a symbolic link) into the cache is refused",
          el_sib_ is None and el_src_ is not None and "resolves to a fetched record's file" in el_src_)
    # A row of several units (theoremrows.units_recipe; theorem-ast.py and
    # theorem-proofs.py apply the one rule): its srcs under its root, then
    # its repo_srcs (collect.py's link order), its repo_incs then its incs,
    # and its defines, each joined to its operand; one constant per unit,
    # named after its source.
    mu_row_ = dict(name="nauty-canon16", title="t", kind="software", record="nauty", root="nauty/unpacked/nauty2_9_3",
                   repo_srcs=["scripts/tracker/packages/nauty/canon16.c"],
                   srcs=["nauty.c", "nautil.c", "naugraph.c", "schreier.c", "naurng.c"],
                   incs=["."], repo_incs=["scripts/tracker/packages/nauty"],
                   defs=["-DWORDSIZE=64", "-DHAVE_HWLZCNT=0", "-DHAVE_HWPOPCNT=0"], link=True, run=True,
                   driver_calls="canon16's canonical labelling once")
    mu_ok_ = theoremrows.units_recipe("nauty-canon16", mu_row_)

    def mu_err_(**kw_):
        try:
            theoremrows.units_recipe("x", dict(mu_row_, **kw_))
            return None
        except ValueError as e:
            return str(e)
    mu_bad_ = {"nodash": mu_err_(defs=["WORDSIZE=64"]), "level": mu_err_(defs=["-O2"]),
               "libs": mu_err_(libs=["-lm"]), "gen": mu_err_(gen=["scripts/g.sh"]),
               "twice": mu_err_(repo_srcs=["scripts/tracker/packages/nauty/nauty.c"]),
               "name": mu_err_(repo_srcs=["scripts/tracker/packages/nauty/canon-16.c"]),
               "notc": mu_err_(repo_srcs=["scripts/tracker/packages/nauty/canon16.h"]),
               "dots": mu_err_(srcs=["../x/nauty.c", "nautil.c"]),
               "incdots": mu_err_(incs=[".."]), "abs": mu_err_(repo_incs=["/usr/include"]),
               "root": mu_err_(root="other/unpacked"), "record": mu_err_(record="../x"),
               "nodc": mu_err_(driver_calls=None), "blankdc": mu_err_(driver_calls=" "),
               "nulsrc": mu_err_(srcs=["na\0/nauty.c", "nautil.c"]), "nuldef": mu_err_(defs=["-DA=\0"])}
    mu_nodc_ok_ = theoremrows.units_recipe("x", dict({k_: v_ for k_, v_ in mu_row_.items() if k_ != "driver_calls"},
                                                    run=False))
    check("theorem rows: a row of several units gives its srcs under its root, then its repo_srcs, each named after"
          " its source, its repo_incs then its incs, and its defines; defines not joined to -D/-U, a level,"
          " libraries, a generation step, two units of one name, a name that is no Lean identifier or no .c, a '..'"
          " component, an absolute path, a root outside its record, a bad record, a NUL in a path or define, and a run"
          " through a driver without a nonblank driver_calls (collect.py's rule) are refused",
          [c_ for c_, _, _ in mu_ok_["units"]] == ["nauty", "nautil", "naugraph", "schreier", "naurng", "canon16"]
          and mu_ok_["units"][0] == ("nauty", "cache", "nauty/unpacked/nauty2_9_3/nauty.c")
          and mu_ok_["units"][-1] == ("canon16", "repo", "scripts/tracker/packages/nauty/canon16.c")
          and mu_ok_["incs"] == [("repo", "scripts/tracker/packages/nauty"), ("cache", "nauty/unpacked/nauty2_9_3")]
          and mu_ok_["defs"] == mu_row_["defs"]
          and all(v_ is not None for v_ in mu_bad_.values())
          and "not a define" in mu_bad_["nodash"] and "not a define" in mu_bad_["level"]
          and "has no libs" in mu_bad_["libs"] and "has no gen" in mu_bad_["gen"]
          and "two of its units are named 'nauty'" in mu_bad_["twice"]
          and "a Lean identifier" in mu_bad_["name"] and "a Lean identifier" in mu_bad_["notc"]
          and all("no '..' component" in mu_bad_[k_] for k_ in ("dots", "incdots", "abs"))
          and "not in its record" in mu_bad_["root"] and "not a record's name" in mu_bad_["record"]
          and all("needs driver_calls" in mu_bad_[k_] for k_ in ("nodc", "blankdc"))
          and "nor a NUL" in mu_bad_["nulsrc"] and "not a define" in mu_bad_["nuldef"]
          and len(mu_nodc_ok_["units"]) == 6
          and theoremrows.several_units(mu_row_)
          and not theoremrows.several_units(dict(mu_row_, srcs=[], repo_srcs=["a.c"]))
          and not theoremrows.several_units(dict(mu_row_, bench=["fib"])))
    mu_in_ok_ = theoremrows.units_recipe("x", dict(mu_row_, inputs=["scripts/tracker/packages/nauty/./canon16.h"]))
    mu_in_bad_ = [mu_err_(inputs=["../x.h"]), mu_err_(inputs=["/etc/x.h"]), mu_err_(inputs="x.h"),
                  mu_err_(inputs=["a.h", "./a.h"]), mu_err_(inputs=["a\0.h"]), mu_err_(inputs=["inc/cfg.h/."]),
                  mu_err_(inputs=["inc/"]), mu_err_(inputs=["."])]
    check("theorem rows (#1534): a row of several units' inputs are files of this repository, normalized, each once;"
          " a '..' component, an absolute path, a NUL, a non-list, a file twice or a spelling ending in '/' or '/.'"
          " is refused",
          mu_in_ok_["inputs"] == [("repo", "scripts/tracker/packages/nauty/canon16.h")] and mu_ok_["inputs"] == []
          and all(v_ is not None for v_ in mu_in_bad_))
    # theorem-proofs.py: a row of several units checks the statement's units
    # against the recipe's constants, in link order, each declared in the
    # ast module (the pair probe's text; Lean stubbed); a row whose recipe
    # is refused fails both statements before any Lean.
    mu_tr_ = dict(program="nauty-canon16", namespace="TrackerTheorems.NautyCanon",
                  ast="TrackerTheorems/NautyCanon/Program.lean", file="TrackerTheorems/NautyCanon/Spec.lean",
                  statements=["CSpec", "MachineSpec"], proofs=[], libc=["putchar"])
    mu_seen_ = []
    saved_lo_ = tpm_.lean_output
    tpm_.lean_output = lambda text_: (mu_seen_.append(text_), (0, "PROBE-PAIR-OK\n"))[1]
    try:
        mu_v_ = tpm_.row_verdicts(mu_tr_, mu_row_)
        mu_vbad_ = tpm_.row_verdicts(mu_tr_, dict(mu_row_, defs=["WORDSIZE=64"]))
    finally:
        tpm_.lean_output = saved_lo_
    mu_want_ = [f"unless us[{k_}]!.isConstOf `TrackerTheorems.NautyCanon.{c_} && modOf"
                f" `TrackerTheorems.NautyCanon.{c_} == some `TrackerTheorems.NautyCanon.Program do"
                for k_, c_ in enumerate(["nauty", "nautil", "naugraph", "schreier", "naurng", "canon16"])]
    check("theorem-proofs: a row of several units has its statement's units checked as its constants in link order,"
          " each declared in the ast module, and their number; a row of several units whose recipe is refused is a"
          " FAIL of both statements, with no Lean run",
          [v_[0] for v_ in mu_v_] == ["SKIP", "SKIP"] and len(mu_seen_) == 1
          and all(w_ in mu_seen_[0] for w_ in mu_want_)
          and [mu_seen_[0].index(w_) for w_ in mu_want_] == sorted(mu_seen_[0].index(w_) for w_ in mu_want_)
          and "unless us.length == 6 do" in mu_seen_[0] and 'getString! == "program"' not in mu_seen_[0]
          and [v_[0] for v_ in mu_vbad_] == ["FAIL", "FAIL"] and "not a define" in mu_vbad_[0][3])
    # theorem-ast.py on a row of several units, with lean-cc: a driver of
    # this repository (tests/tracker-units/driver.c) including a
    # header of a stand-in fetched record (lib.h, beside lib.c and util.c,
    # copied into a scratch bench cache) and one of its repo_incs, compiled
    # with the row's define. Written, then checked (PASS); then broken one
    # way at a time.
    mu_cc_ = os.environ.get("VCC_TRACKER_LEAN_CC") or os.path.join(ROOT, ".lake", "build", "bin", "lean-cc")
    if not (os.path.isfile(mu_cc_) and os.access(mu_cc_, os.X_OK)):
        check(f"theorem-ast: a row of several units, through lean-cc ({mu_cc_}; build lean-cc first)", False)
    else:
        mu_dir_ = os.path.join(work, "units")
        mu_cache_ = os.path.join(mu_dir_, "cache")
        mu_rec_ = os.path.join(mu_cache_, "fx", "src")
        os.makedirs(mu_rec_)
        os.makedirs(os.path.join(mu_cache_, "other"))
        for n_ in ("lib.c", "lib.h", "util.c"):
            shutil.copy(os.path.join(ROOT, "tests", "tracker-units", "record", n_), mu_rec_)
        mu_prog_ = ('[[program]]\nname = "fx-units"\ntitle = "t"\nkind = "software"\nrecord = "fx"\nroot = "fx/src"\n'
                    'srcs = ["lib.c", "util.c"]\nrepo_srcs = ["tests/tracker-units/driver.c"]\n'
                    'incs = ["."]\nrepo_incs = ["tests/tracker-units/include"]\ndefs = ["-DSCALE=3"]\n'
                    'inputs = ["tests/tracker-units/include/cfg.h"]\n'
                    'link = true\nrun = true\ndriver_calls = "lib_scale once"\n')
        mu_thm_ = ('[[theorem]]\nprogram = "fx-units"\nnamespace = "TrackerTheorems.FxUnits"\n'
                   'ast = "TrackerTheorems/FxUnits/Program.lean"\nfile = "TrackerTheorems/FxUnits/Spec.lean"\n'
                   'statements = ["CSpec", "MachineSpec"]\nsummary = "A scratch row"\n')
        mu_pt_, mu_tt_ = os.path.join(mu_dir_, "programs.toml"), os.path.join(mu_dir_, "theorems.toml")
        mu_mod_ = os.path.join(mu_dir_, "TrackerTheorems", "FxUnits", "Program.lean")
        with open(mu_tt_, "w") as f:
            f.write(mu_thm_)
        mu_saved_ = (tam_.PROGRAMS, tam_.THEOREMS, tam_.AST_ROOT, tam_.verify_record, tam_.MANIFEST)
        mu_env_saved_ = {k_: os.environ.get(k_) for k_ in ("BENCH_CACHE", "BENCH_MANIFEST", "TMPDIR", "CPATH",
                                                          "C_INCLUDE_PATH", "DEPENDENCIES_OUTPUT", "BASH_ENV",
                                                          "ENV", "SHELLOPTS", "UNZIP", "ZIPINFO", "FOO_TEST",
                                                          "TAR_OPTIONS", "XDG_CACHE_HOME")}
        # A dependency file the environment names (DEPENDENCIES_OUTPUT): gcc
        # (the search-list probe) would write it, and lean-cc refuses to run
        # with it set; no child gets it (childenv.child_env).
        mu_deps_ = os.path.join(mu_dir_, "deps.d")
        mu_tmp_ = os.path.join(mu_dir_, "tmp")
        os.makedirs(mu_tmp_)
        # A scratch manifest naming the stand-in record (verify_record reads
        # which records exist from it).
        mu_man_ = os.path.join(mu_dir_, "MANIFEST")
        with open(mu_man_, "w") as f:
            f.write("[fx]\nkind: tool\n")
        # Include-path variables the compiles must not see: a directory with a
        # header of the name the driver includes (CPATH), and one of a system
        # header's (C_INCLUDE_PATH).
        mu_envinc_ = os.path.join(mu_dir_, "envinc")
        os.makedirs(mu_envinc_)
        for n_ in ("cfg.h", "stddef.h"):
            with open(os.path.join(mu_envinc_, n_), "w") as f:
                f.write("#define FROM_ENV 1\n")

        def mu_restore_env_():
            for k_, v_ in mu_env_saved_.items():
                if v_ is None:
                    os.environ.pop(k_, None)
                else:
                    os.environ[k_] = v_

        def mu_run_(args_, prog_=mu_prog_, verify_=lambda rec_: None, cache_=mu_cache_, tmp_=mu_tmp_, prog_name_="fx-units",
                    env_=None):
            with open(mu_pt_, "w") as f:
                f.write(prog_)
            tam_.PROGRAMS, tam_.THEOREMS, tam_.AST_ROOT, tam_.verify_record = mu_pt_, mu_tt_, mu_dir_, verify_
            tam_.MANIFEST = mu_man_
            os.environ.update(BENCH_CACHE=cache_, TMPDIR=tmp_, CPATH=mu_envinc_, C_INCLUDE_PATH=mu_envinc_,
                              DEPENDENCIES_OUTPUT=mu_deps_, **(env_ or {}))
            buf_, ebuf_ = io.StringIO(), io.StringIO()
            try:
                with contextlib.redirect_stdout(buf_), contextlib.redirect_stderr(ebuf_):
                    rc_ = tam_.main(["--lean-cc", mu_cc_, *args_, prog_name_])
            finally:
                tam_.PROGRAMS, tam_.THEOREMS, tam_.AST_ROOT, tam_.verify_record, tam_.MANIFEST = mu_saved_
                mu_restore_env_()
            return rc_, buf_.getvalue() + ebuf_.getvalue()
        # The records the checker's own compiles produce (record_of), for
        # what their preprocessing read.
        mu_ro_real_, mu_w_reads_ = tam_.record_of, []

        def mu_ro_spy_(*a_, **kw_):
            out_ = mu_ro_real_(*a_, **kw_)
            mu_w_reads_.append((out_.get("source") or {}).get("reads") or [])
            return out_
        tam_.record_of = mu_ro_spy_
        try:
            mu_w_ = mu_run_([])
        finally:
            tam_.record_of = mu_ro_real_
        mu_text_ = open(mu_mod_, encoding="utf-8").read() if os.path.isfile(mu_mod_) else ""
        # (If none was written, the cases below write theirs, and fail.)
        os.makedirs(os.path.dirname(mu_mod_), exist_ok=True)
        mu_c_ = mu_run_(["--check"])
        # Each unit's document is the one lean-cc records for its source with
        # the row's include directories and defines, compiled on its own.
        mu_docs_ = []
        mu_cwd_ = os.path.join(mu_dir_, "own")
        os.makedirs(mu_cwd_)
        os.symlink(ROOT, os.path.join(mu_cwd_, "repo"))
        os.symlink(mu_cache_, os.path.join(mu_cwd_, "cache"))
        mu_sys_, mu_own_rc_ = [], []
        # The independent compiles' own clean environment (the deliberately
        # set variables go to the checker's runs only).
        mu_own_xdg_ = os.path.join(mu_dir_, "own-xdg")
        os.makedirs(mu_own_xdg_)
        mu_clean_ = childenv.child_env(TMPDIR=os.path.abspath(mu_tmp_), XDG_CACHE_HOME=mu_own_xdg_)
        # The inherited variables every child gets, as far as this process
        # has them.
        mu_base_keys_ = {k_ for k_ in childenv.INHERITED if k_ in os.environ} | {"LC_ALL"}
        for k_, src_ in enumerate(["cache/fx/src/lib.c", "cache/fx/src/util.c",
                                   "repo/tests/tracker-units/driver.c"]):
            rj_ = os.path.join(mu_dir_, f"own{k_}.json")
            ro_ = procgroup.run_group([mu_cc_, "-O1", "-std=gnu17", "-Irepo/tests/tracker-units/include",
                                       "-Icache/fx/src", "-DSCALE=3", "-c", "-x", "c", src_, "-o",
                                       os.path.join(mu_dir_, f"own{k_}.o"), "-fvcc-ast-record=" + rj_], 600,
                                      cwd=mu_cwd_, input=None, text=True, tmpdir=mu_tmp_, env=mu_clean_)
            mu_own_rc_.append((ro_.returncode, ro_.stdout + ro_.stderr))
            if ro_.returncode != 0:
                mu_docs_.append(None)
                continue
            with open(rj_, encoding="utf-8") as f:
                rjv_ = json.load(f)
            mu_docs_.append(rjv_["unit"]["document"])
            mu_sys_.append(rjv_["intakeInputs"]["systemFiles"])
        mu_lits_ = [tam_.lean_unstring(x_[len("  ast_document% "):]) for x_ in tam_.DOC_LINE.findall(mu_text_)]
        mu_union_ = sorted({h_ for l_ in mu_sys_ for h_ in l_ if not h_.startswith("<cfrontend-include>/")})
        check("theorem-ast: a row of several units (a driver of this repository including a fetched header, a record's"
              " two units, an include directory of each and a define) is written as one constant per unit in link"
              " order, each the document lean-cc records for that unit compiled on its own, and its check passes,"
              " with CPATH, C_INCLUDE_PATH and DEPENDENCIES_OUTPUT set (not seen by its compiles or its search-list"
              " probe: no dependency file written); its system headers are every unit's,"
              " each once, a frontend header (<cfrontend-include>/math.h) accepted and not listed"
              + "".join(f" [own compile {k_}: {rc_} {o_.strip()[:300]}]" for k_, (rc_, o_) in enumerate(mu_own_rc_)
                        if rc_ != 0)
              + ("" if mu_c_[0] == 0 else f" [{mu_w_[1].strip()[:300]} {mu_c_[1].strip()[:300]}]"),
              all(rc_ == 0 for rc_, _ in mu_own_rc_)
              and mu_w_[0] == 0 and mu_c_[0] == 0 and "PASS fx-units: TrackerTheorems/FxUnits/Program.lean is the 3 units"
              in mu_c_[1]
              and not os.path.exists(mu_deps_) and len(mu_sys_) == 3
              and "<cfrontend-include>/math.h" in mu_sys_[0] and len(mu_union_) > len(mu_sys_[0]) - 1
              and [p_ for _, p_ in tam_.listed_headers(mu_text_)] == mu_union_
              and any("stddef.h" in h_ for h_ in mu_union_) and any(h_.endswith("/math.h") for h_ in mu_union_)
              and [m_ for m_ in re.findall(r"^def (\w+) : LeanCFrontend.Ast.Program :=$", mu_text_, re.M)]
              == ["lib", "util", "driver"]
              and mu_lits_ == mu_docs_ and len(set(mu_docs_)) == 3
              and "cache/fx/src/lib.h" in mu_docs_[2] and "FROM_ENV" not in "".join(mu_docs_)
              and len(mu_w_reads_) == 3 and not any("envinc" in x_ for l_ in mu_w_reads_ for x_ in l_)
              and "repo/tests/tracker-units/include/cfg.h" in mu_w_reads_[2]
              and any(x_.endswith("stddef.h") for x_ in mu_w_reads_[2])
              and re.findall(r"^Source: [0-9a-f]{64}  (.*)$", mu_text_, re.M)
              == ["cache/fx/src/lib.c", "cache/fx/src/util.c", "repo/tests/tracker-units/driver.c"]
              and "    lean-cc -O1 -std=gnu17 -Irepo/tests/tracker-units/include -Icache/fx/src -DSCALE=3"
              " -c -x c repo/tests/tracker-units/driver.c" in mu_text_)
        # The row's defines, its order of units or its units changed: the
        # module is not the row's, a FAIL before anything is compiled; and
        # rewritten, the documents differ (another define, another unit).
        mu_neg_ = {"defs": mu_run_(["--check"], mu_prog_.replace('"-DSCALE=3"', '"-DSCALE=4"')),
                   "order": mu_run_(["--check"], mu_prog_.replace('["lib.c", "util.c"]', '["util.c", "lib.c"]')),
                   "missing": mu_run_(["--check"], mu_prog_.replace('["lib.c", "util.c"]', '["lib.c"]')),
                   "incs": mu_run_(["--check"], mu_prog_.replace('incs = ["."]\n', 'incs = [".", "."]\n'))}
        mu_nmiss_ = mu_neg_.pop("missing")
        mu_regen_ = mu_run_([], mu_prog_.replace('["lib.c", "util.c"]', '["util.c", "lib.c"]'))
        check("theorem-ast: a module of several units is refused, before any compile, for a row whose defines, order of"
              " units, units or include directories are not the ones it records, and says to move the stale module"
              " aside before regenerating it; so does a regeneration that will not overwrite it"
              + "".join(f" [{k_}: {rc_} {o_.strip()[:300]}]" for k_, (rc_, o_) in mu_neg_.items()
                        if not (rc_ == 1 and "is not the module of this row's units" in o_)),
              all(rc_ == 1 and "FAIL fx-units: TrackerTheorems/FxUnits/Program.lean is not the module of this row's"
                  " units (in link order)" in o_ and "move the stale module aside" in o_ for rc_, o_ in mu_neg_.values())
              and mu_regen_[0] == 2 and "not overwritten (if it is a stale module of this row, move it aside" in mu_regen_[1]
              and mu_nmiss_[0] == 1 and "has not exactly 2 document lines and 2 Document digests" in mu_nmiss_[1])
        # The row's input (#1534): the module lists it with its digest; a
        # module with another digest, without the line, or with another
        # input fails before any compile; a row that does not declare the
        # header its driver includes fails its compile (not written); a row
        # of one unit with inputs fails.
        with open(os.path.join(ROOT, "tests", "tracker-units", "include", "cfg.h"), "rb") as f:
            mu_cfg_sha_ = hashlib.sha256(f.read()).hexdigest()
        mu_in_line_ = f"Input: {mu_cfg_sha_}  repo/tests/tracker-units/include/cfg.h"
        mu_in_ = {}
        for k_, t_ in (("digest", mu_text_.replace(mu_in_line_, "Input: " + "0" * 64
                                                   + "  repo/tests/tracker-units/include/cfg.h")),
                       ("missing", mu_text_.replace("\n" + mu_in_line_, "")),
                       ("other", mu_text_.replace(mu_in_line_, f"Input: {mu_cfg_sha_}  repo/tests/tracker-units/driver.c"))):
            with open(mu_mod_, "w", encoding="utf-8") as f:
                f.write(t_)
            mu_in_[k_] = mu_run_(["--check"])
        with open(mu_mod_, "w", encoding="utf-8") as f:
            f.write(re.sub(r"\nRecord: .*", "", mu_text_))
        mu_pin_ = {"no-record-line": mu_run_(["--check"])}
        with open(mu_mod_, "w", encoding="utf-8") as f:
            f.write(mu_text_)
        # The record's pin changed in tests/MANIFEST (another checksum of
        # its files): the module is of another pin, a FAIL before any
        # compile; a change of the record's prose alone is not.
        with open(mu_man_, "w") as f:
            f.write("[fx]\nkind: tool\nselect: " + "3" * 64 + " src/lib.h\n")
        mu_pin_["pin"] = mu_run_(["--check"])
        with open(mu_man_, "w") as f:
            f.write("[fx]\nkind: tool\nnote: prose only\n")
        mu_pin_prose_ = mu_run_(["--check"])
        with open(mu_man_, "w") as f:
            f.write("[fx]\nkind: tool\n")
        mu_noin_prog_ = mu_prog_.replace('inputs = ["tests/tracker-units/include/cfg.h"]\n', "")
        mu_noin_ = mu_run_([], mu_noin_prog_)
        mu_noin_kept_ = open(mu_mod_, encoding="utf-8").read() == mu_text_
        mu_one_ = mu_run_(["--check"], '[[program]]\nname = "fx-units"\ntitle = "t"\nkind = "classic"\n'
                          'record = "repo"\nroot = "tests/tracker-units"\nsrcs = ["driver.c"]\n'
                          'inputs = ["tests/tracker-units/include/cfg.h"]\nlink = true\nrun = true\n')
        check("theorem-ast (#1534): a module of several units lists each input of its row with its digest; another"
              " digest, a missing line or another input fails before any compile; a row whose driver includes a"
              " header it does not declare fails, its module not rewritten; a row of one unit with inputs fails"
              + "".join(f" [{k_}: {rc_} {o_.strip()[:300]}]" for k_, (rc_, o_) in mu_in_.items()
                        if not (rc_ == 1 and "is not the module of this row's units" in o_))
              + "".join(f" [{k_}: {rc_} {o_.strip()[:300]}]" for k_, (rc_, o_) in mu_pin_.items()
                        if not (rc_ == 1 and "record pin" in o_ and "move the stale module aside" in o_))
              + ("" if mu_noin_[0] == 1 else f" [undeclared: {mu_noin_[0]} {mu_noin_[1].strip()[:300]}]")
              + ("" if mu_pin_prose_[0] == 0 else f" [prose: {mu_pin_prose_[0]} {mu_pin_prose_[1].strip()[:300]}]")
              + ("" if mu_one_[0] == 1 else f" [one unit: {mu_one_[0]} {mu_one_[1].strip()[:300]}]"),
              mu_in_line_ + "\n" in mu_text_ and mu_text_.count("\nInput: ") == 1
              and "\nRecord: " + theoremrows.record_pin("[fx]\nkind: tool\n", "fx") + "  fx\n" in mu_text_
              and mu_pin_prose_[0] == 0 and "PASS fx-units" in mu_pin_prose_[1]
              and all(rc_ == 1 and "FAIL fx-units: TrackerTheorems/FxUnits/Program.lean is not the module of this row's"
                      " units" in o_ for rc_, o_ in mu_in_.values())
              and mu_pin_["no-record-line"][0] == 1 and "records no record pin, not tests/MANIFEST's pin of the"
              " record fx" in mu_pin_["no-record-line"][1]
              and mu_pin_["pin"][0] == 1 and "records the record pin " in mu_pin_["pin"][1]
              and "not tests/MANIFEST's pin of the record fx" in mu_pin_["pin"][1]
              and mu_noin_[0] == 1 and "only the row's units and inputs" in mu_noin_[1]
              and "repo/tests/tracker-units/include/cfg.h" in mu_noin_[1] and mu_noin_kept_
              and mu_one_[0] == 1 and "FAIL fx-units: fx-units: a row of one unit with inputs is not supported"
              in mu_one_[1])
        # Two units' documents swapped (each with its digest): the module is
        # well formed and the row's, but not the units lean-cc compiles.
        mu_dl_ = tam_.DOC_LINE.findall(mu_text_)
        mu_ds_ = re.findall(r"^Document: [0-9a-f]{64}$", mu_text_, re.M)
        # (No module written: nothing to swap, and the check below fails.)
        mu_sw_ = mu_text_ if len(mu_dl_) >= 2 and len(mu_ds_) >= 2 else ""
        for a_, b_ in (((mu_dl_[0], "\0A"), (mu_dl_[1], mu_dl_[0]), ("\0A", mu_dl_[1]),
                        (mu_ds_[0], "\0B"), (mu_ds_[1], mu_ds_[0]), ("\0B", mu_ds_[1])) if mu_sw_ else ()):
            mu_sw_ = mu_sw_.replace(a_, b_, 1)
        with open(mu_mod_, "w", encoding="utf-8") as f:
            f.write(mu_sw_)
        mu_swc_ = mu_run_(["--check"])
        # A source of the record changed after the module was written: a FAIL.
        with open(mu_mod_, "w", encoding="utf-8") as f:
            f.write(mu_text_)
        with open(os.path.join(mu_rec_, "util.c"), "a") as f:
            f.write("/* changed */\n")
        mu_chg_ = mu_run_(["--check"])
        shutil.copy(os.path.join(ROOT, "tests", "tracker-units", "record", "util.c"), mu_rec_)
        # The record missing (another, empty, bench cache): a SKIP, and under
        # --gate a FAIL as a missing prerequisite; a record bench/fetch.sh
        # does not verify is a FAIL.
        mu_empty_ = os.path.join(mu_dir_, "empty-cache")
        os.makedirs(mu_empty_)
        mu_skip_ = mu_run_(["--check"], verify_=mu_saved_[3], cache_=mu_empty_)
        mu_gate_ = mu_run_(["--check", "--gate"], verify_=mu_saved_[3], cache_=mu_empty_)
        mu_unv_ = mu_run_(["--check"], verify_=lambda rec_: (False, "bench/fetch.sh --verify-only refuses it"))
        mu_again_ = mu_run_(["--check"])
        check("theorem-ast: a module of several units whose documents are swapped between two units, or whose record's"
              " source changed, fails; a record not in the bench cache is a SKIP, and under --gate a FAIL as a missing"
              " prerequisite; one that does not verify fails; restored, it passes",
              mu_swc_[0] == 1 and "is not the units lean-cc compiles now" in mu_swc_[1]
              and mu_chg_[0] == 1 and "records sources of the record fx that are not those of the bench cache"
              in mu_chg_[1]
              and mu_skip_[0] == 0 and "SKIP fx-units: the record fx is not in the bench cache" in mu_skip_[1]
              and mu_gate_[0] == 1 and "FAIL fx-units: a missing prerequisite: the record fx is not in the bench"
              in mu_gate_[1]
              and mu_unv_[0] == 1 and "FAIL fx-units: bench/fetch.sh --verify-only refuses it" in mu_unv_[1]
              and mu_again_[0] == 0 and "PASS fx-units" in mu_again_[1])
        # A refresh of the record between its verification and the units'
        # compiles (a header changed after the first compile): the record is
        # verified again after the compiles, and the check fails.
        mu_lib_h_ = os.path.join(mu_rec_, "lib.h")
        mu_lib_sha_ = hashlib.sha256(open(mu_lib_h_, "rb").read()).hexdigest()
        mu_vcalls_ = []

        def mu_vref_(rec_):
            mu_vcalls_.append(rec_)
            same_ = hashlib.sha256(open(mu_lib_h_, "rb").read()).hexdigest() == mu_lib_sha_
            return None if same_ else (False, "bench/fetch.sh --verify-only refuses the record fx")
        mu_ro_saved_ = tam_.record_of

        def mu_ro_refresh_(*a_, **kw_):
            out_ = mu_ro_saved_(*a_, **kw_)
            with open(mu_lib_h_, "a") as f:
                f.write("/* refreshed */\n")
            return out_
        tam_.record_of = mu_ro_refresh_
        try:
            mu_refresh_ = mu_run_(["--check"], verify_=mu_vref_)
        finally:
            tam_.record_of = mu_ro_saved_
            shutil.copy(os.path.join(ROOT, "tests", "tracker-units", "record", "lib.h"), mu_rec_)
        # Reads the row may not depend on, reported by real compiles through
        # --check (a module of the row otherwise, its documents empty): an
        # absolute include of a host file outside the system directories
        # (HDR, a define of the row), and a header of the record that is a
        # symbolic link to such a file.
        mu_host_ = os.path.join(mu_dir_, "host")
        os.makedirs(mu_host_)
        with open(os.path.join(mu_host_, "sdk.h"), "w") as f:
            f.write("#define SDK 1\n")
        os.symlink(os.path.join(mu_host_, "sdk.h"), os.path.join(mu_rec_, "link.h"))

        def mu_hdr_(hdr_, env_=None):
            prog_ = mu_prog_.replace('defs = ["-DSCALE=3"]', "defs = " + json.dumps(["-DSCALE=3", f"-DHDR={hdr_}"]))
            rr_ = theoremrows.units_recipe("fx-units", tomlsubset.loads(prog_)["program"][0])
            text_ = tam_.units_module_text(dict(program="fx-units", namespace="TrackerTheorems.FxUnits", recipe=rr_),
                                           [""] * 3, tam_.listed_headers(mu_text_) or [],
                                           re.findall(r"^Source: ([0-9a-f]{64})  ", mu_text_, re.M)
                                           or ["0" * 64] * 3, tam_.input_shas(rr_),
                                           theoremrows.record_pin(open(mu_man_, encoding="utf-8").read(), "fx"))
            with open(mu_mod_, "w", encoding="utf-8") as f:
                f.write(text_)
            try:
                return mu_run_(["--check"], prog_, env_=env_)
            finally:
                with open(mu_mod_, "w", encoding="utf-8") as f:
                    f.write(mu_text_)
        mu_hdr_abs_ = mu_hdr_(json.dumps(os.path.join(mu_host_, "sdk.h")))
        mu_hdr_link_ = mu_hdr_('"link.h"')
        # A header of a bundled name left in the caller's frontend cache
        # (XDG_CACHE_HOME/cfrontend/include-...), included by its absolute
        # name: no file of the replay's private frontend cache, so refused.
        mu_xdg_ = os.path.join(mu_dir_, "xdg")
        mu_stray_ = os.path.join(mu_xdg_, "cfrontend", "include-0.0.0-0000000000000000", "math.h")
        os.makedirs(os.path.dirname(mu_stray_))
        with open(mu_stray_, "w") as f:
            f.write("#define STRAY 1\n")
        mu_hdr_stray_ = mu_hdr_(json.dumps(mu_stray_), env_={"XDG_CACHE_HOME": mu_xdg_})
        # An alias, outside the system directories, of a real system header
        # (an absolute link to it): its spelling is under no system root.
        mu_sd0_ = tam_.host_system_dirs(mu_dir_)
        mu_real_hdr_ = next((os.path.join(d_, "stdio.h") for d_ in mu_sd0_
                             if os.path.isfile(os.path.join(d_, "stdio.h"))), None)
        mu_alias_ = os.path.join(mu_host_, "stdio.h")
        os.symlink(mu_real_hdr_ or "/usr/include/stdio.h", mu_alias_)
        mu_hdr_alias_ = mu_hdr_(json.dumps(mu_alias_))
        # A caller's relative XDG_CACHE_HOME: the compiles have their own.
        mu_relxdg_ = mu_run_(["--check"], env_={"XDG_CACHE_HOME": "rel-xdg"})
        os.unlink(os.path.join(mu_rec_, "link.h"))
        # verify_record itself: bench/fetch.sh --verify-only of the named
        # record, of any kind, against this checkout's tests/MANIFEST
        # whatever BENCH_MANIFEST says (its subprocess stubbed); a record
        # tests/MANIFEST does not name, or an entry that is a file or a
        # dangling link, is a FAIL, not a missing record's SKIP.
        mu_vsub_ = []
        mu_sp_saved_ = (tam_.subprocess, childenv.subprocess)
        mu_marker_ = [True]

        def mu_stub_run_(argv_, **kw_):
            mu_vsub_.append((argv_, kw_.get("env") or {}, kw_.get("cwd")))
            out_ = ("[fx]\n  ok: 0 fetched, 0 unpacked trees and 0 selected files verified\n"
                    "fetch.sh: all checksums verified\n") if mu_marker_[0] and argv_[0] == "bash" else ""
            return subprocess.CompletedProcess(argv_, 0, out_ if kw_.get("text") else out_.encode(),
                                               "" if kw_.get("text") else b"")

        def mu_stub_(run_):
            tam_.subprocess = childenv.subprocess = types.SimpleNamespace(
                PIPE=subprocess.PIPE, STDOUT=subprocess.STDOUT, DEVNULL=subprocess.DEVNULL, run=run_)
        mu_stub_(mu_stub_run_)
        mu_bad_cache_ = os.path.join(mu_dir_, "bad-cache")
        os.makedirs(mu_bad_cache_)
        with open(os.path.join(mu_bad_cache_, "fx"), "w") as f:
            f.write("not a directory\n")
        mu_dang_cache_ = os.path.join(mu_dir_, "dangling-cache")
        os.makedirs(mu_dang_cache_)
        os.symlink(os.path.join(mu_dir_, "no-such"), os.path.join(mu_dang_cache_, "fx"))
        os.environ["BENCH_MANIFEST"] = os.path.join(mu_dir_, "other-MANIFEST")
        os.environ["BENCH_CACHE"] = mu_cache_
        # Variables of the caller's no child may see: a shell's, an
        # archiver's, GCC's, and one in no list at all.
        os.environ.update(BASH_ENV=os.path.join(mu_dir_, "bashrc"), ENV=os.path.join(mu_dir_, "shrc"),
                          TAR_OPTIONS="--keep-old-files", UNZIP="-a", ZIPINFO="-T", CPATH=mu_envinc_,
                          DEPENDENCIES_OUTPUT=mu_deps_, FOO_TEST="1")
        tam_.MANIFEST = mu_man_
        mu_ro_seen_ = []
        try:
            mu_v_ok_ = mu_saved_[3]("fx")
            # The search-list probe and lean-cc: environments built from
            # nothing (the probe gcc's, from the compile directory).
            try:
                tam_.host_system_dirs(mu_cwd_)
            except RuntimeError:
                pass
            try:
                tam_.record_of(mu_cc_, ["-c", "x.c"], "x.c", mu_cwd_, mu_dir_, xdg=mu_xdg_)
            except (RuntimeError, OSError):
                pass
            mu_ro_seen_ = mu_vsub_[1:]
            del mu_vsub_[1:]
            # fetch.sh exiting 0 without its success output: a FAIL.
            mu_marker_[0] = False
            mu_v_nomark_ = mu_saved_[3]("fx")
            del mu_vsub_[1:]
            mu_marker_[0] = True
            mu_v_unknown_ = mu_saved_[3]("glbic-libm")
            os.environ["BENCH_CACHE"] = mu_bad_cache_
            mu_v_file_ = mu_saved_[3]("fx")
            os.environ["BENCH_CACHE"] = mu_dang_cache_
            mu_v_dang_ = mu_saved_[3]("fx")
            # bash or gcc that cannot be started: the row's FAIL (a verdict,
            # a RuntimeError), not an exception out of the command.
            os.environ["BENCH_CACHE"] = mu_cache_

            def mu_nolaunch_(argv_, **kw_):
                raise FileNotFoundError(2, "No such file or directory", argv_[0])
            mu_stub_(mu_nolaunch_)
            mu_v_launch_ = mu_saved_[3]("fx")
            try:
                tam_.host_system_dirs(mu_cwd_)
                mu_probe_launch_ = None
            except RuntimeError as e:
                mu_probe_launch_ = str(e)
        finally:
            tam_.subprocess, childenv.subprocess = mu_sp_saved_
            tam_.MANIFEST = mu_saved_[4]
            mu_restore_env_()
        # The real bench/fetch.sh: a record it verifies (an empty one) is
        # accepted by its success output; one it refuses (a stray file) is
        # refused though SHELLOPTS=noexec is the caller's, which makes a
        # bash that inherits it run nothing and exit 0.
        mu_vc_ = os.path.join(mu_dir_, "vcache")
        os.makedirs(os.path.join(mu_vc_, "fx2"))
        mu_vman_ = os.path.join(mu_dir_, "vMANIFEST")
        with open(mu_vman_, "w") as f:
            f.write("[fx2]\nkind: tool\n")
        tam_.MANIFEST = mu_vman_
        os.environ.update(BENCH_CACHE=mu_vc_, TMPDIR=mu_tmp_)
        try:
            mu_real_ok_ = mu_saved_[3]("fx2")
            with open(os.path.join(mu_vc_, "fx2", "stray"), "w") as f:
                f.write("x\n")
            mu_noexec_bash_ = subprocess.run(["bash", childenv.FETCH, "--verify-only", "--", "fx2"],
                                             env=dict(os.environ, SHELLOPTS="noexec", BENCH_MANIFEST=mu_vman_),
                                             capture_output=True, text=True)
            os.environ["SHELLOPTS"] = "noexec"
            mu_noexec_ = mu_saved_[3]("fx2")
        finally:
            tam_.MANIFEST = mu_saved_[4]
            mu_restore_env_()
        # collect.py's two verifications (before and after the builds) run
        # fetch.sh as theorem-ast.py does (childenv.verify_records): an
        # environment built from nothing, and exit 0 without the success
        # output is a failure (the collection refused, or published as not
        # checked).
        mu_cpt_ = os.path.join(mu_dir_, "collect-programs.toml")
        with open(mu_cpt_, "w") as f:
            f.write(mu_prog_)
        mu_csub_ = []

        def mu_collect_(marks_, cwd_=None, manifest_=mu_man_, tmp_=mu_tmp_):
            def run_(argv_, **kw_):
                mu_csub_.append((argv_, kw_.get("env") or {}))
                out_ = ("[fx]\n  ok: 0 fetched, 0 unpacked trees and 0 selected files verified\n"
                        "fetch.sh: all checksums verified\n") if (marks_.pop(0) if marks_ else True) else ""
                return subprocess.CompletedProcess(argv_, 0, out_, "")
            out_ = os.path.join(mu_dir_, "collect-out.json")
            if os.path.exists(out_):
                os.remove(out_)
            saved_ = childenv.subprocess
            childenv.subprocess = types.SimpleNamespace(PIPE=subprocess.PIPE, STDOUT=subprocess.STDOUT, run=run_)
            os.environ.update(BENCH_CACHE=mu_cache_, BENCH_MANIFEST=manifest_, TMPDIR=tmp_, FOO_TEST="1",
                              SHELLOPTS="noexec")
            buf_ = io.StringIO()
            here_ = os.getcwd()
            try:
                if cwd_:
                    os.chdir(cwd_)
                with contextlib.redirect_stdout(buf_), contextlib.redirect_stderr(buf_):
                    try:
                        rc_ = collect.main(["--lean-cc", mu_cc_, "--clang", "none", "--levels=-O1", "--programs",
                                            mu_cpt_, "--only", "fx-units", "--out", out_])
                    except SystemExit as e:
                        rc_ = ("exit", e.code)
                    except Exception as e:  # (a crash is this case's failure, not the harness's)
                        rc_ = ("crash", repr(e))
            finally:
                os.chdir(here_)
                childenv.subprocess = saved_
                mu_restore_env_()
            checked_, sha_ = None, None
            if os.path.exists(out_):
                with open(out_, encoding="utf-8") as f:
                    j_ = json.load(f)
                checked_, sha_ = j_.get("inputs_checked"), (j_.get("inputs") or {}).get("manifest_sha256")
            return rc_, checked_, buf_.getvalue(), sha_
        mu_col_none_ = mu_collect_([False])
        mu_col_late_ = mu_collect_([True, False])
        mu_col_ok_ = mu_collect_([True, True])
        mu_csub_first_ = list(mu_csub_)
        # From another working directory: a relative BENCH_MANIFEST is the
        # caller's, resolved there once (the one parsed, fingerprinted and
        # verified), and an absent one stays absent (not the checkout's
        # tests/MANIFEST, which the same spelling names from its root).
        # TMPDIR through a link and then "..": resolved in the kernel's
        # order; one that does not exist is refused before any build.
        mu_sub_ = os.path.join(mu_dir_, "sub")
        os.makedirs(os.path.join(mu_dir_, "deep", "tree"))
        os.makedirs(os.path.join(mu_dir_, "deep", "tmpx"))
        os.makedirs(mu_sub_)
        os.symlink(os.path.join(mu_dir_, "deep", "tree"), os.path.join(mu_sub_, "lnk"))
        del mu_csub_[:]
        mu_col_rel_ = mu_collect_([True, True], cwd_=mu_sub_, manifest_=os.path.join("..", "MANIFEST"),
                                  tmp_=os.path.join(mu_sub_, "lnk", "..", "tmpx"))
        mu_col_rel_sub_ = list(mu_csub_)
        del mu_csub_[:]
        mu_col_abs_ = mu_collect_([True, True], cwd_=mu_sub_, manifest_=os.path.join("tests", "MANIFEST"))
        mu_col_abs_sub_ = list(mu_csub_)
        mu_col_badtmp_ = mu_collect_([True, True], tmp_=os.path.join(mu_dir_, "no-such-tmp"))
        with open(mu_man_, "rb") as f:
            mu_man_sha_ = hashlib.sha256(f.read()).hexdigest()
        check("collect: a relative BENCH_MANIFEST is resolved once in the caller's working directory, and that file is"
              " the one fingerprinted and given to both verifications; an absent one stays absent there; TMPDIR is"
              " resolved in the kernel's order (a link, then '..'), and one that cannot be traversed is refused"
              + "".join(f" [{n_}: {v_[0]} {v_[1]} {v_[3]} {v_[2].strip()[-200:]}]" for n_, v_ in
                        (("rel", mu_col_rel_), ("abs", mu_col_abs_), ("badtmp", mu_col_badtmp_))),
              mu_col_rel_[0] == 0 and mu_col_rel_[3] == mu_man_sha_ and len(mu_col_rel_sub_) == 2
              and all(e_.get("BENCH_MANIFEST") == os.path.realpath(mu_man_)
                      and e_.get("TMPDIR") == os.path.realpath(os.path.join(mu_dir_, "deep", "tmpx"))
                      for _, e_ in mu_col_rel_sub_)
              and mu_col_abs_[3] is None and len(mu_col_abs_sub_) >= 1
              and all(e_.get("BENCH_MANIFEST") == os.path.join(mu_sub_, "tests", "MANIFEST") for _, e_ in mu_col_abs_sub_)
              and mu_col_badtmp_[0] == ("exit", 2) and "TMPDIR" in mu_col_badtmp_[2])
        # The verifier's success output is read from its standard output: a
        # tool's warning on standard error does not refuse it, and the
        # success lines on standard error alone do not count.
        mu_ok_lines_ = ("[fx]\n  ok: 0 fetched, 0 unpacked trees and 0 selected files verified\n"
                        "fetch.sh: all checksums verified\n")
        mu_se_saved_ = childenv.subprocess
        try:
            childenv.subprocess = types.SimpleNamespace(
                PIPE=subprocess.PIPE, STDOUT=subprocess.STDOUT,
                run=lambda argv_, **kw_: subprocess.CompletedProcess(argv_, 0, mu_ok_lines_, "tar: a warning\n"))
            mu_warn_ = childenv.verify_records(["fx"])
            childenv.subprocess = types.SimpleNamespace(
                PIPE=subprocess.PIPE, STDOUT=subprocess.STDOUT,
                run=lambda argv_, **kw_: subprocess.CompletedProcess(argv_, 0, "", mu_ok_lines_))
            mu_erronly_ = childenv.verify_records(["fx"])
        finally:
            childenv.subprocess = mu_se_saved_
        check("childenv: fetch.sh's success lines on standard output with a warning on standard error are accepted"
              " (the warning kept for the diagnostic); on standard error only, refused"
              + f" [{mu_warn_} {mu_erronly_}]",
              mu_warn_[0] is True and "tar: a warning" in mu_warn_[1] and mu_erronly_[0] is False)
        check("collect: its verifications run bench/fetch.sh --verify-only on the rows' records in an environment built"
              " from nothing; exit 0 without the success output refuses the collection before the builds, and after"
              " them publishes the inputs as not checked; with it, they are checked"
              + "".join(f" [{n_}: {v_[0]} {v_[1]} {v_[2].strip()[-300:]}]" for n_, v_ in
                        (("none", mu_col_none_), ("late", mu_col_late_), ("ok", mu_col_ok_)))
              + f" [{len(mu_csub_first_)} {[sorted(e_) for _, e_ in mu_csub_first_][:1]}]",
              mu_col_none_[0] == 1 and mu_col_none_[1] is None and "do not verify" in mu_col_none_[2]
              and mu_col_late_[0] == 0 and mu_col_late_[1] is False
              and mu_col_ok_[0] == 0 and mu_col_ok_[1] is True
              and len(mu_csub_first_) == 5
              and all(a_[-2:] == ["--", "fx"] and a_[0] == "bash" for a_, _ in mu_csub_first_)
              and all(set(e_) == mu_base_keys_ | {"BENCH_CACHE", "BENCH_MANIFEST", "TMPDIR"}
                      for _, e_ in mu_csub_first_))
        mu_file_chk_ = mu_run_(["--check"], verify_=mu_saved_[3], cache_=mu_bad_cache_)
        # A row of several units the recipe refuses (libraries) is that row's
        # FAIL (exit status 1), not a refusal of the whole table (2).
        mu_libs_ = mu_run_(["--check"], mu_prog_ + 'libs = ["-lm"]\n')
        # A relative TMPDIR: resolved once, so lean-cc, run from the scratch
        # directory, still names its outputs.
        mu_rel_ = mu_run_(["--check"], tmp_=os.path.relpath(mu_tmp_))
        check("theorem-ast: a row of several units is a FAIL when its record changes between its verification and"
              " its compiles; when a unit reads a host file outside the system directories (an absolute include) or"
              " through a link of its record to one, a header left in the caller's frontend cache, or an alias of a"
              " system header outside the system directories; a relative XDG_CACHE_HOME passes; the probe, lean-cc and"
              " bench/fetch.sh each get an environment built from nothing (no BASH_ENV, ENV, SHELLOPTS, TAR_OPTIONS,"
              " UNZIP, ZIPINFO, CPATH, DEPENDENCIES_OUTPUT or FOO_TEST of the caller's); fetch.sh exiting 0 without"
              " its success output is a FAIL, the real fetch.sh's success output is accepted, and a caller's"
              " SHELLOPTS=noexec does not make a refused record pass; verify_record runs bench/fetch.sh --verify-only on the named"
              " record of any kind against this checkout's tests/MANIFEST, and refuses (not as missing) a record it"
              " does not name and a cache entry that is a file or a dangling link; a row the recipe refuses fails"
              " alone; a relative TMPDIR works"
              + "".join(f" [{n_}: {v_[0]} {v_[1].strip()[:300]}]" for n_, v_ in
                        (("refresh", mu_refresh_), ("abs", mu_hdr_abs_), ("link", mu_hdr_link_),
                         ("stray", mu_hdr_stray_), ("alias", mu_hdr_alias_), ("relxdg", mu_relxdg_),
                         ("file", mu_file_chk_), ("libs", mu_libs_), ("rel", mu_rel_)))
              + f" [envs: {[sorted(e_) for _, e_, _ in mu_vsub_[:1] + mu_ro_seen_]}; real: {mu_real_ok_};"
                f" noexec: {mu_noexec_bash_.returncode} {mu_noexec_bash_.stdout[:100]!r} {mu_noexec_}; nomark:"
                f" {mu_v_nomark_}]",
              mu_refresh_[0] == 1 and "no longer verifies after the units' compiles" in mu_refresh_[1]
              and len(mu_vcalls_) == 2
              and all(v_[0] == 1 and "a unit may read only files of this repository" in v_[1]
                      for v_ in (mu_hdr_abs_, mu_hdr_link_, mu_hdr_stray_, mu_hdr_alias_))
              and os.path.join(mu_host_, "sdk.h") in mu_hdr_abs_[1] and "cache/fx/src/link.h" in mu_hdr_link_[1]
              and mu_stray_ in mu_hdr_stray_[1] and mu_alias_ in mu_hdr_alias_[1] and mu_real_hdr_ is not None
              and mu_relxdg_[0] == 0 and "PASS fx-units" in mu_relxdg_[1]
              and mu_v_ok_ is None and len(mu_vsub_) == 1
              and mu_vsub_[0][0][-3:] == ["--verify-only", "--", "fx"]
              and not any(a_.startswith("--kind") for a_ in mu_vsub_[0][0])
              and mu_vsub_[0][1].get("BENCH_MANIFEST") == mu_man_
              and os.path.isabs(mu_vsub_[0][1].get("TMPDIR", ""))
              and mu_vsub_[0][1].get("BENCH_CACHE") == os.path.realpath(mu_cache_)
              and len(mu_ro_seen_) == 2
              and set(mu_vsub_[0][1]) == mu_base_keys_ | {"BENCH_CACHE", "BENCH_MANIFEST", "TMPDIR"}
              and set(mu_ro_seen_[0][1]) == mu_base_keys_ | {"TMPDIR"}
              and set(mu_ro_seen_[1][1]) == mu_base_keys_ | {"TMPDIR", "XDG_CACHE_HOME"}
              and all(e_.get("PATH") == os.environ.get("PATH") and e_.get("LC_ALL") == "C"
                      and os.path.isabs(e_.get("TMPDIR", "")) for _, e_, _ in mu_vsub_[:1] + mu_ro_seen_)
              and mu_v_nomark_ is not None and mu_v_nomark_[0] is False and "does not say it verified" in mu_v_nomark_[1]
              and mu_real_ok_ is None
              and mu_noexec_bash_.returncode == 0 and mu_noexec_bash_.stdout == ""
              and mu_noexec_ is not None and mu_noexec_[0] is False
              and [a_[0] for a_, _, _ in mu_ro_seen_] == ["gcc", mu_cc_]
              and [c_ for _, _, c_ in mu_ro_seen_] == [mu_cwd_, mu_cwd_]
              and mu_ro_seen_[0][1].get("LC_ALL") == "C" and mu_ro_seen_[1][1].get("XDG_CACHE_HOME") == mu_xdg_
              and mu_v_launch_ is not None and mu_v_launch_[0] is False and "cannot be run" in mu_v_launch_[1]
              and mu_probe_launch_ is not None and "cannot be read" in mu_probe_launch_
              and mu_v_unknown_ is not None and mu_v_unknown_[0] is False and "not one tests/MANIFEST names"
              in mu_v_unknown_[1]
              and all(v_ is not None and v_[0] is False and "is not a real directory" in v_[1]
                      for v_ in (mu_v_file_, mu_v_dang_))
              and mu_file_chk_[0] == 1 and "FAIL fx-units: the record fx's entry" in mu_file_chk_[1]
              and mu_libs_[0] == 1 and "FAIL fx-units: fx-units: a row of several units has no libs" in mu_libs_[1]
              and mu_rel_[0] == 0 and "PASS fx-units" in mu_rel_[1])
        # Reads: a unit may read its row's record's files, not another
        # record's (nor, for a row of this repository's files, any); a
        # record whose preprocessor arguments are not the row's is refused.
        mu_rr_ = theoremrows.units_recipe("fx-units", dict(record="fx", root="fx/src", srcs=["lib.c", "util.c"],
                                                         incs=["."], inputs=["tests/tracker-units/include/cfg.h"]))
        mu_repo_rr_ = theoremrows.units_recipe("r", dict(record="repo", root="tests", srcs=["a.c", "b.c"]))
        os.environ["BENCH_CACHE"] = mu_cache_
        try:
            with open(os.path.join(mu_cache_, "other", "x.h"), "w") as f:
                f.write("#define X 1\n")
            mu_sd_ = tam_.host_system_dirs(mu_cwd_)
            mu_stdio_ = next((os.path.join(d_, "stdio.h") for d_ in mu_sd_
                              if os.path.isfile(os.path.join(d_, "stdio.h"))), "/usr/include/stdio.h")
            mu_stdio_dir_ = os.path.dirname(mu_stdio_)
            # A private frontend cache: its header directory's bundled
            # headers, and files that are not (another name, another
            # directory, a level deeper).
            mu_fe_ = os.path.join(mu_dir_, "fe", "cfrontend")
            mu_fe_inc_ = os.path.join(mu_fe_, "include-0.1.0-0123456789abcdef")
            for n_ in ("math.h", "notes.h", os.path.join("sub", "math.h")):
                os.makedirs(os.path.dirname(os.path.join(mu_fe_inc_, n_)), exist_ok=True)
                with open(os.path.join(mu_fe_inc_, n_), "w") as f:
                    f.write("\n")
            os.makedirs(os.path.join(mu_fe_, "other"))
            with open(os.path.join(mu_fe_, "other", "math.h"), "w") as f:
                f.write("\n")
            # A link to the system directory (a root as the host may list
            # it), and one outside the list (an alias).
            mu_sysln_ = os.path.join(mu_dir_, "sysln")
            os.symlink(mu_stdio_dir_, mu_sysln_)

            def mu_ok_(reads_, sd_=mu_sd_, rr_=mu_rr_, lookups_=()):
                return tam_.units_reads_ok(rr_, {"source": {"reads": reads_, "lookups": list(lookups_)}}, mu_cwd_,
                                           sd_, mu_fe_)
            mu_rd_ = [mu_ok_(rd_) for rd_ in
                      (["cache/fx/src/lib.h", mu_stdio_, "repo/tests/tracker-units/include/cfg.h",
                        os.path.join(mu_fe_inc_, "math.h")],
                       ["cache/other/x.h"], ["cache/fx/src/../../other/x.h"],
                       [os.path.join(mu_cache_, "fx", "src", "lib.h")], [os.path.join(ROOT, "tests", "run.sh")],
                       [os.path.join(mu_dir_, "host", "sdk.h")], ["other/x.h"],
                       [os.path.join(mu_fe_inc_, "notes.h")], [os.path.join(mu_fe_inc_, "sub", "math.h")],
                       [os.path.join(mu_fe_, "other", "math.h")], [os.path.join(mu_sysln_, "stdio.h")],
                       [os.path.join(mu_stdio_dir_, "..", os.path.basename(mu_stdio_dir_), "stdio.h")])]
            mu_rd_.append(mu_ok_(["cache/fx/src/lib.h"], rr_=mu_repo_rr_))
            # Roots that overlap the repository or a bench cache, or are links
            # into them: their files are still refused (each guard alone).
            mu_rd_ += [mu_ok_([os.path.join(ROOT, "tests", "run.sh")], sd_=[ROOT]),
                       mu_ok_([os.path.join(mu_cache_, "fx", "src", "lib.h")], sd_=[mu_cache_]),
                       mu_ok_([os.path.join(mu_cache_, "fx", "src", "lib.h")], sd_=["/"]),
                       mu_ok_([os.path.join(mu_cwd_, "repo", "tests", "run.sh")], sd_=[mu_cwd_]),
                       mu_ok_([os.path.join(mu_cwd_, "cache", "fx", "src", "lib.h")], sd_=[os.path.join(mu_cwd_, "cache")])]
            # Accepted: a root listed through a link, and overlapping roots.
            mu_rd_ok_ = [mu_ok_([os.path.join(mu_sysln_, "stdio.h")], sd_=[mu_sysln_]),
                         mu_ok_([mu_stdio_], sd_=["/", mu_stdio_dir_, mu_stdio_dir_ + "/"])]
            # The lookups of __has_include, __has_include_next and
            # __has_embed (source.lookups, #1482): a found file is held to
            # a read's rule; an absent lookup is accepted; a record without
            # a well-formed lookup list is refused.

            def mu_lk_(found_, op_="__has_include", name_="x.h"):
                return {"op": op_, "name": name_, "quoted": True, "dir": None, "start": 0, "found": found_}
            mu_lk_bad_ = [mu_ok_([], lookups_=[mu_lk_("cache/other/x.h")]),
                          mu_ok_([], lookups_=[mu_lk_(os.path.join(mu_dir_, "host", "sdk.h"), op_="__has_embed")]),
                          mu_ok_([], lookups_=[mu_lk_(os.path.join(ROOT, "tests", "run.sh"), op_="__has_include_next")]),
                          mu_ok_([], lookups_=[mu_lk_("other/x.h")]),
                          mu_ok_([], rr_=mu_repo_rr_, lookups_=[mu_lk_("cache/fx/src/lib.h")]),
                          # A NUL in a path: refused, before any filesystem call raises on it.
                          mu_ok_([], lookups_=[mu_lk_("repo/a\0b.h")])]
            # The accepted list in the canonical order (sorted by compact
            # JSON text, as lean-cc writes it).
            mu_lk_ok_list_ = sorted([
                mu_lk_(None), mu_lk_(None, op_="__has_embed", name_="absent.bin"),
                mu_lk_("cache/fx/src/lib.h"), mu_lk_(mu_stdio_, op_="__has_include_next", name_="stdio.h"),
                mu_lk_("repo/tests/tracker-units/include/cfg.h", op_="__has_embed", name_="cfg.h")],
                key=tam_.lookup_text)
            mu_lk_ok_ = mu_ok_(["cache/fx/src/lib.h"], lookups_=mu_lk_ok_list_)
            # A row of this repository's files names no cache/... allowance.
            mu_lk_repo_rd_ = mu_ok_(["cache/fx/src/lib.h"], rr_=mu_repo_rr_)
            # A file of this repository a unit reads, or a lookup finds, is
            # one of the row's units or inputs (#1534): an undeclared header
            # is refused, by a read or a lookup, by any spelling of it; a
            # declared input, or a unit of the repository, is accepted.
            mu_nodecl_rr_ = dict(mu_rr_, inputs=[])
            mu_unit_rr_ = theoremrows.units_recipe("r", dict(record="fx", root="fx/src", srcs=["lib.c"],
                                                             repo_srcs=["tests/tracker-units/driver.c"]))
            mu_undecl_ = [mu_ok_(["repo/tests/tracker-units/include/cfg.h"], rr_=mu_nodecl_rr_),
                          mu_ok_(["repo/tests/tracker-units/include/../include/cfg.h"], rr_=mu_nodecl_rr_),
                          mu_ok_([], rr_=mu_nodecl_rr_,
                                 lookups_=[mu_lk_("repo/tests/tracker-units/include/cfg.h", name_="cfg.h")]),
                          mu_ok_(["repo/tests/tracker-units/driver.c"], rr_=mu_nodecl_rr_),
                          mu_ok_(["repo/tests/tracker-units/include/cfg.h"], rr_=mu_unit_rr_)]
            mu_decl_ = [mu_ok_(["repo/tests/tracker-units/include/cfg.h"]),
                        mu_ok_(["repo/tests/tracker-units/./include/cfg.h"]),
                        mu_ok_(["repo/tests/tracker-units/driver.c"], rr_=mu_unit_rr_),
                        mu_ok_([], lookups_=[mu_lk_("repo/tests/tracker-units/include/cfg.h", name_="cfg.h")])]
            check("theorem-ast (#1534): a unit of several may read, of this repository's files, only its row's units"
                  " and inputs: an undeclared header, by a read, another spelling or a lookup, is refused, and a"
                  " declared input or repository unit accepted"
                  + "".join(f" [undeclared {k_}: accepted]" for k_, x_ in enumerate(mu_undecl_) if x_ is None)
                  + "".join(f" [declared {k_}: {x_}]" for k_, x_ in enumerate(mu_decl_) if x_ is not None),
                  all(x_ is not None and "only the row's units and inputs" in x_ for x_ in mu_undecl_)
                  and mu_decl_ == [None] * 4)
            mu_lk_raise_ = []
            for src_ in ({"reads": []}, {"reads": [], "lookups": None},
                         {"reads": [], "lookups": [dict(mu_lk_(None), answer=0)]},
                         {"reads": [], "lookups": [mu_lk_(None, op_="#embed")]},
                         {"reads": [], "lookups": list(reversed(mu_lk_ok_list_))},
                         {"reads": [], "lookups": [mu_lk_(None), mu_lk_(None)]}):
                try:
                    tam_.units_reads_ok(mu_rr_, {"source": src_}, mu_cwd_, mu_sd_, mu_fe_)
                    mu_lk_raise_.append(None)
                except RuntimeError as e:
                    mu_lk_raise_.append(str(e))
            # Through the replay of the row's units: the first unit's record
            # is clean, the second's lookup found a refused file; the row
            # fails, named by the second unit.
            saved_ro_ = tam_.record_of
            mu_want_ = ["-I" + tam_.spelled(b_, i_) for b_, i_ in mu_rr_["incs"]] + ["-DSCALE=3"]
            mu_calls_ = []

            def mu_lk_ro_(*a_, **kw_):
                mu_calls_.append(1)
                lk_l_ = [] if len(mu_calls_) == 1 else [mu_lk_("cache/other/x.h", op_="__has_embed")]
                return {"unit": {"document": "d"}, "intakeInputs": {"kind": "system-files", "systemFiles": []},
                        "source": {"reads": [], "cppArgs": mu_want_, "lookups": lk_l_}}
            tam_.record_of = mu_lk_ro_
            mu_second_ = mu_rr_["units"][1][0]
            try:
                tam_.elaborate_units(dict(recipe=dict(mu_rr_, defs=["-DSCALE=3"])), mu_cc_)
                mu_lk_units_ = None
            except RuntimeError as e:
                mu_lk_units_ = str(e)
            finally:
                tam_.record_of = saved_ro_
            saved_ro_ = tam_.record_of
            tam_.record_of = lambda *a_, **kw_: {"unit": {"document": "d"}, "intakeInputs": {"kind": "system-files",
                                                                                     "systemFiles": []},
                                          "source": {"reads": [], "cppArgs": ["-Icache/fx/src"]}}
            try:
                tam_.elaborate_units(dict(recipe=dict(mu_rr_, defs=["-DSCALE=3"])), mu_cc_)
                mu_cpp_ = None
            except RuntimeError as e:
                mu_cpp_ = str(e)
            finally:
                tam_.record_of = saved_ro_
        finally:
            mu_restore_env_()
        check("theorem-ast: a unit of several may read its row's record's files, a system header, a bundled header of"
              " its private frontend cache and this repository's; another record's file (by any spelling), its own"
              " record's or the repository's by an absolute spelling (also under a root that overlaps them or links"
              " to them), a host file outside the system directories, a system header by an alias or a '..' spelling,"
              " a file of the frontend cache that is not a bundled header in its header directory and a name under"
              " neither repo/ nor cache/ are refused, and so is any fetched file for a row of this repository's"
              " files; a root listed through a link and overlapping roots are accepted; a record whose preprocessor"
              " arguments are not the row's is refused"
              + "".join(f" [{k_}: {x_}]" for k_, x_ in enumerate(mu_rd_) if (x_ is None) != (k_ == 0))
              + "".join(f" [ok {k_}: {x_}]" for k_, x_ in enumerate(mu_rd_ok_) if x_ is not None),
              mu_rd_[0] is None and all(x_ is not None and "a unit may read only files of this repository" in x_
                                        for x_ in mu_rd_[1:])
              and mu_rd_ok_ == [None, None]
              and mu_cpp_ is not None and "lib: the record's preprocessor arguments" in mu_cpp_)
        check("theorem-ast: a unit of several whose __has_include, __has_include_next or __has_embed found a file a"
              " read could not be (another record's, a host file outside the system directories, the repository's"
              " by an absolute spelling, a name under neither repo/ nor cache/, a fetched file for a row of this"
              " repository's files) is refused, and its row fails through the replay of its units; absent lookups"
              " and found files a read may be are accepted (the list in its canonical order); a record with no lookup"
              " list, a malformed one, or one reversed or repeating a lookup, is refused; the first unit clean, the"
              " second's hit fails the row under its name; a row of this repository's files is offered no cache/..."
              " allowance"
              + "".join(f" [{k_}: {x_}]" for k_, x_ in enumerate(mu_lk_bad_) if x_ is None or "may find only" not in x_)
              + (f" [ok: {mu_lk_ok_}]" if mu_lk_ok_ is not None else "") + f" [units: {mu_lk_units_}]",
              all(x_ is not None and "__has_embed may find only files of this repository" in x_ for x_ in mu_lk_bad_)
              and mu_lk_ok_ is None
              and mu_lk_units_ is not None and mu_lk_units_.startswith(mu_second_ + ": ")
              and "may find only" in mu_lk_units_ and "cache/other/x.h (by __has_embed)" in mu_lk_units_
              and len(mu_calls_) == 2
              and "cache/..." not in mu_lk_bad_[4] and mu_lk_repo_rd_ is not None
              and "a unit may read only files of this repository (repo/...) and the host's system headers, not"
              in mu_lk_repo_rd_ and "cache/...)" in mu_lk_bad_[0]
              and all(x_ is not None and ("source.lookups" in x_) for x_ in mu_lk_raise_))
        # A checkout inside the bench cache ($BENCH_CACHE=WORK, the checkout
        # WORK/lvcc; collect.py's root precedence): its files are the
        # repository's, not fetched, but a repository spelling that enters a
        # record (WORK/fx) through a link is still the record's. And a read
        # by an absolute name through a link inside the checkout (one below
        # a system root, "/") is refused, though it ends at a system header.
        mu_wk_ = os.path.join(mu_dir_, "work")
        mu_frepo_ = os.path.join(mu_wk_, "lvcc")
        os.makedirs(os.path.join(mu_frepo_, "inc"))
        os.makedirs(os.path.join(mu_wk_, "fx", "src"))
        for n_ in (os.path.join(mu_frepo_, "drv.c"), os.path.join(mu_frepo_, "inc", "a.h"),
                   os.path.join(mu_wk_, "fx", "src", "x.h")):
            with open(n_, "w") as f:
                f.write("\n")
        os.symlink(os.path.join(mu_wk_, "fx", "src", "x.h"), os.path.join(mu_frepo_, "inc", "rl.h"))
        # (The alias in a checkout outside every cache, so that only the
        # route check refuses it.)
        mu_frepo2_ = os.path.join(mu_dir_, "checkout2")
        os.makedirs(mu_frepo2_)
        os.symlink(mu_stdio_dir_, os.path.join(mu_frepo2_, "sys"))
        mu_cwd2_ = os.path.join(mu_dir_, "own2")
        os.makedirs(mu_cwd2_)
        os.symlink(mu_frepo_, os.path.join(mu_cwd2_, "repo"))
        os.symlink(mu_wk_, os.path.join(mu_cwd2_, "cache"))
        mu_repo_saved_ = tam_.REPO
        tam_.REPO = mu_frepo_
        os.environ["BENCH_CACHE"] = mu_wk_
        # (The repository's headers declared as the row's inputs, so each
        # read is refused, or not, by the rule under test alone.)
        mu_prec_rr_ = dict(mu_rr_, inputs=[("repo", "inc/a.h"), ("repo", "inc/rl.h")])
        try:
            mu_prec_ = [tam_.unit_source_ok(mu_rr_, "repo", "drv.c"),
                        tam_.units_reads_ok(mu_prec_rr_, {"source": {"lookups": [], "reads": ["repo/inc/a.h",
                                                                                              "cache/fx/src/x.h"]}},
                                            mu_cwd2_, mu_sd_, mu_fe_)]
            # An input is a regular file of this repository (#1534): one
            # resolving into the cache, outside the checkout, or a FIFO
            # (whose read could block) is refused before it is hashed.
            os.mkfifo(os.path.join(mu_frepo_, "inc", "fifo"))
            os.symlink(os.path.join(mu_dir_, "host", "sdk.h"), os.path.join(mu_frepo_, "inc", "out.h"))

            def mu_in_ok_(q_):
                try:
                    return tam_.input_shas(dict(mu_rr_, inputs=[("repo", q_)]))
                except RuntimeError as e:
                    return str(e)
            mu_inputs_ = [mu_in_ok_(q_) for q_ in ("inc/a.h", "inc/rl.h", "inc/out.h", "inc/fifo", "inc")]
            check("theorem-ast (#1534): a row's input is hashed only if it is a regular file of this repository; one"
                  " that resolves into a fetched record or outside the checkout, a FIFO or a directory is refused",
                  mu_inputs_[0] == [hashlib.sha256(b"\n").hexdigest()]
                  and all(isinstance(x_, str) and "does not resolve to a file of this repository" in x_
                          for x_ in mu_inputs_[1:3])
                  and all(isinstance(x_, str) and "is not a regular file" in x_ for x_ in mu_inputs_[3:]))
            # A unit's source that is a FIFO (or a directory) is refused
            # before any source is hashed (its read could block).
            mu_fifo_rr_ = dict(mu_rr_, units=[("drv", "repo", "drv.c"), ("fifo", "repo", "inc/fifo")])
            try:
                tam_.elaborate_units(dict(recipe=mu_fifo_rr_), "/nonexistent/lean-cc")
                mu_fifo_ = None
            except RuntimeError as e:
                mu_fifo_ = str(e)
            check("theorem-ast (#1534): a unit's source that is no regular file (a FIFO) is refused before any source"
                  " is hashed or compiled",
                  mu_fifo_ is not None and "inc/fifo: the source is not a regular file" in mu_fifo_
                  and tam_.unit_file_ok(mu_rr_, "repo", "inc") == "inc: the source is not a regular file"
                  and tam_.unit_file_ok(mu_rr_, "repo", "drv.c") is None)
            mu_prec_bad_ = [tam_.units_reads_ok(mu_prec_rr_, {"source": {"lookups": [], "reads": ["repo/inc/rl.h"]}},
                                                mu_cwd2_, mu_sd_, mu_fe_),
                            tam_.unit_source_ok(mu_rr_, "repo", "inc/rl.h")]
            tam_.REPO = mu_frepo2_
            os.environ["BENCH_CACHE"] = mu_cache_
            mu_prec_bad_.append(tam_.units_reads_ok(mu_rr_, {"source": {"lookups": [], "reads": [
                os.path.join(mu_frepo2_, "sys", "stdio.h")]}}, mu_cwd2_, ["/"], mu_fe_))
            mu_prec_alias_ok_ = tam_.units_reads_ok(mu_rr_, {"source": {"lookups": [], "reads": [mu_stdio_]}}, mu_cwd2_, ["/"],
                                                    mu_fe_)
        finally:
            tam_.REPO = mu_repo_saved_
            mu_restore_env_()
        # A bench cache that is the checkout itself (the same directory): a
        # fetched record's source (a .c through repo_srcs) and header (a
        # repo/... read of it) are refused, in the multi-unit and the
        # single-unit replay, and the checker refuses the configuration
        # before any compile, as collect.py does.
        os.makedirs(os.path.join(mu_frepo_, "fx", "src"))
        for n_ in ("a.c", "x.h"):
            with open(os.path.join(mu_frepo_, "fx", "src", n_), "w") as f:
                f.write("\n")

        def mu_refused_(f_):
            try:
                return f_() is not None
            except RuntimeError as e:
                return "is this checkout itself" in str(e)
        tam_.REPO = mu_frepo_
        os.environ["BENCH_CACHE"] = mu_frepo_
        try:
            mu_eq_ = [mu_refused_(lambda: tam_.unit_source_ok(mu_rr_, "repo", "fx/src/a.c")),
                      mu_refused_(lambda: tam_.units_reads_ok(dict(mu_rr_, inputs=[("repo", "fx/src/x.h")]),
                                                              {"source": {"lookups": [], "reads": ["repo/fx/src/x.h"]}},
                                                              mu_cwd2_, mu_sd_, mu_fe_)),
                      mu_refused_(lambda: tam_.fetched_reads({"source": {"reads": ["fx/src/x.h"]}}) or None)]
        finally:
            tam_.REPO = mu_repo_saved_
            mu_restore_env_()
        os.environ["BENCH_CACHE"] = ROOT
        mu_eq_buf_, mu_eq_cbuf_ = io.StringIO(), io.StringIO()
        try:
            with contextlib.redirect_stdout(mu_eq_buf_), contextlib.redirect_stderr(mu_eq_buf_):
                mu_eq_main_ = tam_.main(["--lean-cc", mu_cc_, "--check"])
            with contextlib.redirect_stdout(mu_eq_cbuf_), contextlib.redirect_stderr(mu_eq_cbuf_):
                mu_eq_col_ = raises(lambda: collect.main(["--lean-cc", mu_cc_, "--only", "no-such", "--out",
                                                          os.path.join(mu_dir_, "eq.json")]), SystemExit)
        finally:
            mu_restore_env_()
        check("theorem-ast: a bench cache that is the checkout itself is refused: a fetched .c through repo_srcs, a"
              " repo/... read of a record's header (several units) and a fetched read of a single unit's replay; the"
              " checker refuses it before any compile (2), and so does collect.py"
              + f" [{mu_eq_} {mu_eq_main_} {mu_eq_buf_.getvalue().strip()[-300:]}]",
              mu_eq_ == [True, True, True] and mu_eq_main_ == 2 and "is this checkout itself" in mu_eq_buf_.getvalue()
              and "PASS" not in mu_eq_buf_.getvalue() and mu_eq_col_
              and "is this checkout itself" in mu_eq_cbuf_.getvalue())
        check("theorem-ast: with a bench cache that contains the checkout, the repository's sources and headers are"
              " the repository's, a repository name that links into a record is the record's, and an absolute read"
              " through a link inside the checkout is refused under a system root that contains it"
              + "".join(f" [{k_}: {x_}]" for k_, x_ in enumerate(mu_prec_) if x_ is not None)
              + "".join(f" [bad {k_}: accepted]" for k_, x_ in enumerate(mu_prec_bad_) if x_ is None),
              mu_prec_ == [None, None] and len(mu_prec_bad_) == 3 and all(x_ is not None for x_ in mu_prec_bad_)
              and mu_prec_alias_ok_ is None)
    # Its published build: the step's link arguments, redacted, in order;
    # its page's Source row names the external and generated units as such.
    clb_ = cl_["programs"][0]["build"]
    with open(os.path.join(work, "cl-rt.json"), "w") as f:
        json.dump(cl_, f)
    gen.main(["--results", os.path.join(work, "cl-rt.json"), "--out", os.path.join(work, "site-cl")])
    pclp_ = open(os.path.join(work, "site-cl", "p", "gentest.html"), encoding="utf-8").read()
    clsrc_ = re.search(r"<tr><th>Source</th><td>(.*?)</td></tr>", pclp_)
    check("collect: a generated row's build has the step's link arguments, redacted and in order, and its page's "
          "Source row does not link its external or generated units into the repository",
          clb_["libs"][-2:] == ["generated/libgx.a", "-lm"] and work not in json.dumps(clb_)
          and [s_.get("generated") or s_.get("other") for s_ in clb_["sources"]] == ["gen-main.c", "gen.c"]
          and clsrc_ and "<code>gen-main.c</code>" in clsrc_.group(1) and "<code>generated/gen.c</code>" in clsrc_.group(1)
          and "/blob/" not in clsrc_.group(1)
          and "generated/libgx.a -lm" in rt_section_(pclp_, "host-measured")
          # Its external script: a placeholder in the command, named beside it.
          and "<code>bash</code> <code>SCRIPT</code> <code>ROOT GENDIR arg1</code>" in rt_section_(pclp_, "host-measured")
          and "SCRIPT: the external script <code>gen-test.sh</code>" in rt_section_(pclp_, "host-measured"))
    # Through collection and generation: wc.c refused with a coded reason,
    # a helper unit (no main of its own, so gcc links the two) with none
    # (a summary line only). The program is unclassified too, so vla is
    # not credited as its only blocker. The row links but does not run.
    with open(os.path.join(work, "helper-unit.c"), "w") as f:
        f.write("int lvcc_helper_value(void) { return 1; }\n")
    tu_ = os.path.join(work, "two-units.toml")
    # Its inputs (#1534): one the compiles leave alone, digested, and one
    # lean-cc changes, which has no digest recorded.
    tu_mut_ = os.path.join(work, "mut-input.txt")
    with open(tu_mut_, "w") as f:
        f.write("x\n")
    with open(tu_, "w") as f:
        f.write('[[program]]\nname = "two"\ntitle = "Two"\nkind = "software"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\n'
                f'repo_srcs = ["{os.path.join(work, "helper-unit.c")}"]\nlink = true\n'
                f'inputs = ["scripts/tracker/classics/wc.input", "{tu_mut_}"]\n')
    stand_in("lean-cc", 'if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n'
             'for a; do case $a in *.c) src=$a;; esac; done\n'
             f'echo y >> {shlex.quote(tu_mut_)}\n'
             'case $src in *wc.c) echo "$src:1:2: error: a variable length array [slice.vla]" >&2;; esac\n'
             'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n')
    stand_in("gcc", f'exec {host_gcc} "$@"\n')
    os.chdir(work)
    try:
        collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                      "--programs", tu_, "--out", "two.json"])
    finally:
        os.chdir(cwd)
    with open(os.path.join(work, "two.json")) as f:
        tuj_ = json.load(f)
    tuu_ = tuj_["programs"][0]["results"]["lean-cc"]["-O1"]["units"]
    tug_ = tuj_["programs"][0]["results"]["gcc"]["-O1"]
    _, tus_, _ = gen.analyse(tuj_, wubs_, wrules_)
    tur_ = gen.reasons(tuj_["programs"][0], wrules_)
    check("collect + analyse: a unit refused without a code, beside a coded one, keeps vla from being the only blocker",
          [u_["coded"] for u_ in tuu_.values()] == [True, False]
          and tug_["status"] == "ok" and tug_["link"] == "ok"
          and set(tur_) == {"vla", "unclassified"} and tus_["vla"]["only"] == set())
    check("collect: a row that links without run = true links and is never run (no run verdict)",
          tug_["link"] == "ok" and "run" not in tug_ and "runtime" not in tug_)
    with open(os.path.join(ROOT, "scripts", "tracker", "classics", "wc.input"), "rb") as f:
        tu_wc_sha_ = hashlib.sha256(f.read()).hexdigest()
    check("collect (#1534): a row's inputs have their digests recorded (input_sha256, in order), and one that"
          " changed during a compile has none",
          tuj_["programs"][0].get("input_sha256") == [tu_wc_sha_, None]
          and tuj_["programs"][0]["build"]["inputs"] == [{"repo": "scripts/tracker/classics/wc.input"},
                                                          {"other": "mut-input.txt"}])
    # One unit refused at the frontend, the other at the intake: each
    # unit's own first stage, and the program has both kinds.
    stand_in("lean-cc", 'if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n'
             'for a; do case $a in *.c) src=$a;; esac; done\n'
             'case $src in *wc.c) echo "$src:1:2: error: \'return\' with a value, in function returning void '
             '[stmt.return-value]" >&2; echo "lean-cc: $src: rejected by lean-c-frontend" >&2;;\n'
             '*) echo "$src:1:2: error: a variable length array [slice.vla]" >&2; '
             'echo "lean-cc: $src: outside the slice (1 reason above)" >&2;; esac\nexit 1\n')
    os.chdir(work)
    try:
        collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                      "--programs", tu_, "--out", "two-stages.json"])
    finally:
        os.chdir(cwd)
    with open(os.path.join(work, "two-stages.json")) as f:
        tsj_ = json.load(f)
    check("collect + analyse: a frontend refusal in one unit and an intake refusal in another both count",
          tsj_["programs"][0]["results"]["gcc"]["-O1"]["link"] == "ok"
          and set(gen.reasons(tsj_["programs"][0], wrules_)) == {"return-void-expr", "vla"})
    # A program refused only without a code: unclassified is its only kind
    # (and so listed as its only blocker), which credits no coded kind.
    uo_ = dict(name="w-uncoded", title="u", kind="software", record="zlib", bench=[], units=["a.c"],
               results={"lean-cc": {"-O1": dict(status="refused", compile_seconds=0.1,
                                                units={"a.c": dict(rc=1, refused=True, coded=False)})}},
               diagnostics=[], other_errors=[])
    _, uos_, _ = gen.analyse(dict(tuj_, programs=[uo_]), wubs_, wrules_)
    check("analyse: a program refused only without a code has unclassified as its only kind",
          uos_["unclassified"]["only"] == {"w-uncoded"}
          and all(not s_["programs"] for u_, s_ in uos_.items() if u_ != "unclassified"))
    # Row names: lower-case letters, digits and dashes, one row each.
    nm_ = os.path.join(work, "names.toml")
    def names_rc_(body_):
        with open(nm_, "w") as f:
            f.write(body_)
        e_ = io.StringIO()
        with contextlib.redirect_stderr(e_):
            try:
                return collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none",
                                     "--levels=-O1", "--programs", nm_, "--out", os.path.join(work, "names.json")])
            except SystemExit as x_:
                return x_.code
    wcrow_ = ('[[program]]\nname = "{}"\ntitle = "W"\nkind = "classic"\nrecord = "repo"\n'
              'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\nlink = true\nrun = true\n'
              'stdin = "scripts/tracker/classics/wc.input"\n')
    os.chdir(work)
    try:
        nbad_ = [names_rc_(wcrow_.format(n_)) for n_ in ("../x", "A", "")]
        ndup_ = names_rc_(wcrow_.format("wc") + wcrow_.format("wc"))
        nok_ = names_rc_(wcrow_.format("wc-2"))
    finally:
        os.chdir(cwd)
    check("collect: row names must be lower-case letters, digits and dashes, one row each",
          nbad_ == [2, 2, 2] and ndup_ == 2 and nok_ == 0)
    check("collect: a diagnostic in a generated source is shown under generated/, with no host path",
          pg_["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [(d["code"], d["file"]) for d in pg_["diagnostics"]] == [("slice.type", "generated/gen.c")]
          # The generated path inside the message too: the collector's own
          # scratch directory (lvcc-tracker-*, NAME-generated) is not shown.
          and re.search(r"^m in '(generated/)?gen\.c'$", pg_["diagnostics"][0]["message"]) is not None
          and work not in json.dumps(cg_) and not re.search(r"lvcc-tracker-(?!results/)", json.dumps(cg_))
          and "gentest-generated" not in json.dumps(cg_))
    badgen_ = os.path.join(work, "gen-bad.sh")
    with open(badgen_, "w") as f:
        # Output that is not valid UTF-8 must not abort the collection.
        f.write("echo failing >&2\nprintf '\\377\\376 bad bytes\\n'\nprintf '\\377\\n' >&2\nexit 7\n")
    gen_programs(badgen_)
    rcb_, cb_ = run_gen(f'exec {host_gcc} "$@"\n', "cb.json")
    check("collect: a generation step that fails (with undecodable output) leaves the program not collected, saying so",
          rcb_ == 0 and cb_["programs"][0]["missing"] == ["generated inputs (gen-bad.sh exited with status 7)"]
          and cb_["programs"][0]["units"][-1] == "generated/gen.c" and len(cb_["programs"][0]["units"]) == 2
          and cb_["programs"][0]["results"] == {} and work not in json.dumps(cb_))
    # A generation step that exits 0 without writing a declared source is
    # a generation failure, not a compile error in every compiler.
    nogen_ = os.path.join(work, "gen-none.sh")
    with open(nogen_, "w") as f:
        f.write("exit 0\n")
    gen_programs(nogen_)
    rcn_, cn_ = run_gen(f'exec {host_gcc} "$@"\n', "cn.json")
    check("collect: a generation step that exits 0 without writing a declared source leaves the program not collected",
          rcn_ == 0 and cn_["programs"][0]["missing"] == ["generated inputs (gen-none.sh did not write gen.c)"]
          and cn_["programs"][0]["results"] == {} and work not in json.dumps(cn_))
    # A row with no translation unit (a misspelt `srcs`) is a configuration
    # error, not a row that compiles.
    with open(gprog_, "w") as f:
        f.write('[[program]]\nname = "nosrc"\ntitle = "No sources"\nkind = "software"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrc = ["typo.c"]\n')
    try:
        os.chdir(work)
        collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                      "--programs", gprog_, "--out", "nosrc.json"])
        nosrc_ = None
    except SystemExit as e:
        nosrc_ = str(e)
    finally:
        os.chdir(cwd)
    check("collect: a row with no translation unit is refused as a configuration error",
          nosrc_ is not None and "nosrc: no translation unit" in nosrc_
          and not os.path.exists(os.path.join(work, "nosrc.json")))
    class group_spy_:
        """While it is entered: the leaders launched in a session of their
        own (Popen), and each (pid, status) reaped by a waitpid of one's
        group."""
        def __init__(self, settle=False):
            self.settle = settle
        def __enter__(self):
            self.leaders, self.waits, self.events = [], [], []
            self.popen, self.waitpid = subprocess.Popen, os.waitpid
            self.waitid, self.killpg = os.waitid, os.killpg
            self.sleep, self.sigtimedwait, self.select = time.sleep, signal.sigtimedwait, select.select
            def popen_(*a_, **k_):
                p_ = self.popen(*a_, **k_)
                if k_.get("start_new_session"):
                    self.leaders.append(p_.pid)
                    if self.settle:
                        # The leader has exited (it is waitable, not reaped)
                        # before the waiter is entered.
                        self.waitid(os.P_PID, p_.pid, os.WEXITED | os.WNOWAIT)
                    self.events.append(("launched", p_.pid))
                return p_
            def waitpid_(pid_, opts_):
                if not opts_ & os.WNOHANG:
                    self.events.append(("wait", "waitpid"))
                got_ = self.waitpid(pid_, opts_)
                if pid_ < 0 and got_[0]:
                    self.waits.append((-pid_, got_))
                return got_
            def waitid_(idtype_, id_, opts_):
                if not opts_ & os.WNOHANG:
                    self.events.append(("wait", "waitid"))
                got_ = self.waitid(idtype_, id_, opts_)
                if idtype_ == os.P_PID and got_ is not None:
                    self.events.append(("exited", id_))
                return got_
            def killpg_(pgid_, sig_):
                if sig_ == signal.SIGKILL:
                    self.events.append(("kill", pgid_))
                return self.killpg(pgid_, sig_)
            def sleep_(t_):
                self.events.append(("wait", "sleep"))
                return self.sleep(t_)
            def sigtimedwait_(sigs_, t_):
                if t_ > 0:
                    self.events.append(("wait", "sigtimedwait"))
                return self.sigtimedwait(sigs_, t_)
            def select_(r_, w_, x_, t_=None):
                if t_ is None or t_ > 0:
                    self.events.append(("wait", "select"))
                return self.select(r_, w_, x_, t_)
            subprocess.Popen, os.waitpid, os.waitid, os.killpg = popen_, waitpid_, waitid_, killpg_
            time.sleep, signal.sigtimedwait, select.select = sleep_, sigtimedwait_, select_
            return self
        def __exit__(self, *_):
            subprocess.Popen, os.waitpid, os.waitid, os.killpg = self.popen, self.waitpid, self.waitid, self.killpg
            time.sleep, signal.sigtimedwait, select.select = self.sleep, self.sigtimedwait, self.select
        def prompt(self):
            """With settle: whether each leader, exited before the waiter
            was entered, had its group killed before any wait (a sleep, a
            sigtimedwait with a timeout, a select, a blocking waitpid or
            waitid), and was seen to exit (waitid) on the way."""
            for g_ in self.leaders:
                ev_ = self.events
                if ("launched", g_) not in ev_ or ("kill", g_) not in ev_:
                    return False
                i_, j_ = ev_.index(("launched", g_)), ev_.index(("kill", g_))
                if j_ < i_ or ("exited", g_) not in ev_[i_:j_] or any(e_[0] == "wait" for e_ in ev_[i_:j_]):
                    return False
            return self.settle and bool(self.leaders)
        def killed(self, pids):
            """Whether each of PIDS (None: a marker not read) was reaped from
            a launched leader's group with a SIGKILL status."""
            return pids is not None and all(
                any(g_ in self.leaders and p_ == pid_ and os.WIFSIGNALED(st_) and os.WTERMSIG(st_) == signal.SIGKILL
                    for g_, (p_, st_) in self.waits) for pid_ in pids)

    def pids_(*paths_):
        """The distinct positive pids written to PATHS_, or None."""
        got_ = []
        for x_ in paths_:
            try:
                with open(x_) as f:
                    got_.append(int(f.read()))
            except (OSError, ValueError):
                return None
        return got_ if len(set(got_)) == len(got_) and all(v_ > 0 for v_ in got_) else None
    # The in-process collections below run their waiter in this process:
    # a waiter that never returns ends the whole test run (SIGKILL from a
    # watchdog process, so that no thread of this one is started, and
    # none can take a signal the tests send) after an hour, instead of
    # hanging it. The watchdog is one process (it starts none), says it is
    # armed before the cases begin, and stops by itself once this process
    # is gone (its parent changes); it signals through a pidfd, never a reused pid.
    hang_wd_ = subprocess.Popen([sys.executable, "-I", "-c",
                                 "import os, signal, time\n"
                                 "me, end = os.getppid(), time.monotonic() + 3600\n"
                                 "fd = os.pidfd_open(me)\n"
                                 "print('armed', flush=True)\n"
                                 "while os.getppid() == me:\n"
                                 "    if time.monotonic() > end:\n"
                                 "        signal.pidfd_send_signal(fd, signal.SIGKILL)\n"
                                 "        break\n"
                                 "    time.sleep(1)\n"],
                                start_new_session=True, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, text=True)
    # It is a safety net, never a verdict: one not armed within 60 s is
    # killed and the run goes on without it (a warning), and one not
    # reaped within 60 s of its kill at the end is left (a warning).
    if not select.select([hang_wd_.stdout], [], [], 60)[0] or hang_wd_.stdout.readline() != "armed\n":
        hang_wd_.kill()
        print("tracker_test: warning: the run-wide watchdog did not arm; going on without it", file=sys.stderr)
    hang_wd_.stdout.close()
    # A generation step that times out is killed with everything it
    # started: a background child must not outlive it.
    late_ = os.path.join(work, "gen-late-marker")
    slowgen_ = os.path.join(work, "gen-slow.sh")
    with open(slowgen_, "w") as f:
        # The child waits for a release that never comes (bounded, 300 s,
        # so that a regression cannot leave it running), its pid published.
        # Whether it was killed is read from its reaping (group_spy_), not
        # from a marker racing a clock. Its parent, a subshell, exits at
        # once, so that the child is the collector's (the subreaper's) to
        # reap: no shell of the step can reap it first. The child publishes
        # its own pid, and only once its parent has changed (it has been
        # adopted): a published pid is one no shell of the step can reap.
        # (Its own pid is read before the command substitution, whose
        # $BASHPID is the substitution's; a failed read is not adoption.)
        # The step itself outlives the timeout (400 s against 300 s).
        f.write(f'( up=$BASHPID; ( me=$BASHPID; until pp=$(cut -d" " -f4 "/proc/$me/stat") && [ -n "$pp" ] '
                f'&& [ "$pp" != "$up" ]; do sleep 0.01; done; '
                f'echo "$me" >| "{late_}.pid.t" && mv -f "{late_}.pid.t" "{late_}.pid"; '
                f'end=$((SECONDS + 300)); while [ "$SECONDS" -lt "$end" ]; do sleep 0.1; done; '
                f'touch "{late_}") & )\n'
                f'sleep 400\n')
    gen_programs(slowgen_)
    old_timeout_ = collect.TIMEOUT
    # A timeout that fires before the step has published its child tests
    # nothing (there is no child yet): procgroup's clock (monotonic) runs
    # as the real one until the child is published, then jumps past the
    # 300 s timeout, so that the deadline passes then, and only then (the
    # real 300 s bound one that is never published, which fails).
    for x_ in (late_ + ".pid", late_ + ".pid.t"):
        if os.path.exists(x_):
            os.remove(x_)
    real_pg_time_ = procgroup.time
    def pg_clock_():
        return time.monotonic() + (10 ** 6 if os.path.exists(late_ + ".pid") else 0)
    procgroup.time = types.SimpleNamespace(monotonic=pg_clock_, sleep=lambda t_: time.sleep(t_))
    collect.TIMEOUT = 300
    try:
        with group_spy_() as spy0_:
            rcs_, cs_ = run_gen(f'exec {host_gcc} "$@"\n', "cs.json")
    finally:
        collect.TIMEOUT = old_timeout_
        procgroup.time = real_pg_time_
    check("collect: a generation step that times out is killed with its children; the row is not collected",
          rcs_ == 0 and cs_["programs"][0]["missing"] == ["generated inputs (gen-slow.sh: TimeoutExpired)"]
          and spy0_.killed(pids_(late_ + ".pid")) and not os.path.exists(late_))
    # A step that succeeds but leaves a child holding its output open is not
    # waited for past its own exit: the row is collected, promptly, and the
    # child is killed with the step's process group.
    late2_ = os.path.join(work, "gen-linger-marker")
    lingergen_ = os.path.join(work, "gen-linger.sh")
    with open(lingergen_, "w") as f:
        # Two members left, each holding the step's output, each pid
        # published before the step exits, to check that each is reaped:
        # a sleep, and a shell that waits for the sleep to end (it touches
        # the marker if the sleep ends without it). Each one's parent, a
        # subshell, exits at once, so that both are the collector's (the
        # subreaper's) to reap: no shell of the step can reap them first.
        f.write(open(genscript_).read()
                + f'( sleep 300 & echo $! >| "{late2_}.b.t" && mv -f "{late2_}.b.t" "{late2_}.b" )\n'
                + f'( (end=$((SECONDS + 300)); while [ "$SECONDS" -lt "$end" ] && kill -0 "$(cat "{late2_}.b")" '
                  f'2>/dev/null; do sleep 0.1; done; touch "{late2_}") & '
                  f'echo $! >| "{late2_}.a.t" && mv -f "{late2_}.a.t" "{late2_}.a" )\n')
    gen_programs(lingergen_)
    # Each is reaped by the step's wait, a member of its group (none is
    # left a zombie under a PID 1 that never reaps): it is seen reaped
    # there (waitpid of the step's group, -leader) with a SIGKILL status.
    for x_ in (late2_ + ".a", late2_ + ".b"):
        if os.path.exists(x_):
            os.remove(x_)

    # The step's timeout (400 s) is longer than the children's 300 s: a
    # collection that waited past the step's exit, for them or for the
    # deadline, would find them ended by themselves, not reaped with
    # SIGKILL. No clock is read on the passing path.
    collect.TIMEOUT = 400
    try:
        with group_spy_(settle=True) as spy_:
            rcl_, cl_ = run_gen(f'exec {host_gcc} "$@"\n', "cl.json")
    finally:
        collect.TIMEOUT = old_timeout_
    check("collect: a successful step with a lingering child is collected without waiting for it; the child is killed and reaped",
          rcl_ == 0 and "missing" not in cl_["programs"][0]
          and spy_.killed(pids_(late2_ + ".a", late2_ + ".b")) and spy_.prompt()
          and cl_["programs"][0]["results"]["gcc"]["-O1"]["status"] == "ok"
          and not os.path.exists(late2_))
    # Also with job control inherited (SHELLOPTS with `monitor`), which
    # would put Bash's jobs in process groups of their own: the step runs
    # without it.
    for x_ in (late2_ + ".a", late2_ + ".b"):
        if os.path.exists(x_):
            os.remove(x_)
    old_so_ = os.environ.get("SHELLOPTS")
    os.environ["SHELLOPTS"] = "braceexpand:monitor"
    collect.TIMEOUT = 400
    try:
        with group_spy_(settle=True) as spy3_:
            rcm_, cm_ = run_gen(f'exec {host_gcc} "$@"\n', "cm.json")
    finally:
        collect.TIMEOUT = old_timeout_
        if old_so_ is None:
            del os.environ["SHELLOPTS"]
        else:
            os.environ["SHELLOPTS"] = old_so_
    check("collect: under an inherited SHELLOPTS of monitor a step's lingering children are still in its group, killed and reaped",
          rcm_ == 0 and "missing" not in cm_["programs"][0]
          and spy3_.killed(pids_(late2_ + ".a", late2_ + ".b")) and spy3_.prompt() and not os.path.exists(late2_))
    # A link-args file that cannot be decoded fails its row only: the
    # collection goes on to the next row.
    badla_ = os.path.join(work, "gen-badla.sh")
    with open(badla_, "w") as f:
        f.write(open(genscript_).read() + 'printf "\\377\\n" > "$gen/link-args"\n')
    with open(gprog_, "w") as f:
        f.write('[[program]]\nname = "gentest"\ntitle = "Gen"\nkind = "software"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\n'
                f'repo_srcs = ["{os.path.join(work, "gen-main.c")}"]\n'
                f'gen = ["{badla_}", "arg1"]\ngen_srcs = ["gen.c"]\nlink = true\nrun = true\n'
                'driver_calls = "g_value and gx_value once each"\n\n'
                '[[program]]\nname = "wc"\ntitle = "Word count"\nkind = "classic"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\nlink = true\nrun = true\n'
                'stdin = "scripts/tracker/classics/wc.input"\n')
    rcla_, cla_ = run_gen(f'exec {host_gcc} "$@"\n', "cla.json")
    pla_ = {p_["name"]: p_ for p_ in cla_["programs"]}
    check("collect: an undecodable link-args fails its own row; the collection goes on to the next",
          rcla_ == 0 and pla_["gentest"]["missing"]
          == ["generated inputs (gen-badla.sh wrote a link-args that cannot be read (UnicodeDecodeError))"]
          and pla_["wc"]["results"]["gcc"]["-O1"]["status"] == "ok")
    # A collection stopped by SIGTERM or SIGINT while a step runs kills the step's
    # process group on the way out: nothing it started keeps writing.
    tick_ = os.path.join(work, "gen-tick")
    tickgen_ = os.path.join(work, "gen-tick.sh")
    with open(tickgen_, "w") as f:
        # It ticks until told to stop (TICK.stop, which only a failing
        # check's watchdog writes) or for 300 s, so that a regression
        # cannot leave it running; then it marks that it ended by itself
        # (TICK.ended). A member of its group is published first, to check
        # that it is killed and reaped. No check reads a clock: a
        # cancellation put off until the step ended by itself leaves
        # TICK.ended.
        # TICK.ready marks the first tick written (the handshake waits for
        # it, not for TICK, which exists from before its first byte).
        # The member ignores SIGTERM, SIGHUP and SIGINT: only a SIGKILL
        # of the group ends it. It publishes its pid itself, once its traps
        # are set, and the ticking (so TICK.ready) starts only after that.
        f.write(f'( (trap "" TERM HUP INT; echo $BASHPID >| "{tick_}.pid.t" && mv -f "{tick_}.pid.t" "{tick_}.pid"; '
                f'exec sleep 300) & )\n'
                f'end=$((SECONDS + 300)); while [ ! -e "{tick_}.pid" ] && [ "$SECONDS" -lt "$end" ]; do sleep 0.01; done\n'
                f'while [ "$SECONDS" -lt "$end" ] && [ ! -e "{tick_}.stop" ]; do '
                f'echo x >> "{tick_}"; [ -e "{tick_}.ready" ] || touch "{tick_}.ready"; sleep 0.1; done\n'
                f'touch "{tick_}.ended"\n')
    gen_programs(tickgen_)
    stand_in("lean-cc", 'if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n'
             f'exec {host_gcc} "$@"\n')
    stand_in("gcc", f'exec {host_gcc} "$@"\n')
    # A watchdog that lets the ticker end by itself after 120 s, so that a
    # collection that would wait for it fails (TICK.ended) instead of
    # hanging; it only fires on the failing path.
    def watchdog_():
        w_ = threading.Timer(120, lambda: open(tick_ + ".stop", "w").close())
        w_.daemon = True
        w_.start()
        return w_
    for sig_ in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        for x_ in (tick_, tick_ + ".pid", tick_ + ".stop", tick_ + ".ended", tick_ + ".ready"):
            if os.path.exists(x_):
                os.remove(x_)
        # The collection gets the signal unblocked, whatever this process's
        # mask.
        old_mask_ = signal.pthread_sigmask(signal.SIG_UNBLOCK, {sig_})
        try:
            tp_ = subprocess.Popen([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "collect.py"),
                                    "--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                                    "--programs", gprog_, "--out", "tick.json"],
                                   cwd=work, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask_)
        # The handshake: the step has started ticking (bounded, 300 s, for a
        # step that never starts).
        t0_ = time.monotonic()
        while not os.path.exists(tick_ + ".ready") and time.monotonic() - t0_ < 300:
            time.sleep(0.1)
        ready_ = os.path.exists(tick_ + ".ready")
        tp_.send_signal(sig_)
        wd_ = watchdog_()
        try:
            trc_ = tp_.wait(timeout=300)
        except subprocess.TimeoutExpired:
            tp_.kill()
            tp_.wait()
            trc_ = None
        wd_.cancel()
        wd_.join()
        tsz_ = os.path.getsize(tick_) if os.path.exists(tick_) else -1
        time.sleep(1)
        # The published member is no longer running (the collection, its
        # subreaper, is gone, so a zombie of its is not seen here).
        tm_ = pids_(tick_ + ".pid")
        def gone_(pid_):
            try:
                with open(f"/proc/{pid_}/stat") as f:
                    return f.read().rsplit(")", 1)[1].split()[0] in ("Z", "X")
            except OSError:
                return True
        check(f"collect: {sig_.name} during a generation step ends the collection, promptly, and kills the step's process group",
              ready_ and trc_ == 128 + sig_ and not os.path.exists(tick_ + ".ended") and tsz_ > 0
              and os.path.getsize(tick_) == tsz_ and tm_ is not None and gone_(tm_[0]))
        # The same signal sent to the collection as a step's launch returns,
        # before the wait has begun, is held (blocked from the launch on),
        # then taken in the wait: _terminate, collect.py's own handler,
        # installed here for the in-process collection, exits, and the
        # step's group is still killed, its published member reaped.
        for x_ in (tick_, tick_ + ".pid", tick_ + ".stop", tick_ + ".ended", tick_ + ".ready"):
            if os.path.exists(x_):
                os.remove(x_)
        real_popen_ = collect.subprocess.Popen
        def popen_then_term_(*a_, **k_):
            if k_.get("start_new_session"):
                held_at_launch_.append(sig_ in signal.pthread_sigmask(signal.SIG_BLOCK, []))
            p_ = real_popen_(*a_, **k_)
            if k_.get("start_new_session"):
                # The handshake: the step has started ticking (bounded,
                # 300 s, for a step that never starts).
                t1_ = time.monotonic()
                while not os.path.exists(tick_ + ".ready") and time.monotonic() - t1_ < 300:
                    time.sleep(0.05)
                ready2_.append(os.path.exists(tick_ + ".ready"))
                os.kill(os.getpid(), sig_)
                wds_.append(watchdog_())
            return p_
        collect.subprocess.Popen = popen_then_term_
        # Taken in the wait (its frame), not at the mask's restore once the
        # step had ended by itself.
        term_frames_, held_at_launch_, ready2_ = [], [], []
        def term_(signum_, frame_):
            term_frames_.append(frame_.f_code.co_name)
            collect._terminate(signum_, frame_)
        old_term_ = signal.signal(sig_, term_)
        old_mask_ = signal.pthread_sigmask(signal.SIG_UNBLOCK, {sig_})
        wds_ = []
        try:
            with group_spy_() as spy2_:
                run_gen(f'exec {host_gcc} "$@"\n', "tick2.json")
            twin_ = None
        except SystemExit as e:
            twin_ = e.code
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask_)
            signal.signal(sig_, old_term_)
            collect.subprocess.Popen = real_popen_
            os.chdir(cwd)
            for w_ in wds_:
                w_.cancel()
                w_.join()
        tsz2_ = os.path.getsize(tick_) if os.path.exists(tick_) else -1
        time.sleep(1)
        check(f"collect: a {sig_.name} sent as a step's launch returns is held until the wait takes it, and the step's group is still killed",
              twin_ == 128 + sig_ and term_frames_ in (["wait_leader"], ["drain"]) and held_at_launch_ == [True] and ready2_ == [True]
              and not os.path.exists(tick_ + ".ended") and tsz2_ > 0 and os.path.getsize(tick_) == tsz2_ and spy2_.killed(pids_(tick_ + ".pid")))
    hang_wd_.kill()
    try:
        hang_wd_.wait(timeout=60)
    except subprocess.TimeoutExpired:
        print(f"tracker_test: warning: the run-wide watchdog (pid {hang_wd_.pid}) was not reaped", file=sys.stderr)
    # An ignored SIGCHLD, inherited from the launcher, would have the kernel
    # reap the step before waitid: collect.main sets it to SIG_DFL for the
    # whole collection, which goes on, and it is ignored again after.
    gen_programs(genscript_)
    old_chld_ = signal.signal(signal.SIGCHLD, signal.SIG_IGN)
    try:
        rcch_, cch_ = run_gen(f'exec {host_gcc} "$@"\n', "cch.json")
        chld_kept_ = signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN
    finally:
        signal.signal(signal.SIGCHLD, old_chld_)
    check("collect: a generation step is waited for even when SIGCHLD was inherited ignored, which it is again after",
          chld_kept_ and rcch_ == 0 and "missing" not in cch_["programs"][0]
          and cch_["programs"][0]["results"]["gcc"]["-O1"]["status"] == "ok")
    # And for the whole collection, not only a step's wait: with SIGCHLD
    # ignored, a compile or run after a step (or a tool the step runs)
    # that exits nonzero would read as exiting 0. Here the generated unit
    # has the program exit 3, and the step fails if its own nested tool's
    # failure reads as success. Bash keeps its own children's statuses
    # whatever it inherits, so the step's tool is a Python one, which
    # inherits SIGCHLD as Bash got it: it fails if it is ignored, and if a
    # nested command's status 5 reads as anything else.
    with open(genscript_) as f:
        chscript_ = f.read().replace("int g_value(void) { return G_VALUE; }",
                                     "void exit(int); int g_value(void) { exit(3); }")
    assert "exit(3)" in chscript_
    chgen_ = os.path.join(work, "gen-chld.sh")
    with open(chgen_, "w") as f:
        f.write(f"\"{sys.executable}\" -I -c 'import signal, subprocess, sys; "
                "sys.exit(signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN "
                "or subprocess.run([\"sh\", \"-c\", \"exit 5\"]).returncode != 5)' || exit 9\n" + chscript_)
    gen_programs(chgen_)
    old_chld_ = signal.signal(signal.SIGCHLD, signal.SIG_IGN)
    try:
        rcc3_, cc3_ = run_gen(f'exec {host_gcc} "$@"\n', "cc3.json")
        chld_kept3_ = signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN
    finally:
        signal.signal(signal.SIGCHLD, old_chld_)
    check("collect: under an inherited ignored SIGCHLD a step's nested tool and a later run keep their exit statuses",
          chld_kept3_ and rcc3_ == 0 and "missing" not in cc3_["programs"][0]
          and cc3_["programs"][0]["results"]["gcc"]["-O1"]["run"] == "exit status 3")
    # A failing step's log is shown by its tail only (4000 bytes of each).
    loud_ = os.path.join(work, "gen-loud.sh")
    with open(loud_, "w") as f:
        f.write('i=0; while [ $i -lt 20000 ]; do echo "line $i of the log"; echo "err $i of the log" >&2; '
                'i=$((i+1)); done\necho "the end of stderr" >&2\nexit 3\n')
    gen_programs(loud_)
    lerr_ = io.StringIO()
    with contextlib.redirect_stderr(lerr_):
        rcld_, cld_ = run_gen(f'exec {host_gcc} "$@"\n', "cld.json")
    # Each stream by exactly its own last 4000 bytes, stdout's then
    # stderr's (about 200 lines of each).
    lout_ = "".join(f"line {i} of the log\n" for i in range(20000))
    lerrs_ = "".join(f"err {i} of the log\n" for i in range(20000)) + "the end of stderr\n"
    check("collect: a failing step's log is shown by its tail, not whole, each stream's last 4000 bytes",
          rcld_ == 0 and cld_["programs"][0]["missing"] == ["generated inputs (gen-loud.sh exited with status 3)"]
          and lout_[-4000:] + lerrs_[-4000:] in lerr_.getvalue()
          and "line 19700 of the log" not in lerr_.getvalue() and "err 19700 of the log" not in lerr_.getvalue()
          and len(lerr_.getvalue()) <= 8000 + 200)
    # A link-args with a NUL byte (say, UTF-16 without a BOM, which decodes
    # as UTF-8) fails its own row too.
    nulla_ = os.path.join(work, "gen-nulla.sh")
    with open(nulla_, "w") as f:
        f.write(open(genscript_).read() + 'printf "%s" "-lm" | iconv -f UTF-8 -t UTF-16LE > "$gen/link-args"\n')
    gen_programs(nulla_)
    rcnl_, cnl_ = run_gen(f'exec {host_gcc} "$@"\n', "cnl.json")
    check("collect: a link-args holding a NUL byte fails its own row, without aborting the collection",
          rcnl_ == 0 and cnl_["programs"][0]["missing"] == ["generated inputs (gen-nulla.sh wrote a link-args with a NUL byte)"])
    # A link-args that is not a regular file (a FIFO would block the read)
    # fails its own row.
    fifola_ = os.path.join(work, "gen-fifola.sh")
    with open(fifola_, "w") as f:
        f.write(open(genscript_).read() + 'rm -f "$gen/link-args"; mkfifo "$gen/link-args"\n')
    gen_programs(fifola_)
    rcff_, cff_ = run_gen(f'exec {host_gcc} "$@"\n', "cff.json")
    check("collect: a link-args that is a FIFO fails its own row instead of blocking",
          rcff_ == 0 and cff_["programs"][0]["missing"]
          == ["generated inputs (gen-fifola.sh wrote a link-args that is not a regular file)"])
    # gen_srcs with no generation step is a configuration error, even beside
    # ordinary sources.
    with open(gprog_, "w") as f:
        f.write('[[program]]\nname = "nogen"\ntitle = "No gen"\nkind = "software"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\ngen_srcs = ["gen.c"]\n')
    try:
        os.chdir(work)
        collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                      "--programs", gprog_, "--out", "nogen.json"])
        nogen_ = None
    except SystemExit as e:
        nogen_ = str(e)
    finally:
        os.chdir(cwd)
    check("collect: gen_srcs without gen is refused as a configuration error, beside ordinary sources too",
          nogen_ is not None and "nogen: gen_srcs without a generation step" in nogen_)
    # The page says a generation step failed, not that inputs were not fetched.
    gen.main(["--results", os.path.join(work, "cb.json"), "--out", os.path.join(work, "site-cb")])
    pcb_ = open(os.path.join(work, "site-cb", "p", "gentest.html"), encoding="utf-8").read()
    check("generate: a failed generation step is shown as such, not as inputs not fetched",
          "generation step failed" in pcb_ and "gen-bad.sh exited with status 7" in pcb_
          and "were not fetched" not in pcb_)

    # An older driver's refusal of an option the build needs (-fcommon), as
    # the unit's last line: a refusal, classified as `unsupported` since
    # Q7 PR 5 removed the `driver.option` rule that mapped it to `common`.
    # The row is compiled with the option (the refusal names one of the
    # unit's arguments).
    def wc_with_(defs_):
        t_ = os.path.join(work, "wc-defs.toml")
        with open(t_, "w") as f:
            f.write('[[program]]\nname = "wc"\ntitle = "Word count"\nkind = "classic"\nrecord = "repo"\n'
                    'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\nlink = true\nrun = true\n'
                    'stdin = "scripts/tracker/classics/wc.input"\n'
                    "defs = [" + ", ".join(json.dumps(d_) for d_ in defs_) + "]\n")
        return ("--levels=-O1", "--programs", t_)
    _, c46 = run_collect('echo "lean-cc: \'-fcommon\' is not supported: tentative definitions become common symbols, '
                         'which changes linkage" >&2\nexit 1\n', "c46.json", extra=wc_with_(["-fcommon"]))
    p46 = c46["programs"][0]
    ub46_, ru46_ = gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))
    check("collect: an older lean-cc's refusal of -fcommon is a refusal (driver.option), the `unsupported` unblocker "
          "since Q7 PR 5 removed the driver.option rule for it",
          p46["results"]["lean-cc"]["-O1"]["status"] == "refused" and p46["other_errors"] == []
          and [d["code"] for d in p46["diagnostics"]] == ["driver.option"]
          and p46["diagnostics"][0]["message"].startswith("'-fcommon' is not supported: ")
          and gen.classify("driver.option", p46["diagnostics"][0]["message"], ru46_) == "unsupported"
          and gen.classify("driver.option", "'-fwrapv' is not supported: x", ru46_) == "unsupported")
    # Since Q7 PR 5 the `common` unblocker is the refusal of a const common
    # definition alone: no driver.option rule maps to it (-fcommon is
    # accepted), its one rule is the code slice.const-common, its demo is
    # constcommon, and tentative, its former demo, is among the programs
    # lean-cc compiles (LEAN_OK).
    def codes_(r_):
        return r_["code"] if isinstance(r_["code"], list) else [r_["code"]]
    common_rules_ = [r_ for r_ in ru46_ if r_["unblocker"] == "common"]
    check("unblockers: `common` is the const common definition alone: no driver.option rule maps to it, "
          "slice.const-common is its one rule's one code, constcommon is its demo and tentative is in LEAN_OK",
          "common" in ub46_
          and not any("driver.option" in codes_(r_) for r_ in common_rules_)
          and [codes_(r_) for r_ in common_rules_] == [["slice.const-common"]]
          and gen.classify("slice.const-common", "the global 'k' is a common definition", ru46_) == "common"
          and DEMOS.get("constcommon") == ("constcommon.c", "common")
          and "tentative" in LEAN_OK and "tentative" not in DEMOS)
    # A real failure before the terminal option refusal wins: the unit is
    # an error, not refused (the refusal does not hide a panic); and the
    # refusal line alone with exit 0 or 2 is no refusal either.
    _, c63 = run_collect('echo "PANIC at Foo.bar Foo:1:2: unreachable" >&2\n'
                         'echo "lean-cc: \'-fcommon\' is not supported: x" >&2\nexit 1\n', "c63.json",
                         extra=wc_with_(["-fcommon"]))
    c64 = {rc_: run_collect('echo "lean-cc: \'-fcommon\' is not supported: x" >&2\nexit ' + str(rc_) + '\n',
                            f"c64-{rc_}.json", extra=wc_with_(["-fcommon"]))[1] for rc_ in (0, 2)}
    check("collect: a panic before an option refusal makes the unit an error; exit 0 or 2 is no refusal",
          c63["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error"
          and all(c_["programs"][0]["results"]["lean-cc"]["-O1"]["status"] != "refused" for c_ in c64.values()))
    # An option-shaped line that is not the unit's last line is no option
    # refusal: the unit ends in an intake refusal, and only that counts.
    _, c47 = run_collect('echo "lean-cc: \'-fcommon\' is not supported: quoted in a note" >&2\n'
                         'echo "$src:1:5: error: m [slice.type]" >&2\n'
                         'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n', "c47.json",
                         extra=wc_with_(["-fcommon"]))
    p47 = c47["programs"][0]
    check("collect: an earlier option-shaped line is not a driver.option refusal; the terminal refusal counts",
          p47["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in p47["diagnostics"]] == ["slice.type"]
          and any("'-fcommon' is not supported" in x for x in p47["other_errors"]))
    # A row's witness is carried into the results, for generate.py.
    tw_ = os.path.join(work, "wc-witness.toml")
    with open(tw_, "w") as f:
        f.write('[[program]]\nname = "wc"\ntitle = "Word count"\nkind = "classic"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["wc.c"]\nlink = true\nrun = true\n'
                'stdin = "scripts/tracker/classics/wc.input"\nwitness = "names"\n')
    _, cw_ = run_collect('echo "$src:1:2: error: m [slice.string]" >&2\n'
                         'echo "lean-cc: $src: outside the slice (1 reason above)" >&2\nexit 1\n', "cw.json",
                         extra=("--levels=-O1", "--programs", tw_))
    _, cnw_ = run_collect('exit 1\n', "cnw.json")
    with open(tw_, "w") as f:
        f.write('[[program]]\nname = "wc"\ntitle = "Word count"\nkind = "classic"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\nsrcs = ["no-such-demo.c"]\nlink = true\nrun = true\n'
                'witness = "volatile"\n')
    _, cwm_ = run_collect('exit 1\n', "cwm.json", extra=("--levels=-O1", "--programs", tw_))
    cwm_p_ = cwm_["programs"][0]
    cwm_pp_ = gen.analyse(cwm_, wubs_, wrules_)[0]
    check("collect: a row's witness is carried into its results, also when its source is missing (and the "
          "demo is then off target); a row without one has none",
          cw_["programs"][0].get("witness") == "names" and "witness" not in cnw_["programs"][0]
          and cwm_p_.get("witness") == "volatile" and cwm_p_.get("missing")
          and gen.off_target(cwm_, cwm_pp_, wubs_) == [("wc", "volatile", ["inputs missing"])])
    # A row's unset_env is removed from its runs' environment (sqlite3-shell:
    # SQLITE_DEBUG_BREAK).
    os.environ["VCC_TRACKER_TEST_UNSET"] = "set"
    try:
        ue_ = (collect.run_exe("/bin/sh", ["-c", "echo ${VCC_TRACKER_TEST_UNSET-unset}"], work, None,
                               ["VCC_TRACKER_TEST_UNSET"])[:2],
               collect.run_exe("/bin/sh", ["-c", "echo ${VCC_TRACKER_TEST_UNSET-unset}"], work, None)[:2])
    finally:
        del os.environ["VCC_TRACKER_TEST_UNSET"]
    sq_ = [p_ for p_ in tomlsubset.load(os.path.join(ROOT, "scripts", "tracker", "programs.toml"))["program"]
           if p_["name"] == "sqlite3-shell"]
    check("collect: a row's unset_env is removed for its runs; sqlite3-shell runs without SQLITE_DEBUG_BREAK",
          ue_ == ((0, b"unset\n"), (0, b"set\n"))
          and sq_ and sq_[0].get("unset_env") == ["SQLITE_DEBUG_BREAK"]
          and sq_[0].get("args") == ["-noinit", ":memory:"])
    # Through a whole collection: the variable is absent from every launch,
    # the checked run and each timed repeat, for every compiler.
    uelog_ = os.path.join(work, "unset-env.log")
    with open(os.path.join(work, "env-main.c"), "w") as f:
        f.write('#include <stdio.h>\n#include <stdlib.h>\nint main(void) {\n'
                '  FILE *f = fopen(' + json.dumps(uelog_) + ', "a");\n'
                '  const char *v = getenv("VCC_TRACKER_TEST_UNSET");\n'
                '  if (f) { fprintf(f, "%s\\n", v ? v : "unset"); fclose(f); }\n'
                '  puts("ok");\n  return 0;\n}\n')
    uetoml_ = os.path.join(work, "env-programs.toml")
    with open(uetoml_, "w") as f:
        f.write('[[program]]\nname = "envtest"\ntitle = "Env"\nkind = "software"\nrecord = "repo"\n'
                'root = "scripts/tracker/classics"\n'
                f'repo_srcs = ["{os.path.join(work, "env-main.c")}"]\n'
                'unset_env = ["VCC_TRACKER_TEST_UNSET"]\nlink = true\nrun = true\ndriver_calls = "getenv once"\n')
    stand_in("lean-cc", 'if [ "$1" = --version ]; then echo "lean-cc 0.0 (test)"; exit 0; fi\n'
             f'exec {host_gcc} "$@"\n')
    stand_in("gcc", f'exec {host_gcc} "$@"\n')
    os.environ["VCC_TRACKER_TEST_UNSET"] = "set"
    os.chdir(work)
    try:
        uerc_ = collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none", "--levels=-O1",
                              "--run-reps", "2", "--programs", uetoml_, "--out", "envtest.json"])
    finally:
        os.chdir(cwd)
        del os.environ["VCC_TRACKER_TEST_UNSET"]
    uelines_ = open(uelog_).read().splitlines() if os.path.isfile(uelog_) else []
    with open(os.path.join(work, "envtest.json")) as f:
        uej_ = json.load(f)
    uer_ = uej_["programs"][0]["results"]
    check("collect: unset_env holds for every launch, the checked run and each timed repeat, of gcc and lean-cc",
          uerc_ == 0 and uelines_ == ["unset"] * 6
          and uer_["gcc"]["-O1"]["run"] == "reference" and uer_["lean-cc"]["-O1"]["run"] == "same"
          and uer_["gcc"]["-O1"]["runtime"]["median"] is not None)
    # Its results: the timed runs as given, and a programs file outside
    # the repository, which the pages say is not linked.
    uep_ = gen.program_html(uej_["programs"][0], dict(results, **{k_: uej_[k_] for k_ in (
        "commit", "run_reps", "programs_file", "verified", "inputs")}), {}, ubs, {}, gen.REPO_URL)
    check("collect: records --run-reps and a --programs file outside the repository (null), which the page names "
          "as not linked",
          uej_["run_reps"] == 2 and uej_["programs_file"] is None
          and "up to 2 timed runs follow" in uep_
          and "is the reference if it exits 0 and every timed gcc -O1 run matches it (otherwise there is none" in uep_ and "timing stops at the first that does not" in uep_
          and "the median of all 2" in uep_ and "a programs file outside this repository" in uep_
          and "programs.toml" not in rt_section_(uep_, "host-measured"))
    # The driver quotes the whole argument, spaces and all: still a refusal.
    sp_ = "-fprofile-generate=prof dir"
    _, c48 = run_collect('echo "lean-cc: \'' + sp_ + '\' is not supported: profiling changes the program" >&2\nexit 1\n',
                         "c48.json", extra=wc_with_([sp_]))
    p48 = c48["programs"][0]
    # A refusal naming an option the unit was not given is not the
    # driver's refusal of it: an error.
    _, c49 = run_collect('echo "lean-cc: \'-fcommon\' is not supported: x" >&2\nexit 1\n', "c49.json")
    check("collect: an option refusal with a space in the argument is a refusal; one naming no argument is an error",
          p48["results"]["lean-cc"]["-O1"]["status"] == "refused" and p48["other_errors"] == []
          and [d["code"] for d in p48["diagnostics"]] == ["driver.option"]
          and p48["diagnostics"][0]["message"].startswith("'" + sp_ + "' is not supported: ")
          and c49["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error"
          and collect.option_refusal("lean-cc: '-fcommon' is not supported: ", ["-fcommon"]) is False)
    # A path operand in a refused option is shown as any path is: its
    # base name, spaces and all, never the host's directories.
    hp_ = "-fprofile-generate=/home/Jane Doe/project/profiles"
    _, c56 = run_collect('echo "lean-cc: \'' + hp_ + '\' is not supported: profiling changes the program" >&2\n'
                         'exit 1\n', "c56.json", extra=wc_with_([hp_]))
    m56_ = [d["message"] for d in c56["programs"][0]["diagnostics"]]
    check("collect: a refused option's path operand is redacted in the published message",
          c56["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and m56_ == ["'-fprofile-generate=profiles' is not supported: profiling changes the program"]
          and "Jane" not in json.dumps(c56)
          and collect.redact_arg("-fprofile-generate=logs/current", []) == "-fprofile-generate=logs/current"
          and collect.redact_arg("-I/x/y", []) == "-Iy"
          and collect.redact_arg("-D N=/x/y", []) == "-D N=y"
          and collect.redact_arg("-isystem/var/tmp/build-tools/include", []) == "-isysteminclude"
          and collect.redact_arg("-iquote/a b/c", []) == "-iquotec"
          and collect.redact_arg("-Ilogs/x", []) == "-Ilogs/x"
          and collect.strip_paths("x -isystem/var/tmp/b/inc and -I/home/j/y", []) == "x -isysteminc and -Iy")
    # Through a collection: a joined include option's refusal publishes
    # no host directory.
    ji_ = "-isystem/var/tmp/build-tools/include"
    _, c62 = run_collect("echo \"lean-cc: '" + ji_ + "' is not supported with C input yet (lean-c-frontend does "
                         "not take it)\" >&2\nexit 1\n", "c62.json", extra=wc_with_([ji_]))
    check("collect: a joined include option's refusal is published without its host directories",
          [d["code"] for d in c62["programs"][0]["diagnostics"]] == ["driver.option"]
          and "build-tools" not in json.dumps(c62) and "/var/tmp" not in json.dumps(c62))
    # The driver's refusal of an option it has no meaning for yet with C
    # input (-Werror, -pedantic-errors): a refusal, the frontend unblocker.
    we_ = "lean-cc: '-Werror' is not supported with C input yet (lean-c-frontend cannot make warnings errors)"
    _, c57 = run_collect("echo \"" + we_ + "\" >&2\nexit 1\n", "c57.json", extra=wc_with_(["-Werror"]))
    p57 = c57["programs"][0]
    # A row gives each option in the spelling lean-cc quotes; an alias or
    # an option with a separate operand, which the driver rewrites before
    # quoting it, is refused as a configuration error (REWRITTEN_OPTIONS).
    rw_ = {}
    for xa_ in (["--pedantic-errors"], ["-D", "N"], ["-Xpreprocessor", "-m32"], ["--sysroot", "/"], ["-B", "/x/"]):
        os.chdir(work)
        try:
            collect.main(["--lean-cc", "bin/lean-cc", "--gcc", "bin/gcc", "--clang", "none",
                          *wc_with_(xa_), "--only", "wc", "--out", "rw.json"])
            rw_[xa_[0]] = None
        except SystemExit as e:
            rw_[xa_[0]] = str(e.code)
        finally:
            os.chdir(cwd)
    check("collect: an option spelling the driver rewrites (alias, separate operand) is refused in programs.toml",
          len(rw_) == 5
          and all(m_ and f"give '{k_}' joined" in m_ for k_, m_ in rw_.items() if k_ != "--pedantic-errors")
          # An alias is named with its canonical spelling, not told to join an operand.
          and "give '-pedantic-errors', the spelling lean-cc quotes, not its alias '--pedantic-errors'"
              in (rw_["--pedantic-errors"] or "") and "joined" not in (rw_["--pedantic-errors"] or ""))
    check("collect: the driver's -Werror refusal (with C input yet) is a driver.option refusal, the frontend unblocker",
          p57["results"]["lean-cc"]["-O1"]["status"] == "refused" and p57["other_errors"] == []
          and [d["code"] for d in p57["diagnostics"]] == ["driver.option"]
          and gen.classify("driver.option", p57["diagnostics"][0]["message"], ru46_) == "frontend"
          and collect.option_refusal("lean-cc: '-Werror' is not supported with C input: x", ["-Werror"])
          and collect.option_refusal("lean-cc: '-Werror' is not supported with C input by y", ["-Werror"])
          and not collect.option_refusal("lean-cc: '-Werror' is not supported with C inputs", ["-Werror"]))
    # The verified backend names the setting, not the spelling: '-g' for
    # -g2, -ggdb or -gdwarf-4. That counts when the unit has a -g option,
    # and not otherwise.
    bk_ = ("lean-cc: '-g' is not supported: the verified backend that compiles 'a.c' does not implement it "
           "(docs/DRIVER.md, Code-generation settings)")
    bkv_ = bk_.replace("'-g'", "'-fvisibility=protected'")
    check("collect: the verified backend's refusal in its canonical spelling counts for the option that chose it",
          all(collect.option_refusal(bk_, ["-O1", g_, "-c", "a.c"]) for g_ in ("-g2", "-ggdb", "-gdwarf-4", "-g"))
          and not collect.option_refusal(bk_, ["-O1", "-c", "a.c"])
          and not collect.option_refusal(bk_, ["-O1", "-g2", "-c", "b.c"])
          and collect.option_refusal(bkv_, ["-fvisibility=protected", "a.c"])
          and not collect.option_refusal(bkv_, ["-g", "a.c"])
          and not collect.option_refusal(bk_.replace("verified backend", "other backend"), ["-g2", "a.c"]))
    # A source path with a newline, quoted by the backend's refusal: its
    # two lines are the refusal, matched against the unit's own path.
    bkn_ = bk_.replace("'a.c'", "'d\na.c'")
    check("collect: the backend's refusal quoting a source path with a newline is a terminal refusal",
          collect.terminal_option_refusal(bkn_.split("\n"), ["-ggdb", "-c", "d\na.c"]) == (bkn_, bkn_.split("\n"))
          and collect.terminal_option_refusal(bkn_.split("\n"), ["-ggdb", "-c", "e\na.c"]) is None)
    # The published backend refusal shows the source path whole as
    # display_path does, a quote, a newline and directories and all.
    bkq_ = "/srv/with' quote/sensitive\ndir/a.c"
    bkp_ = collect.publish_option_refusal(bk_.replace("'a.c'", "'" + bkq_ + "'"), ["-ggdb", "-c", bkq_], [])
    check("collect: the published backend refusal redacts the whole source path, quotes and newlines and all",
          bkp_ == bk_[len("lean-cc: "):] and "sensitive" not in bkp_ and "quote" not in bkp_)
    # An argument with a newline: the refusal spans as many lines.
    nl_ = "-fprofile-generate=a\nb"
    _, c53 = run_collect("printf '%s\\n' \"lean-cc: '" + nl_ + "' is not supported: instrumentation is not "
                         "provided\" >&2\nexit 1\n", "c53.json", extra=wc_with_([nl_]))
    # One of the argument's lines looks like a coded diagnostic (even a
    # failure's): it is part of the refusal, not a diagnostic or a failure.
    nl2_ = "-fprofile-generate=a\nx.c:1:2: error: the host preprocessor failed [cpp.failed]"
    _, c54 = run_collect("printf '%s\\n' \"lean-cc: '" + nl2_ + "' is not supported: instrumentation is not "
                         "provided\" >&2\nexit 1\n", "c54.json", extra=wc_with_([nl2_]))
    check("collect: a refused argument's diagnostic-like line is part of the refusal, not a diagnostic or failure",
          c54["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in c54["programs"][0]["diagnostics"]] == ["driver.option"]
          and c54["programs"][0]["other_errors"] == [])
    # An argument whose lines join_refusals would join (a folded-constant
    # refusal's opening and ending): matched as written, before joining.
    nl3_ = ("-fprofile-generate=lean-cc: x: a constant expression overflows (C11 6.6p4) at \n"
            "r; the frontend folded it, so it is outside the verified subset (checked in system headers too) [driver.overflow]\na")
    _, c55 = run_collect("printf '%s\\n' \"lean-cc: '" + nl3_ + "' is not supported: instrumentation is not "
                         "provided\" >&2\nexit 1\n", "c55.json", extra=wc_with_([nl3_]))
    check("collect: a refused argument with lines that join_refusals would join is still a terminal refusal",
          c55["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in c55["programs"][0]["diagnostics"]] == ["driver.option"]
          and c55["programs"][0]["other_errors"] == [])
    check("collect: an option refusal quoting an argument with a newline is a refusal, over its two lines",
          c53["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in c53["programs"][0]["diagnostics"]] == ["driver.option"]
          and c53["programs"][0]["other_errors"] == []
          and collect.terminal_option_refusal(["x", "lean-cc: '-fa", "b' is not supported: y", ""], ["-fa\nb"])
          == ("lean-cc: '-fa\nb' is not supported: y", ["lean-cc: '-fa", "b' is not supported: y"])
          and collect.terminal_option_refusal(["lean-cc: '-fa", "b' is not supported: y", "later"], ["-fa\nb"]) is None)
    check("unblockers: hardening, split DWARF and the backend's -g refusals go to hardening-debug (milestone 11); "
          "its visibility refusal to pic and its other refusals to codegen-settings, not by design",
          gen.classify("driver.option", "'-fstack-protector-strong' is not supported: the hardening options arrive in "
                       "milestone 11, each with its stated guarantee; accepting one now would silently drop the "
                       "protection", ru46_) == "hardening-debug"
          and gen.classify("driver.option", "'-gsplit-dwarf' is not supported: split DWARF (.dwo files) is not "
                           "produced; debug information is milestone 11", ru46_) == "hardening-debug"
          and gen.classify("driver.option", "'-g' is not supported: the verified backend that compiles 'a.c' does "
                           "not implement it (docs/DRIVER.md, Code-generation settings)", ru46_) == "hardening-debug"
          # The backend's other refusals are planned work, not by design.
          and gen.classify("driver.option", "'-fvisibility=protected' is not supported: the verified backend that "
                           "compiles 'a.c' does not implement it (docs/DRIVER.md, Code-generation settings)", ru46_)
          == "pic"
          and gen.classify("driver.option", "'-ffunction-sections' is not supported: the verified backend that "
                           "compiles 'a.c' does not implement it (docs/DRIVER.md, Code-generation settings)", ru46_)
          == "codegen-settings"
          and gen.classify("driver.option", "'-mfoo' is not supported: it changes the ABI", ru46_) == "unsupported")
    check("unblockers: -ftls-model= refusals go to the tls unblocker",
          gen.classify("driver.option", "'-ftls-model=local-exec' is not supported: TLS arrives in milestone 9", ru46_)
          == "tls")
    # The driver's other wording, for an option it does not know.
    _, c51 = run_collect("echo \"lean-cc: unsupported option '-fstrict-flex-arrays=3' (rejected because it may "
                         "change semantics)\" >&2\nexit 1\n", "c51.json", extra=wc_with_(["-fstrict-flex-arrays=3"]))
    _, c52b = run_collect("echo \"lean-cc: '-fPIC' is not supported: position-independent code for shared libraries "
                          "arrives in milestone 6 (code-model slices)\" >&2\nexit 1\n", "c52b.json",
                          extra=wc_with_(["-fPIC"]))
    check("collect: 'unsupported option' is a refusal too; -fPIC's refusal goes to the pic unblocker",
          c51["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in c51["programs"][0]["diagnostics"]] == ["driver.option"]
          and not collect.option_refusal("lean-cc: unsupported option '-fx' (rejected because it may change semantics)",
                                         ["-fy"])
          and c52b["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and gen.classify("driver.option", c52b["programs"][0]["diagnostics"][0]["message"], ru46_) == "pic"
          and gen.classify("driver.option", "'-fpic' is not supported: x", ru46_) == "pic"
          and gen.classify("driver.option", "'-fpie' is not supported: x", ru46_) == "unsupported")
    _, c50g = run_collect("echo \"lean-cc: '-g' is not supported: the verified backend that compiles '$src' does not "
                         "implement it (docs/DRIVER.md, Code-generation settings)\" >&2\nexit 1\n", "c50.json",
                         extra=wc_with_(["-ggdb"]))
    check("collect: a row given -ggdb, refused as '-g' by the verified backend, is refused (driver.option)",
          c50g["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in c50g["programs"][0]["diagnostics"]] == ["driver.option"])
    # The runtime's bounds-check panic: it prints its message, returns a
    # default value, and lean-cc may still exit 0.
    for tag_, msg_ in (("c41", "Error: index out of bounds"),
                       ("c42", "INTERNAL PANIC: unreachable code has been reached"),
                       ("c43", "PANIC: Promise.result!: promise has been dropped without ever being resolved")):
        _, cp_ = run_collect(f'echo {shlex.quote(msg_)} >&2\nexec {host_gcc} "$@"\n', f"{tag_}.json")
        rp_ = cp_["programs"][0]
        check(f"collect: the Lean runtime's {msg_.split(':')[0]!r} panic with exit status 0 is an error, and is published",
              rp_["results"]["lean-cc"]["-O1"]["status"] == "error"
              and any(msg_ in x for x in rp_["other_errors"]))
    check("failure_line: the runtime's bounds messages in full only, and not in a rendered diagnostic",
          collect.failure_line("Error: index out of bounds")
          and collect.failure_line("Error: invalid `String.Pos` at `String.get!`")
          and not collect.failure_line("Error: index out of bounds, said x.c")
          and not collect.failure_line("PANIC: x.c:1:2: error: m [slice.a]"))
    # A level whose executable cannot be started (no #! line: ENOEXEC):
    # recorded as such, and the collection goes on.
    noexec = ('case " $* " in *" -c "*|*" --version "*|*" -O1 "*) exec ' + host_gcc + ' "$@";; esac\n'
              'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
              'printf \'garbage\\n\' > "$out"; chmod +x "$out"\n')
    rc22, c22 = run_collect(f'exec {host_gcc} "$@"\n', "c22.json", gcc_body=noexec,
                            extra=("--levels=-O1,-O2",))
    r22 = c22["programs"][0]["results"]
    check("collect: an executable that cannot be started is recorded as `not started`; the results are written",
          rc22 == 0 and r22["gcc"]["-O1"]["run"] == "reference" and r22["gcc"]["-O2"]["run"] == "not started"
          and "runtime" not in r22["gcc"]["-O2"] and r22["lean-cc"]["-O1"]["run"] == "same"
          and r22["lean-cc"]["-O2"]["run"] == "same")
    # A link that exits 0 but writes nothing: the link failed (unlike c22,
    # whose executable exists but cannot start).
    nolink = ('case " $* " in *" -c "*|*" --version "*|*" -O1 "*) exec ' + host_gcc + ' "$@";; esac\nexit 0\n')
    rc25, c25 = run_collect(f'exec {host_gcc} "$@"\n', "c25.json", gcc_body=nolink,
                            extra=("--levels=-O1,-O2",))
    r25 = c25["programs"][0]["results"]["gcc"]
    check("collect: a link that exits 0 without writing the executable is a failed link, not a compile",
          rc25 == 0 and r25["-O2"]["link"] == "failed" and r25["-O2"]["status"] == "link-failed"
          and "run" not in r25["-O2"] and r25["-O1"]["link"] == "ok" and r22["gcc"]["-O2"]["link"] == "ok"
          and r22["gcc"]["-O2"]["status"] == "ok")
    # A refusal split over two lines by a newline in a #line name
    # (`#line 10 "part\nname.c"`, as lean-cc prints it).
    _, c27 = run_collect('printf \'lean-cc: part\\nname.c:10:31: a %s (or %s) that the program does not evaluate '
                         'at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]\\n\' '
                         '"\'%\'" "\'%=\'" >&2\nexit 1\n', "c27.json")
    p27 = c27["programs"][0]
    check("collect: a driver refusal split by a newline in a #line name is a refusal, with its file and location",
          p27["results"]["lean-cc"]["-O1"]["status"] == "refused" and p27["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line"), d.get("col")) for d in p27["diagnostics"]]
          == [("driver.folded-rem", "part\nname.c", 10, 31)])
    check("join_refusals: only a split rejection is joined; a failure, or a lean-cc line after a complete one, stops it",
          collect.join_refusals(["lean-cc: a", "b: outside the slice (1 reason above)", "x"])
          == ["lean-cc: a\nb: outside the slice (1 reason above)", "x"]
          and collect.join_refusals(["lean-cc: a", "PANIC at X.y X:1:2: b", "c: outside the slice (1 reason above)"])
          == ["lean-cc: a", "PANIC at X.y X:1:2: b", "c: outside the slice (1 reason above)"]
          and collect.join_refusals(["lean-cc: a.c:1:2: error: m [slice.a]", "lean-cc: b: outside the slice (1 reason above)"])
          == ["lean-cc: a.c:1:2: error: m [slice.a]", "lean-cc: b: outside the slice (1 reason above)"]
          and collect.join_refusals(["lean-cc: a: rejected by lean-c-frontend", "lean-cc: b: rejected by lean-c-frontend"])
          == ["lean-cc: a: rejected by lean-c-frontend", "lean-cc: b: rejected by lean-c-frontend"]
          and collect.join_refusals(["lean-cc: note", "other"]) == ["lean-cc: note", "other"])
    # A #line name ending like a whole `driver.bool-init` refusal (its
    # message's last words, RC-1b's) with no located start is a fragment,
    # joined to the located refusal after it (Claude stand-in for Codex
    # round 2 on PR #848).
    check("join_refusals: a #line name ending as a driver.bool-init refusal does is joined",
          collect.join_refusals(["lean-cc: first", "part as another integer object's) [driver.bool-init]",
                                 "lean-cc: other.c:1:2: this token of the initialiser x as another integer object's) [driver.bool-init]"])
          == ["lean-cc: first\npart as another integer object's) [driver.bool-init]\n"
              "lean-cc: other.c:1:2: this token of the initialiser x as another integer object's) [driver.bool-init]"])
    # The same with the name's first line a `lean-cc: ` one (TRACKER.md's
    # form, the `strict` branch; Codex round 10 on PR #848).
    check("join_refusals: a lean-cc: line ending as a driver.bool-init refusal does, with no location, is joined",
          collect.join_refusals(["lean-cc: first as another integer object's) [driver.bool-init]",
                                 "lean-cc: other.c:1:2: this token of the initialiser x as another integer object's) [driver.bool-init]"])
          == ["lean-cc: first as another integer object's) [driver.bool-init]\n"
              "lean-cc: other.c:1:2: this token of the initialiser x as another integer object's) [driver.bool-init]"])
    long_ = ["lean-cc: p"] + [f"q{i}" for i in range(60)] + ["r.c:1:2: outside the slice (1 reason above)"]
    check("join_refusals: no limit on the lines a #line name's newlines split a refusal over (62 here)",
          collect.join_refusals(long_) == ["\n".join(long_)])
    # A #line name `chapter: rejected by lean-c-frontend\nexample.c`: the
    # first fragment is a whole rejection by itself, but the longer one wins.
    _, c33 = run_collect('printf \'lean-cc: chapter: rejected by lean-c-frontend\\nexample.c:17:13: a %s (or %s) that '
                         'the program does not evaluate at run time is outside the verified subset: x (as of sizeof), '
                         'which is discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c33.json")
    check("collect: a refusal whose #line name's first fragment looks like a summary is still the whole refusal",
          c33["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [(d["code"], d.get("file"), d.get("line")) for d in c33["programs"][0]["diagnostics"]]
          == [("driver.folded-rem", "chapter: rejected by lean-c-frontend\nexample.c", 17)]
          and c33["programs"][0]["other_errors"] == [])
    # The misleading ending on a middle line of the name
    # (`a\nchapter: rejected by lean-c-frontend\nexample.c`): the last ending wins.
    _, c34 = run_collect('printf \'lean-cc: a\\nchapter: rejected by lean-c-frontend\\nexample.c:17:13: a %s (or %s) '
                         'that the program does not evaluate at run time is outside the verified subset: x (as of '
                         'sizeof), which is discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c34.json")
    check("collect: a split refusal whose middle line has a rejection's ending is joined to its real end",
          c34["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [(d["code"], d.get("file"), d.get("line")) for d in c34["programs"][0]["diagnostics"]]
          == [("driver.folded-rem", "a\nchapter: rejected by lean-c-frontend\nexample.c", 17)]
          and c34["programs"][0]["other_errors"] == [])
    # The folded constant's refusal names its position (` at NAME:L:C`)
    # after its known opening: a `#line` name there may hold a failure's
    # text before a newline (`a: error: y [cpp.failed]\nb`), or a line
    # of its own that looks like one, or one that begins `lean-cc: `
    # (`alpha\nlean-cc: beta.c`). All are the name's: one refusal.
    fold_ = "; the frontend folded it, so it is outside the verified subset (checked in system headers too) [driver.overflow]"
    for tag_, mid_, name_ in (("c35", ["a: error: y [cpp.failed]"], "a: error: y [cpp.failed]\nb"),
                              ("c36", ["a", "x: error: y [cpp.failed]"], "a\nx: error: y [cpp.failed]\nb"),
                              ("c37", ["alpha"], "alpha\nlean-cc: beta.c")):
        last_ = "lean-cc: beta.c:25:1" if tag_ == "c37" else "b:25:1"
        body_ = ("printf '%s\\n' " + " ".join(shlex.quote(x) for x in (
                 [f"lean-cc: SRC: a constant expression overflows (C11 6.6p4) at {mid_[0]}"] + mid_[1:]
                 + [last_ + fold_])).replace("SRC", "'\"$src\"'") + " >&2\nexit 1\n")
        _, cj_ = run_collect(body_, f"{tag_}.json")
        pj_ = cj_["programs"][0]
        check(f"collect: a folded-constant refusal whose #line name holds {name_!r} is one refusal, not a failure",
              pj_["results"]["lean-cc"]["-O1"]["status"] == "refused" and pj_["other_errors"] == []
              and [(d["code"], d.get("file")) for d in pj_["diagnostics"]]
              == [("driver.overflow", "scripts/tracker/classics/wc.c")]
              and pj_["diagnostics"][0]["message"]
              == f"a constant expression overflows (C11 6.6p4) at {name_}:25:1"
              + fold_.removesuffix(" [driver.overflow]"))
    check("join_refusals: an open folded-constant refusal runs to its ending; a failure before it stays",
          collect.join_refusals(["PANIC at X.y X:1:2: b", "lean-cc: f.c: a constant expression overflows (C11 6.6p4) at a",
                                 "lean-cc: b:1:2" + fold_, "x"])
          == ["PANIC at X.y X:1:2: b",
              "lean-cc: f.c: a constant expression overflows (C11 6.6p4) at a\nlean-cc: b:1:2" + fold_, "x"]
          and collect.join_refusals(["lean-cc: f.c: a constant expression overflows (C11 6.6p4) at a", "b"])
          == ["lean-cc: f.c: a constant expression overflows (C11 6.6p4) at a", "b"])
    # A located refusal whose #line name holds `lean-cc: ` before its last
    # part (`chapter\nlean-cc: part.c`): the incomplete first line is the
    # start of the name, not a message of its own.
    _, c40 = run_collect('printf \'lean-cc: chapter\\nlean-cc: part.c:25:1: a %s (or %s) that the program does not '
                         'evaluate at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]\\n\' '
                         '"\'%\'" "\'%=\'" >&2\nexit 1\n', "c40.json")
    p40 = c40["programs"][0]
    check("collect: a located refusal whose #line name holds `lean-cc: ` keeps the whole name",
          p40["results"]["lean-cc"]["-O1"]["status"] == "refused" and p40["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line"), d.get("col")) for d in p40["diagnostics"]]
          == [("driver.folded-rem", "chapter\nlean-cc: part.c", 25, 1)])
    loc_ = ":25:1: a '%' (or '%=') that the program does not evaluate at run time: x (as of sizeof), which is discarded [driver.folded-rem]"
    # The located refusal's last line may itself begin like a runtime
    # panic (`#line 25 "chapter\nPANIC: example.c"`): still the refusal.
    _, c45 = run_collect('printf \'lean-cc: chapter\\nPANIC: example.c:25:1: a %s (or %s) that the program does not '
                         'evaluate at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]\\n\' '
                         '"\'%\'" "\'%=\'" >&2\nexit 1\n', "c45.json")
    p45 = c45["programs"][0]
    check("collect: a located refusal whose #line name's last part looks like a panic is a refusal, not an error",
          p45["results"]["lean-cc"]["-O1"]["status"] == "refused" and p45["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p45["diagnostics"]]
          == [("driver.folded-rem", "chapter\nPANIC: example.c", 25)])
    # A panic-shaped line inside the name (`#line 25
    # "chapter\nPANIC: filename\nexample.c"`): one refusal still.
    _, c51 = run_collect('printf \'lean-cc: chapter\\nPANIC: filename\\nexample.c:25:1: a %s (or %s) that the program '
                         'does not evaluate at run time is outside the verified subset: x (as of sizeof), which is '
                         'discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c51.json")
    p51 = c51["programs"][0]
    check("collect: a located refusal whose #line name holds a panic-shaped middle line is one refusal",
          p51["results"]["lean-cc"]["-O1"]["status"] == "refused" and p51["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p51["diagnostics"]]
          == [("driver.folded-rem", "chapter\nPANIC: filename\nexample.c", 25)])
    # A name whose first part ends like a located refusal
    # (`#line 25 "part (as of sizeof), which is discarded [driver.folded-rem]\nlean-cc: other.c"`):
    # that part has no located start, so it is not a refusal of its own.
    jl_ = collect.join_refusals(["lean-cc: part (as of sizeof), which is discarded [driver.folded-rem]", "lean-cc: other.c" + loc_])
    check("join_refusals: a name fragment with a located refusal's ending but no location joins the refusal",
          jl_ == ["lean-cc: part (as of sizeof), which is discarded [driver.folded-rem]\nlean-cc: other.c" + loc_]
          and collect.driver_refusal(jl_[0])["file"] == "part (as of sizeof), which is discarded [driver.folded-rem]\nlean-cc: other.c"
          and collect.join_refusals(["lean-cc: part (as of sizeof), which is discarded [driver.folded-rem]"])
          == ["lean-cc: part (as of sizeof), which is discarded [driver.folded-rem]"]
          # A whole located refusal before another stays separate.
          and collect.join_refusals(["lean-cc: a.c" + loc_, "lean-cc: b.c" + loc_]) == ["lean-cc: a.c" + loc_, "lean-cc: b.c" + loc_])
    # The function-address refusals (Driver/FnAddr.lean) are located too:
    # a `#line` name holding `:12:3: ` stays the file, and one split by a
    # newline joins its refusal.
    fa_ = (":20:7: the address of 'f', a function with external linkage, taken in a PIC compile (-fpic or -fPIC) "
           "is outside the verified subset (...); to compile it, ..., or compile as a PIE (-fPIE, or the host "
           "compiler's default where that is PIE) rather than with -fpic; a shared library's function's address needs "
           "the GOT, which lean-cc does not emit yet (#859) [driver.fn-addr-pic]")
    fn_ = (":20:7: the address of 'f', a function with external linkage no lean-cc C unit of the link defines, "
           "taken by a unit linked into a non-PIE executable (-no-pie), is outside the verified subset (...) a PIE "
           "takes a shared library's function's "
           "address through the GOT, which lean-cc does not emit yet (#859) [driver.fn-addr-nopie]")
    fa_r = collect.driver_refusal("lean-cc: generated:12:3: section.c" + fa_)
    fn_r = collect.driver_refusal("lean-cc: generated:12:3: section.c" + fn_)
    fa_j = collect.join_refusals(["lean-cc: generated", "part.c" + fa_])
    fn_j = collect.join_refusals(["lean-cc: generated", "part.c" + fn_])
    check("driver_refusal and join_refusals: the function-address refusals are located refusals",
          fa_r["file"] == "generated:12:3: section.c" and fa_r["line"] == 20 and fa_r["code"] == "driver.fn-addr-pic"
          and fn_r["file"] == "generated:12:3: section.c" and fn_r["code"] == "driver.fn-addr-nopie"
          and fa_j == ["lean-cc: generated\npart.c" + fa_] and fn_j == ["lean-cc: generated\npart.c" + fn_]
          and collect.driver_refusal(fa_j[0])["file"] == "generated\npart.c"
          # (Their endings alone, a name's fragment, are no refusal.)
          and collect.join_refusals(["lean-cc: x which lean-cc does not emit yet (#859) [driver.fn-addr-pic]", "lean-cc: b.c" + fa_])
          == ["lean-cc: x which lean-cc does not emit yet (#859) [driver.fn-addr-pic]\nlean-cc: b.c" + fa_])
    jm_ = collect.join_refusals(["lean-cc: first", "part (as of sizeof), which is discarded [driver.folded-rem]", "lean-cc: other.c" + loc_])
    check("join_refusals: a located refusal's ending without a location in the middle of a name is no end",
          jm_ == ["lean-cc: first\npart (as of sizeof), which is discarded [driver.folded-rem]\nlean-cc: other.c" + loc_])
    # A name whose first part ends like a summary (`#line 25 "chapter:
    # rejected by lean-c-frontend\nlean-cc: part.c"`): given the unit, a
    # summary must name it, so this one is the start of the name.
    js_ = ["lean-cc: chapter: rejected by lean-c-frontend", "lean-cc: part.c" + loc_]
    check("join_refusals: given the unit, a summary-shaped fragment that does not name it starts a name",
          collect.join_refusals(js_, "unit.c") == ["\n".join(js_)]
          and collect.driver_refusal("\n".join(js_), "unit.c")["file"]
          == "chapter: rejected by lean-c-frontend\nlean-cc: part.c"
          and collect.join_refusals(["lean-cc: unit.c: rejected by lean-c-frontend", "lean-cc: part.c" + loc_], "unit.c")
          == ["lean-cc: unit.c: rejected by lean-c-frontend", "lean-cc: part.c" + loc_]
          and collect.join_refusals(["lean-cc: a.c" + loc_, "lean-cc: unit.c: outside the slice (1 reason above)"], "unit.c")
          == ["lean-cc: a.c" + loc_, "lean-cc: unit.c: outside the slice (1 reason above)"]
          and collect.join_refusals(js_) == js_)
    # End to end: collect passes the unit it compiles.
    _, c53 = run_collect('for a; do [ "$p" = c ] && s=$a; p=$a; done\n'
                         'printf \'lean-cc: chapter: rejected by lean-c-frontend\\nlean-cc: part.c:25:1: a %s (or %s) that '
                         'the program does not evaluate at run time is outside the verified subset: x (as of sizeof), '
                         'which is discarded [driver.folded-rem]\\nlean-cc: %s: outside the slice (1 reason above)\\n\' "\'%\'" "\'%=\'" "$s" >&2\n'
                         'exit 1\n', "c53.json")
    p53 = c53["programs"][0]
    check("collect: a summary-shaped first part of a #line name stays with its located refusal",
          p53["results"]["lean-cc"]["-O1"]["status"] == "refused" and p53["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p53["diagnostics"]]
          == [("driver.folded-rem", "chapter: rejected by lean-c-frontend\nlean-cc: part.c", 25)])
    # The refusal's last line itself looks like a note (`#line 50
    # "chapter\nlean-cc: example.c:2:3: note: tail.c"`): still its end.
    _, c55 = run_collect('printf \'lean-cc: chapter\\nlean-cc: example.c:2:3: note: tail.c:50:1: a %s (or %s) that the '
                         'program does not evaluate at run time is outside the verified subset: x (as of sizeof), which '
                         'is discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c55.json")
    p55 = c55["programs"][0]
    check("collect: a located refusal whose last line looks like a note keeps the whole name",
          p55["results"]["lean-cc"]["-O1"]["status"] == "refused" and p55["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p55["diagnostics"]]
          == [("driver.folded-rem", "chapter\nlean-cc: example.c:2:3: note: tail.c", 50)])
    # A name whose first part looks like a note, with a panic-shaped
    # middle (`#line 50 "report.c:2:3: note: section\nPANIC: label\nfile.c"`).
    _, c56 = run_collect('printf \'lean-cc: report.c:2:3: note: section\\nPANIC: label\\nfile.c:50:1: a %s (or %s) that '
                         'the program does not evaluate at run time is outside the verified subset: x (as of sizeof), '
                         'which is discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c56.json")
    p56 = c56["programs"][0]
    check("collect: a located refusal whose name begins like a note and holds a panic-shaped line is one refusal",
          p56["results"]["lean-cc"]["-O1"]["status"] == "refused" and p56["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p56["diagnostics"]]
          == [("driver.folded-rem", "report.c:2:3: note: section\nPANIC: label\nfile.c", 50)])
    check("join_refusals: after a rendered lean-cc diagnostic, a real panic before a lean-cc refusal stays separate",
          collect.join_refusals(["lean-cc: report.c:2:3: note: section", "PANIC: label", "lean-cc: file.c" + loc_])
          == ["lean-cc: report.c:2:3: note: section", "PANIC: label", "lean-cc: file.c" + loc_]
          and collect.join_refusals(["lean-cc: r.c:2:3: note: s", "PANIC: x", "lean-cc: c", "PANIC: y", "f.c" + loc_])
          == ["lean-cc: r.c:2:3: note: s", "PANIC: x", "lean-cc: c\nPANIC: y\nf.c" + loc_])
    # A name whose first line looks like a coded failure (`#line 25 "a:
    # error: b [cpp.failed]\nlean-cc: part.c"`): a frontend error cannot
    # come before a located refusal, so it is the name's.
    _, c57 = run_collect('printf \'lean-cc: a: error: b [cpp.failed]\\nlean-cc: part.c:25:1: a %s (or %s) that the program '
                         'does not evaluate at run time is outside the verified subset: x (as of sizeof), which is '
                         'discarded [driver.folded-rem]\\n\' "\'%\'" "\'%=\'" >&2\nexit 1\n', "c57.json")
    p57 = c57["programs"][0]
    check("collect: a located refusal whose name begins like a coded failure is a refusal, not an error",
          p57["results"]["lean-cc"]["-O1"]["status"] == "refused" and p57["other_errors"] == []
          and [(d["code"], d.get("file"), d.get("line")) for d in p57["diagnostics"]]
          == [("driver.folded-rem", "a: error: b [cpp.failed]\nlean-cc: part.c", 25)])
    check("join_refusals: coded failures inside a located refusal's name join it; not before a summary, nor a panic",
          collect.join_refusals(["lean-cc: chapter", "x: error: y [cpp.failed]", "file.c" + loc_])
          == ["lean-cc: chapter\nx: error: y [cpp.failed]\nfile.c" + loc_]
          and collect.join_refusals(["lean-cc: chapter", "x: error: y [cpp.failed]", "lean-cc: file.c" + loc_])
          == ["lean-cc: chapter\nx: error: y [cpp.failed]\nlean-cc: file.c" + loc_]
          and collect.join_refusals(["x.c:1:2: error: m [cpp.failed]", "lean-cc: u.c: rejected by lean-c-frontend"], "u.c")
          == ["x.c:1:2: error: m [cpp.failed]", "lean-cc: u.c: rejected by lean-c-frontend"]
          and collect.join_refusals(["lean-cc: a: error: b [cpp.failed]", "lean-cc: u.c: rejected by lean-c-frontend"], "u.c")
          == ["lean-cc: a: error: b [cpp.failed]", "lean-cc: u.c: rejected by lean-c-frontend"]
          and collect.join_refusals(["lean-cc: a: error: b [cpp.failed]", "PANIC: x", "lean-cc: f.c" + loc_])
          == ["lean-cc: a: error: b [cpp.failed]", "PANIC: x", "lean-cc: f.c" + loc_])
    check("join_refusals: a failure before the refusal's last lean-cc line (a real panic) stays separate",
          collect.join_refusals(["lean-cc: a", "PANIC at M:1:2: x", "lean-cc: chapter", "file.c" + loc_])
          == ["lean-cc: a", "PANIC at M:1:2: x", "lean-cc: chapter\nfile.c" + loc_]
          and collect.join_refusals(["lean-cc: a", "PANIC: x", "lean-cc: chapter", "PANIC: y", "file.c" + loc_])
          == ["lean-cc: a", "PANIC: x", "lean-cc: chapter\nPANIC: y\nfile.c" + loc_]
          and collect.join_refusals(["lean-cc: chapter", "PANIC: filename", "file.c" + loc_])
          == ["lean-cc: chapter\nPANIC: filename\nfile.c" + loc_]
          # Before a line that begins `lean-cc: `, a failure-shaped name
          # fragment reads as a real panic does (docs/TRACKER.md).
          and collect.join_refusals(["lean-cc: chapter", "PANIC: filename", "lean-cc: part.c" + loc_])
          == ["lean-cc: chapter", "PANIC: filename", "lean-cc: part.c" + loc_])
    check("join_refusals: an incomplete lean-cc line runs on through lean-cc lines to a located refusal only, "
          "not to a summary, nor past a lean-cc diagnostic or a failure",
          collect.join_refusals(["lean-cc: a", "lean-cc: b" + loc_]) == ["lean-cc: a\nlean-cc: b" + loc_]
          and collect.join_refusals(["lean-cc: a", "m", "lean-cc: b" + loc_, "x"]) == ["lean-cc: a\nm\nlean-cc: b" + loc_, "x"]
          and collect.join_refusals(["lean-cc: a", "lean-cc: b: outside the slice (1 reason above)"])
          == ["lean-cc: a", "lean-cc: b: outside the slice (1 reason above)"]
          and collect.join_refusals(["lean-cc: a", "lean-cc: b.c:1:2: error: m [slice.a]", "lean-cc: b" + loc_])
          == ["lean-cc: a", "lean-cc: b.c:1:2: error: m [slice.a]", "lean-cc: b" + loc_]
          and collect.join_refusals(["lean-cc: a", "uncaught exception: x", "lean-cc: b" + loc_])
          == ["lean-cc: a", "uncaught exception: x", "lean-cc: b" + loc_]
          and collect.join_refusals(["lean-cc: a: rejected by lean-c-frontend", "lean-cc: b" + loc_])
          == ["lean-cc: a: rejected by lean-c-frontend", "lean-cc: b" + loc_]
          # A warning or a note from a file named `lean-cc: generated.h` is
          # a record of its own, not the start of a refusal's name.
          and collect.join_refusals(["lean-cc: generated.h:3:1: warning: ignoring #pragma [cpp.pragma]",
                                     "lean-cc: b" + loc_])
          == ["lean-cc: generated.h:3:1: warning: ignoring #pragma [cpp.pragma]", "lean-cc: b" + loc_]
          and collect.join_refusals(["lean-cc: a", "lean-cc: generated.h:3:1: note: here", "lean-cc: b" + loc_])
          == ["lean-cc: a", "lean-cc: generated.h:3:1: note: here", "lean-cc: b" + loc_]
          # A note-shaped fragment inside a located refusal's name: the last
          # line does not begin `lean-cc: `, so it is all one refusal.
          and collect.join_refusals(["lean-cc: chapter", "lean-cc: example.c:17:2: note: snippet", "file.c" + loc_])
          == ["lean-cc: chapter\nlean-cc: example.c:17:2: note: snippet\nfile.c" + loc_]
          and collect.join_refusals(["lean-cc: example.c:17:2: note: snippet", "file.c" + loc_])
          == ["lean-cc: example.c:17:2: note: snippet\nfile.c" + loc_])
    # Unmatched openings and incomplete lines, each a scan to the end of
    # the output if done naively.
    for what_, many_ in (("folded-constant openings", ["lean-cc: f.c: a constant expression overflows (C11 6.6p4) at a"]),
                         ("incomplete lean-cc lines", ["lean-cc: a"])):
        many_ = many_ * 20000
        t0_ = time.perf_counter()
        jm_ = collect.join_refusals(many_)
        t1_ = time.perf_counter() - t0_
        check(f"join_refusals: linear with 20000 unmatched {what_} (under 2 s)" + ("" if t1_ < 2 else f": {t1_:.2f} s"),
              jm_ == many_ and t1_ < 2)
    # One long line holding many `: error: ` (a `#error` quoting them):
    # its failure check reads it once.
    long_ = "x.c:1:2: error: #error " + "a: error: b " * 50000 + "[cpp.error]"
    t0_ = time.perf_counter()
    lj_ = collect.join_refusals([long_])
    lf_ = [collect.failure_line(long_), collect.failure_line(long_[:-len("[cpp.error]")] + "[cpp.failed]"),
           collect.failure_line("lean-cc: " + "a: the frontend's preprocessor probe failed: " * 20000 + "x"),
           collect.failure_line("lean-cc: " + "(a bug in lean-cc: x " * 20000),
           collect.failure_line("lean-cc: " + "(a bug in lean-cc: x " * 20000 + ")"),
           collect.failure_line("lean-cc: f.c: (a bug in lean-cc: x\ny)")]
    t1_ = time.perf_counter() - t0_
    check("failure_line: linear on one long line with many `: error: ` (600 KB in under 2 s)"
          + ("" if t1_ < 2 else f": {t1_:.2f} s"), lj_ == [long_] and lf_ == [False, True, False, False, True, True] and t1_ < 2)
    # One long line holding many rendered-diagnostic heads and no ending
    # (an uncoded refusal whose #line name repeats them): DIAG and DIAGLINE
    # read it once.
    for what_, unit_ in (("warning", "f.c:1:2: warning: w "), ("error", "f.c:1:2: error: w "),
                         ("note", "f.c:1:2: note: w\n")):
        long_ = "lean-cc: " + unit_ * 40000 + "x"
        t0_ = time.perf_counter()
        lj_ = collect.join_refusals([long_])
        pd_ = collect.parse_diagnostics(long_ + "\n", lean=True)
        t1_ = time.perf_counter() - t0_
        check(f"join_refusals, parse_diagnostics: linear on one long line of {what_} heads (under 2 s)"
              + ("" if t1_ < 2 else f": {t1_:.2f} s"), lj_ == [long_] and pd_[0] == [] and t1_ < 2)
    # A coded diagnostic whose message holds a long run of spaces (a
    # quoted #error message): read once.
    ws_ = "f.c:1:2: error: #error a" + " " * 200000 + "b [cpp.error]"
    t0_ = time.perf_counter()
    dm_ = collect.DIAG.match(ws_)
    pw_ = collect.parse_diagnostics(ws_ + "\n", lean=True)
    t1_ = time.perf_counter() - t0_
    check("DIAG: linear on a message with a long interior run of whitespace (under 2 s)"
          + ("" if t1_ < 2 else f": {t1_:.2f} s"),
          dm_ is not None and dm_.group("code") == "cpp.error" and dm_.group("msg") == "#error a" + " " * 200000 + "b"
          and dm_.group("file") == "f.c" and dm_.group("line") == "1" and len(pw_[0]) == 1 and t1_ < 2)
    check("DIAG, DIAGLINE: still match a rendered diagnostic at a long line's end",
          collect.DIAGLINE.search("lean-cc: " + "f.c:1:2: warning: w " * 40000 + "[x]")
          and collect.DIAG.match("f.c:1:2: error: m " * 40000 + "[slice.a]").group("code") == "slice.a"
          and collect.DIAGLINE.search("f.c:1:2: note: m\n" * 40000))
    huge_ = ["lean-cc: p"] + [f"q{i}" for i in range(20000)] + ["r.c:1:2: outside the slice (1 reason above)"]
    t0_ = time.perf_counter()
    jh_ = collect.join_refusals(huge_)
    t1_ = time.perf_counter() - t0_
    check("join_refusals: linear in the lines (20002 lines in under 2 s)" + ("" if t1_ < 2 else f": {t1_:.2f} s"),
          jh_ == ["\n".join(huge_)] and t1_ < 2)
    # A refusal whose #line name holds two newlines in a row (`a\n\nb.c`):
    # the blank line is part of it.
    _, c29 = run_collect('printf \'lean-cc: a\\n\\nb.c:10:31: a %s (or %s) that the program does not evaluate '
                         'at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]\\n\' '
                         '"\'%\'" "\'%=\'" >&2\nexit 1\n', "c29.json")
    check("collect: a refusal split over a blank line (a #line name `a\\n\\nb.c`) keeps the whole name",
          c29["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [(d.get("file"), d.get("line")) for d in c29["programs"][0]["diagnostics"]] == [("a\n\nb.c", 10)])
    # A summary split by a newline in the unit's own path (a directory
    # name) is a summary, not a refusal of its own; given a unit with no
    # newline, the driver's summary is on one line.
    sp_ = ["lean-cc: /w/a", "b/wc.c: rejected by lean-c-frontend"]
    check("join_refusals: a driver summary split by a newline in the unit's path is put back together",
          collect.join_refusals(sp_, "/w/a\nb/wc.c") == ["\n".join(sp_)]
          and collect.join_refusals(sp_) == ["\n".join(sp_)]
          and collect.join_refusals(sp_, "/w/wc.c") == sp_)
    _, c32 = run_collect('echo "$src:1:2: error: \'x\' is a string literal [slice.string]" >&2\n'
                         'echo "lean-cc: $src: rejected by lean-c-frontend" >&2\nexit 1\n', "c32.json")
    check("collect: a driver summary adds no refusal of its own",
          c32["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [d["code"] for d in c32["programs"][0]["diagnostics"]] == ["slice.string"]
          and c32["programs"][0]["other_errors"] == [])
    # Clang is run so that no implicit configuration file applies.
    v18_ = ('case "$*" in --version|"--no-default-config --version") echo "clang version 18.1.8"; exit 0;; esac\n')
    want_ = ('case " $* " in *" --no-default-config "*) ;; *) echo "no --no-default-config" >&2; exit 1;; esac\n'
             f'shift; exec {host_gcc} "$@"\n')
    _, c30 = run_collect(f'exec {host_gcc} "$@"\n', "c30.json", clang=("clang", v18_ + want_))
    r30 = c30["programs"][0]["results"].get("clang", {}).get("-O1", {})
    check("collect: Clang 16+ is run with --no-default-config, compile and link",
          r30.get("status") == "ok" and r30.get("run") == "same"
          and c30["compilers"]["clang"].get("flags") == ["--no-default-config"])
    v15_ = 'if [ "$1" = --version ]; then echo "clang version 15.0.7"; exit 0; fi\n'
    # A Clang 16+ whose default configuration file changes what --version
    # prints (-dumpmachine): its version is probed as its builds run it.
    cfgv_ = ('case "$*" in "--no-default-config --version") echo "clang version 18.1.8"; exit 0;; '
             '"--version") echo x86_64-pc-linux-gnu; exit 0;; esac\n')
    _, c38 = run_collect(f'exec {host_gcc} "$@"\n', "c38.json", clang=("clang", cfgv_ + want_))
    r38 = c38["programs"][0]["results"].get("clang", {}).get("-O1", {})
    check("collect: a Clang 16+ is probed with --no-default-config, which its configuration cannot override",
          c38["compilers"]["clang"]["available"] is True and c38["compilers"]["clang"]["version"] == "clang version 18.1.8"
          and r38.get("status") == "ok" and r38.get("run") == "same")
    rej_n_ = ('case " $* " in *" --no-default-config "*) echo "clang: error: unknown argument" >&2; exit 1;; esac\n')
    # A Clang 16+ that reports its version plainly but rejects
    # --no-default-config: not used (every build would need the option).
    _, c44 = run_collect(f'exec {host_gcc} "$@"\n', "c44.json", clang=("clang", rej_n_ + v18_ + f'exec {host_gcc} "$@"\n'))
    check("collect: a Clang 16+ whose --no-default-config probe fails is not used, and the page says why",
          c44["compilers"]["clang"]["available"] is False and "clang" not in c44["programs"][0]["results"]
          and "--no-default-config" in c44["compilers"]["clang"]["note"])
    # A plain-named Clang 15 rejects the option: its plain probe is used.
    rej_ = ('case " $* " in *" --no-default-config "*) echo "clang: error: unknown argument: '
            "'--no-default-config'\" >&2; exit 1;; esac\n")
    _, c39 = run_collect(f'exec {host_gcc} "$@"\n', "c39.json", clang=("clang", rej_ + v15_ + f'exec {host_gcc} "$@"\n'))
    r39 = c39["programs"][0]["results"].get("clang", {}).get("-O1", {})
    check("collect: a plain Clang 15, which rejects --no-default-config, is probed without it and used without it",
          c39["compilers"]["clang"]["version"] == "clang version 15.0.7" and c39["compilers"]["clang"].get("flags") == []
          and r39.get("status") == "ok" and r39.get("run") == "same")
    _, c31 = run_collect(f'exec {host_gcc} "$@"\n', "c31.json",
                         clang=("x86_64-linux-gnu-clang", v15_ + f'exec {host_gcc} "$@"\n'))
    check("collect: a target-prefixed Clang 15 (an implicit configuration it cannot turn off) is not used",
          c31["compilers"]["clang"]["available"] is False and "clang" not in c31["programs"][0]["results"]
          and "implicit" in c31["compilers"]["clang"]["note"])
    check("clang_config_flags: --no-default-config for 16+, nothing for a plain 15, refused otherwise",
          collect.clang_config_flags("/usr/bin/clang-18", "Ubuntu clang version 18.1.8") == (["--no-default-config"], None)
          and collect.clang_config_flags("/usr/bin/clang", "clang version 15.0.7") == ([], None)
          and collect.clang_config_flags("/usr/bin/clang-15", "clang version 15.0.7") == ([], None)
          and collect.clang_config_flags("/x/aarch64-linux-gnu-clang", "clang version 15.0.7")[0] is None
          and collect.clang_config_flags("/usr/bin/clang", "Apple LLVM")[0] is None)
    # CCC_OVERRIDE_OPTIONS, CL and _CL_ set by the caller never reach a compiler.
    seen_ = ('if [ -n "${CCC_OVERRIDE_OPTIONS+x}${CL+x}${_CL_+x}" ]; then echo "PANIC at X.y X:1:2: override seen" >&2; '
             'exit 3; fi\n')
    os.environ.update(CCC_OVERRIDE_OPTIONS="O3", CL="/O2", _CL_="-O3")
    try:
        _, c28 = run_collect(seen_ + f'exec {host_gcc} "$@"\n', "c28.json", gcc_body=seen_ + f'exec {host_gcc} "$@"\n')
    finally:
        for v_ in ("CCC_OVERRIDE_OPTIONS", "CL", "_CL_"):
            os.environ.pop(v_, None)
    r28 = c28["programs"][0]["results"]
    check("collect: clears CCC_OVERRIDE_OPTIONS, CL and _CL_ before running the compilers (as bench/run.py does)",
          r28["gcc"]["-O1"]["status"] == "ok" and r28["lean-cc"]["-O1"]["status"] == "ok"
          and r28["lean-cc"]["-O1"]["run"] == "same")
    # A lean-cc link that panics but exits 0 with a runnable executable.
    _, c26 = run_collect('case " $* " in *" -c "*|*" --version "*) ;; *) echo "PANIC at X.y X:1:2: link" >&2;; esac\n'
                         f'exec {host_gcc} "$@"\n', "c26.json")
    r26 = c26["programs"][0]["results"]["lean-cc"]["-O1"]
    check("collect: a lean-cc link that reports a panic has failed, even with an executable; the panic is kept",
          r26["link"] == "failed" and r26["status"] == "link-failed" and "run" not in r26
          and any("PANIC at X.y" in x for x in c26["programs"][0]["other_errors"]))
    # A lean-cc link refused by the non-PIE guard (Driver/FnAddr.lean,
    # linkNoPieRefusal): a refusal with its code, credited to got.
    nopie_ = ("lean-cc: wc.c:5:3: the address of 'putchar', a function with external linkage no lean-cc C unit of "
              "the link defines, taken by a unit linked into a non-PIE executable (-no-pie), is outside the verified "
              "subset (...) a PIE takes a shared library's function's address through the GOT, which lean-cc does not "
              "emit yet (#859) [driver.fn-addr-nopie]")
    _, c41 = run_collect('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
                         f'echo "{nopie_}" >&2; exit 1\n', "c41.json")
    p41 = c41["programs"][0]
    r41 = p41["results"]["lean-cc"]["-O1"]
    d41 = [d for d in p41.get("diagnostics", []) if d.get("code") == "driver.fn-addr-nopie"]
    check("collect: a lean-cc link that ends in a coded driver refusal (the non-PIE guard) is a refusal, its code kept and credited to got",
          r41["link"] == "failed" and r41["status"] == "refused" and len(d41) == 1 and d41[0].get("line") == 5
          and not any(nopie_ in x for x in p41.get("other_errors", []))
          and set(gen.reasons(p41, gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))[1]))
          == {"got"})
    # ... and one whose location a `#line` name holding a newline split
    # (C17 6.10.4): the refusal read from the joined record, and neither
    # piece kept under the other messages.
    nopie2_ = nopie_.replace("lean-cc: wc.c:5:3: ", "", 1)
    _, c42 = run_collect('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
                         f'echo "lean-cc: generated" >&2; echo "part.c:5:3: {nopie2_}" >&2; exit 1\n', "c42.json")
    p42 = c42["programs"][0]
    d42 = [d for d in p42.get("diagnostics", []) if d.get("code") == "driver.fn-addr-nopie"]
    check("collect: a link refusal a #line name split over lines is one refusal, and no piece of it is another message",
          p42["results"]["lean-cc"]["-O1"]["status"] == "refused" and len(d42) == 1 and d42[0].get("line") == 5
          and not any("generated" in x or "part.c:5:3" in x for x in p42.get("other_errors", [])))
    # ... and one whose second piece looks like a panic (`#line 5
    # "generated\nPANIC: worker.c"`): the record is read first, so it is
    # still the refusal, not a failure of the link.
    _, c43 = run_collect('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
                         f'echo "lean-cc: generated" >&2; echo "PANIC: worker.c:5:3: {nopie2_}" >&2; exit 1\n',
                         "c43.json")
    p43 = c43["programs"][0]
    d43 = [d for d in p43.get("diagnostics", []) if d.get("code") == "driver.fn-addr-nopie"]
    check("collect: a split link refusal whose second piece looks like a panic is still the refusal",
          p43["results"]["lean-cc"]["-O1"]["status"] == "refused" and len(d43) == 1
          and not any("worker.c" in x for x in p43.get("other_errors", [])))
    # A replayed unit's failure the link wraps, quoting another code (an
    # overflow refusal, or a nested hidden-library one): a failed link,
    # not a refusal, and the failure kept among the other messages
    # (fn-ptr F3a's twenty-sixth review).
    for tag, quoted in (("overflow", "lean-cc: wc.c: an arithmetic overflow check is outside the verified subset "
                                     "(...) [driver.overflow]"),
                        ("hidden", "lean-cc: wc.c: memset would be hidden (...) [driver.hidden-library]"),
                        ("nopie", "lean-cc: wc.c:5:3: the address of 'putchar', a function with external linkage this "
                                  "unit only declares, taken in a non-PIE compile, is outside the verified subset "
                                  "(...) [driver.fn-addr-nopie]")):
        wrapped = f"lean-cc: wc: the unit wc.c (compiled in /x) cannot be recompiled for the linked-image check: {quoted}"
        _, cw = run_collect('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
                            f'echo "{wrapped}" >&2; exit 1\n', f"cw-{tag}.json")
        pw = cw["programs"][0]
        rw = pw["results"]["lean-cc"]["-O1"]
        check(f"collect: a link that wraps a replayed unit's quoted [{tag}] refusal has failed, not refused, the failure kept",
              rw["link"] == "failed" and rw["status"] == "link-failed"
              and not [x for x in pw.get("diagnostics", []) if x.get("unit") == "link"]
              and any("cannot be recompiled" in x for x in pw.get("other_errors", [])))
    # An executable that removes itself: the checked run passes, the first timed run cannot start.
    gone = ('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
            'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
            'printf \'#!/bin/sh\\nrm -f "$0"\\necho a\\n\' > "$out"; chmod +x "$out"\n')
    rc23, c23 = run_collect(f'exec {host_gcc} "$@"\n', "c23b.json", gcc_body=gone)
    r23 = c23["programs"][0]["results"]["gcc"]["-O1"]
    check("collect: a timed run that cannot start gives no time (`not started`), and the results are written",
          rc23 == 0 and r23["run"] == "unstable" and r23["runtime"]["failed"] == "not started")
    # A unit whose displayed name holds `: `: an uncaught exception's
    # line is still kept ahead of the message cap.
    pdir = os.path.join(work, "colon")
    os.makedirs(pdir)
    shutil.copy(os.path.join(ROOT, "scripts", "tracker", "classics", "wc.c"), os.path.join(pdir, "part: wc.c"))
    ptoml = os.path.join(work, "colon.toml")
    with open(ptoml, "w") as f:
        f.write(f'[[program]]\nname = "wc"\ntitle = "Wc"\nkind = "classic"\nrecord = "repo"\n'
                f'root = "{pdir}"\nsrcs = ["part: wc.c"]\n')
    _, c24 = run_collect("".join(f'echo "lean-cc: note {i}" >&2\n' for i in range(30))
                         + 'echo "uncaught exception: boom" >&2\nexit 3\n', "c24.json",
                         extra=("--levels=-O1", "--programs", ptoml))
    oe24 = c24["programs"][0]["other_errors"]
    check("collect: a failure line keeps its place ahead of the cap when the unit's name holds ': '",
          c24["programs"][0]["results"]["lean-cc"]["-O1"]["status"] == "error"
          and any(x.endswith(": uncaught exception: boom") for x in oe24) and len(oe24) == collect.MAX_OTHER)
    # The crashing programs set a 1-byte core limit first, so that no
    # core-dump helper runs (docs/TESTING.md, *Deliberate crashes and the
    # core-dump helper*); here and below.
    crash = ('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
             'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
             'printf \'#!/bin/sh\\nprlimit --pid $$ --core=1:1\\nkill -SEGV $$\\n\' > "$out"; chmod +x "$out"\n')
    _, c17 = run_collect(f'exec {host_gcc} "$@"\n', "c17.json", gcc_body=crash)
    r17 = c17["programs"][0]["results"]
    check("collect: a run killed by a signal is no reference and is not timed",
          r17["gcc"]["-O1"]["run"] == "crashed" and "runtime" not in r17["gcc"]["-O1"]
          and r17["lean-cc"]["-O1"]["run"] == "no reference")
    # The checked run passes; a timed run is killed by a signal.
    late = ('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
            'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
            'printf \'#!/bin/sh\\nif [ -e ran ]; then prlimit --pid $$ --core=1:1; kill -SEGV $$; fi; : > ran; echo a\\n\' > "$out"; '
            'chmod +x "$out"\n')
    _, c19 = run_collect(f'exec {host_gcc} "$@"\n', "c19.json", gcc_body=late)
    r19 = c19["programs"][0]["results"]["gcc"]["-O1"]
    check("collect: a timed run killed by a signal is reported as crashed, with no time",
          r19["run"] == "unstable" and r19["runtime"]["median"] is None and r19["runtime"]["failed"] == "crashed")
    check("collect: gcc -O1 failing a timed run is no reference for the others",
          c19["programs"][0]["results"]["lean-cc"]["-O1"]["run"] == "no reference"
          and "runtime" not in c19["programs"][0]["results"]["lean-cc"]["-O1"])
    check("run_verdict: a crash is never agreement", collect.run_verdict((-11, b""), (-11, b"")) == "crashed")
    bylevel = ('case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
               'for a; do [ "$prev" = -o ] && out=$a; case $a in -O*) lv=$a;; esac; prev=$a; done\n'
               'printf \'#!/bin/sh\\necho %s\\n\' "$lv" > "$out"; chmod +x "$out"\n')
    _, c18 = run_collect(f'exec {host_gcc} "$@"\n', "c18.json", gcc_body=bylevel, extra=("--levels=-O0,-O1",))
    r18 = c18["programs"][0]["results"]["gcc"]
    check("collect: gcc -O1 is the reference before -O0 runs (-O0's different output is 'differs')",
          r18["-O1"]["run"] == "reference" and r18["-O0"]["run"] == "differs"
          and "runtime" in r18["-O1"] and "runtime" not in r18["-O0"])
    times_ = iter([0.5, 0.1, 0.4, 0.2, 0.3])
    real_run_timed = collect.run_timed
    collect.run_timed = lambda cmd, cwd, stdin=None, env=None: (0, next(times_), b"ok", "")
    try:
        tr = collect.time_runs("x", [], work, None, 5, (0, b"ok"))
    finally:
        collect.run_timed = real_run_timed
    check("time_runs: the median of distinct, unsorted samples, with the samples in run order",
          tr == dict(median=0.3, samples=[0.5, 0.1, 0.4, 0.2, 0.3]))
    rt = wc["results"]["gcc"]["-O1"].get("runtime") or {}
    check("collect: a classic's correct run timed (median of the timed runs, with the samples)",
          isinstance(rt.get("median"), float) and len(rt.get("samples", [])) == 5
          and rt["median"] in rt["samples"] and "runtime" not in wc["results"]["lean-cc"]["-O1"])
    _, c4 = run_collect('echo "lean-cc: $src:3:9: a \'%\' (or \'%=\') that the program does not evaluate at run time '
                        'is outside the verified subset: ... (as of sizeof), which is discarded [driver.folded-rem]" >&2\nexit 1\n',
                        "c4.json")
    c4 = c4["programs"][0]
    check("collect: the driver's coded rejection is a refusal, recorded with its code, its message without it",
          c4["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [(d["code"], d["file"], d["line"]) for d in c4["diagnostics"]]
          == [("driver.folded-rem", "scripts/tracker/classics/wc.c", 3)]
          and not c4["diagnostics"][0]["message"].endswith("]")
          and c4["other_errors"] == []
          and gen.classify("driver.folded-rem", c4["diagnostics"][0]["message"], rules) == "driver")
    # Lua's visibility refusal (#469), coded: the unit is refused under
    # pic; codeless, as #469 first printed it, the row is an error with the
    # line in other_errors (a codeless refusal is a bug, shown, never
    # counted as a refusal).
    _, cv1 = run_collect(f'printf "%s%s\\n" "lean-cc: $src:797:16: " {shlex.quote(VIS_MSG + " [driver.visibility]")} >&2\n'
                         'exit 1\n', "cv1.json")
    _, cv2 = run_collect(f'printf "%s%s\\n" "lean-cc: $src:797:16: " {shlex.quote(VIS_MSG)} >&2\nexit 1\n', "cv2.json")
    cv1, cv2 = cv1["programs"][0], cv2["programs"][0]
    check("collect: a coded driver refusal is a refusal with its code; the same line codeless is an error, shown",
          cv1["results"]["lean-cc"]["-O1"]["status"] == "refused" and cv1["other_errors"] == []
          and [(d["code"], d["line"]) for d in cv1["diagnostics"]] == [("driver.visibility", 797)]
          and gen.classify_all("driver.visibility", cv1["diagnostics"][0]["message"], rules) == ["pic"]
          and cv2["results"]["lean-cc"]["-O1"]["status"] == "error" and cv2["diagnostics"] == []
          and len(cv2["other_errors"]) == 1 and "this visibility attribute" in cv2["other_errors"][0])
    dcol = collect.driver_refusal("lean-cc: part:example.c:3:9: a '%' (or '%=') that the program does not "
                                  "evaluate at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]")
    src_abs = "/home/u/w/src/a.c"
    nested = collect.driver_refusal(
        f"lean-cc: {src_abs}: the check for overflowing constant expressions (C11 6.6p4) could not be completed: "
        "the program depends on the leniency the frontend gives system headers, and elaborated without it, it is "
        "rejected (/usr/include/x.h:3:4: error: bad [type.x]); outside the verified subset [driver.overflow-check]", src_abs)
    check("driver_refusal: the unit's own file-only line keeps a nested diagnostic in its message",
          nested.get("file") == src_abs and "line" not in nested
          and nested["message"].startswith("the check for overflowing")
          and "(/usr/include/x.h:3:4: error: bad [type.x])" in nested["message"])
    dloc = collect.driver_refusal("lean-cc: report:12:3: label.c:7:14: a '%' (or '%=') that the program does not "
                                  "evaluate at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]")
    check("driver_refusal: a #line name holding a location-like ':12:3: ' keeps the whole name and the last location",
          (dloc.get("file"), dloc.get("line"), dloc.get("col")) == ("report:12:3: label.c", 7, 14)
          and dloc["message"].startswith("a '%' (or '%=')"))
    dpre = collect.driver_refusal(f"lean-cc: {src_abs}: gen.c:7:14: a '%' (or '%=') that the program does not "
                                  "evaluate at run time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]",
                                  src_abs)
    check("driver_refusal: a located refusal whose #line name begins with the unit's path and ': ' keeps its coordinates",
          (dpre.get("file"), dpre.get("line"), dpre.get("col")) == (f"{src_abs}: gen.c", 7, 14)
          and dpre["message"].startswith("a '%' (or '%=')"))
    dempty = collect.driver_refusal("lean-cc: :20:14: a '%' (or '%=') that the program does not evaluate at run "
                                    "time is outside the verified subset: x (as of sizeof), which is discarded [driver.folded-rem]")
    check("driver_refusal: an empty #line name keeps the coordinates, and is shown as such",
          (dempty.get("file"), dempty.get("line"), dempty.get("col")) == ("", 20, 14)
          and collect.display_path("", roots) == "" and gen.location(dempty) == ":20:14")
    dsp = collect.driver_refusal("lean-cc: part: example.c:7:2: a constant expression overflows (C11 6.6p4); x")
    check("driver_refusal: a file name with ': ' (#line) keeps its coordinates",
          (dsp.get("file"), dsp.get("line"), dsp.get("col")) == ("part: example.c", 7, 2)
          and dsp["message"].startswith("a constant expression"))
    check("driver_refusal: a file name with a colon keeps its coordinates",
          (dcol.get("file"), dcol.get("line"), dcol.get("col")) == ("part:example.c", 3, 9)
          and dcol["message"].startswith("a '%'")
          and collect.driver_refusal("lean-cc: a.c: a constant expression overflows (C11 6.6p4); x")
          == dict(code="driver.refusal", file="a.c", message="a constant expression overflows (C11 6.6p4); x"))
    _, c20 = run_collect('echo "lean-cc: $src: a constant expression overflows (C11 6.6p4); the frontend folded it, '
                         'so it is outside the verified subset [driver.overflow]" >&2\nexit 1\n', "c20.json")
    c20 = c20["programs"][0]
    with open(rpath, "w") as f:
        json.dump(dict(results, programs=[c20]), f)
    out7 = os.path.join(work, "site7")
    gen.main(["--results", rpath, "--out", out7])
    pg7 = open(os.path.join(out7, "p", "wc.html"), encoding="utf-8").read()
    check("collect/generate: a file-only driver refusal is shown with its file alone, no empty coordinates",
          c20["results"]["lean-cc"]["-O1"]["status"] == "refused"
          and [(d["code"], d["file"], d.get("line")) for d in c20["diagnostics"]]
          == [("driver.overflow", "scripts/tracker/classics/wc.c", None)]
          and "<code>scripts/tracker/classics/wc.c</code>" in pg7 and "wc.c:" not in pg7
          and gen.location(dict(file="a.c", line=1, col=2)) == "a.c:1:2" and gen.location(dict(file="a.c")) == "a.c"
          and gen.location({}) == "")
    # gcc's program hangs: its run times out, so there is no reference.
    old_timeout = collect.TIMEOUT
    collect.TIMEOUT = 3
    try:
        _, c5 = run_collect(f'exec {host_gcc} "$@"\n', "c5.json",
                            gcc_body='case " $* " in *" -c "*|*" --version "*) exec ' + host_gcc + ' "$@";; esac\n'
                            'for a; do [ "$prev" = -o ] && out=$a; prev=$a; done\n'
                            'printf "#!/bin/sh\\nexec sleep 30\\n" > "$out"; chmod +x "$out"\n')
    finally:
        collect.TIMEOUT = old_timeout
    c5 = c5["programs"][0]["results"]
    check("collect: a gcc run that times out is no reference, and the completed lean-cc run is not 'same'",
          c5["gcc"]["-O1"]["run"] == "timeout" and c5["lean-cc"]["-O1"]["run"] == "no reference")

    # A program lean-cc fails on (an error) adds nothing to the refusal tables.
    r_err = dict(results, programs=[dict(results["programs"][1], name="broken", title="Broken",
                                         results={"lean-cc": {"-O1": dict(status="error", units={})}},
                                         diagnostics=[], other_errors=["lean-cc: internal error: x"])])
    with open(rpath, "w") as f:
        json.dump(r_err, f)
    out3 = os.path.join(work, "site3")
    gen.main(["--results", rpath, "--out", out3])
    idx3 = open(os.path.join(out3, "index.html"), encoding="utf-8").read()
    pg3 = open(os.path.join(out3, "p", "broken.html"), encoding="utf-8").read()
    check("generate: an error is shown as such and is not a refusal reason",
          ">0 refused<" in idx3 and ">1 other<" in idx3 and "u-unclassified" not in idx3
          and "Why lean-cc refuses it" not in pg3 and "internal error: x" in pg3)
    check("collect: the clang columns marked unavailable with a note",
          cj["compilers"]["clang"]["available"] is False and cj["compilers"]["clang"].get("note"))

    # bench/run.py results: keys by compiler and level; size-only files give sizes only.
    b = gen.load_bench(benchfiles)
    check("load_bench: gcc -O0 and -O1 timed, -Os sizes",
          {("gcc", "-O0"), ("gcc", "-O1"), ("gcc", "-Os")} <= set(b)
          and b[("gcc", "-O1")]["runtime"] and not b[("gcc", "-Os")]["runtime"])
    check("bench_key: -O is -O1, no -O flag is -O0, -Og and -Ofast are not shown",
          gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=["-O"], ldflags=[])) == ("gcc", "-O1")
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=[], ldflags=[])) == ("gcc", "-O0")
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=["-O2", "-Og"], ldflags=[])) is None
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=["-Ofast"], ldflags=[])) is None)
    check("bench_key: a compiler command with arguments (flags outside cflags) is not shown",
          gen.bench_key(dict(cc="gcc -fno-inline", cc_argv=["gcc", "-fno-inline"], cflags=["-O1"])) is None
          and gen.bench_key(dict(cc="gcc", cflags=["-O1"])) is None)
    with open(os.path.join(ROOT, "bench", "results", "gcc-O1.json")) as f:
        g1 = json.load(f)
    # As a file of an older bench/run.py records it (only the compiler
    # option variables removed): the Lua and search-path cases below add
    # what they need.
    g1["protocol"]["unset_env"] = list(br.UNSET_ENV)
    g1["host"].pop("note", None)  # (the note's own cases are below)

    def variant(**kw):
        d_ = json.loads(json.dumps(g1))
        d_.update(cc="lean-cc", cc_version="lean-cc 0.1.0")
        for k, v in kw.items():
            if k == "host":
                d_["host"].update(v)
            else:
                d_[k] = v
        return d_

    def bset_of(*files):
        paths = []
        for i, d_ in enumerate(files):
            path = os.path.join(work, f"v{i}.json")
            with open(path, "w") as f:
                json.dump(d_, f)
            paths.append(path)
        return gen.load_bench(benchfiles + paths)
    base_key, lean_key = ("gcc", "-O1"), ("lean-cc", "-O1")
    # --- bench_sized (programs.toml): bench-sized builds of a row's source --
    check("bench_sized: programs.toml links each bench-sized classic (bench/run.py CLASSIC_SIZED) to its own row",
          gen.load_bench_sized() == {n_: [n_] for n_ in br.CLASSIC_SIZED} and len(br.CLASSIC_SIZED) == 24)
    bs_rows_ = os.path.join(work, "bs-programs.toml")

    def bs_load_(row_):
        with open(bs_rows_, "w", encoding="utf-8") as f:
            f.write('[[program]]\nname = "rgb"\ntitle = "t"\nkind = "classic"\nrecord = "repo"\n'
                    'root = "scripts/tracker/classics"\nsrcs = ["rgb.c"]\nlink = true\nrun = true\n' + row_)
        try:
            return gen.load_bench_sized(bs_rows_)
        except gen.DataError as e:
            return str(e)
    bs_err_ = {k_: bs_load_(v_) for k_, v_ in (
        ("ok", 'bench_sized = ["rgb"]\n'), ("unknown", 'bench_sized = ["no-such-workload"]\n'),
        ("other source", 'bench_sized = ["words"]\n'), ("also bench", 'bench_sized = ["rgb"]\nbench = ["rgb"]\n'),
        ("not a list", 'bench_sized = "rgb"\n'), ("empty", "bench_sized = []\n"))}
    check("bench_sized: a name bench/run.py's table does not have is a data error, as are a workload of another "
          "source, a row that also has bench, and a value that is not a non-empty list of names",
          bs_err_["ok"] == {"rgb": ["rgb"]}
          and "bench_sized names no-such-workload, not a bench/run.py workload" in bs_err_["unknown"]
          and "workload words is not a build of the row's own repository source" in bs_err_["other source"]
          and "has both bench and bench_sized" in bs_err_["also bench"]
          and all("is not a list of workload names" in bs_err_[k_] for k_ in ("not a list", "empty")))
    # A row with a theorem and bench_sized: its own build keeps the theorem,
    # and its ratios are the bench-sized workload's, labelled with its
    # defines (index and program page).
    bs_prog_ = theoremrows.programs(os.path.join(ROOT, "scripts", "tracker", "programs.toml"))["rgb"]
    bs_ap_ = collect.Program(bs_prog_, br, "/c/bench")
    bs_defs_, bs_red_ = collect.published_defs(bs_ap_)
    bs_p_ = dict(results["programs"][1], name="rgb", kind="classic", record="repo", bench=[],
                 units=[collect.display_path(x_, bs_ap_.roots) for x_ in bs_ap_.srcs], defs=bs_defs_,
                 defs_redacted=bs_red_, unit_sha256=[collect.file_sha256(x_) for x_ in bs_ap_.srcs],
                 build=bs_ap_.describe())
    bs_thms_ = gen.load_theorems()
    bs_wl_ = {w_["name"]: w_ for w_ in br.WORKLOADS}["rgb"]
    bs_rec_ = dict(g1["workloads"]["fib"], build_id=br.build_id(bs_wl_), args=br.recorded_args(bs_wl_))
    bs_inputs_ = dict(g1["protocol"]["inputs"], repo=br.input_fingerprints()["repo"])
    bs_base_ = dict(g1, workloads={"rgb": bs_rec_}, protocol=dict(g1["protocol"], inputs=bs_inputs_))
    bs_lean_ = variant(workloads={"rgb": dict(bs_rec_, runtime=dict(bs_rec_["runtime"],
                                                                     median=2 * bs_rec_["runtime"]["median"]))},
                       protocol=dict(g1["protocol"], inputs=bs_inputs_))
    bs_bb_ = bset_of(bs_lean_)
    bs_bb_[base_key] = {"runtime": [bs_base_], "size": [bs_base_]}
    bs_out_ = os.path.join(work, "bs-out")
    gen.generate(dict(results, programs=[bs_p_]), bs_bb_, ubs, rules, bs_out_, thms=bs_thms_,
                 sized={"rgb": ["rgb"]})
    with open(os.path.join(bs_out_, "index.html"), encoding="utf-8") as f:
        bs_index_ = f.read()
    with open(os.path.join(bs_out_, "p", "rgb.html"), encoding="utf-8") as f:
        bs_page_ = f.read()
    bs_unsized_ = os.path.join(work, "bs-out-none")
    gen.generate(dict(results, programs=[bs_p_]), bs_bb_, ubs, rules, bs_unsized_, thms=bs_thms_, sized={})
    with open(os.path.join(bs_unsized_, "index.html"), encoding="utf-8") as f:
        bs_index0_ = f.read()
    check("bench_sized: a row with a theorem and a bench-sized workload keeps its theorem (its own build), and "
          "shows the workload's ratio labelled with its defines on the index and its program page; without "
          "bench_sized, the same row and files show no ratio",
          gen.theorem_of(bs_thms_, dict(bs_p_, bench_sized=["rgb"])) is not None
          and gen.bench_ratio(bs_bb_, lean_key, base_key, "rgb", True) == 2.0
          and "bench-sized: -DRGB_REPEAT=33000" in bs_index_ and "2.00×" in bs_index_
          and gen.theorem_cell(gen.theorem_of(bs_thms_, bs_p_), dict(results, programs=[bs_p_]), gen.REPO_URL)
          in bs_index_
          and "Bench-sized workloads" in bs_page_ and "rgb (bench-sized: -DRGB_REPEAT=33000)" in bs_page_
          and "Theorem" in bs_page_
          and "bench-measured-rgb" in bs_index_
          and "bench-sized: -DRGB_REPEAT=33000" not in bs_index0_ and "bench-measured-rgb" not in bs_index0_)
    # The loader's other data errors (each refused row as its own file).
    bs_two_ = ('[[program]]\nname = "rgb2"\ntitle = "t"\nkind = "classic"\nrecord = "repo"\n'
               'root = "scripts/tracker/classics"\nsrcs = ["rgb.c"]\nlink = true\nrun = true\n'
               'bench_sized = ["rgb"]\n')
    bs_plain_ = dict(bs_wl_, name="rgb-plain", defs=[])
    gen.bench_run().WORKLOADS.append(bs_plain_)
    try:
        bs_err2_ = {k_: bs_load_(v_) for k_, v_ in (
            ("twice", 'bench_sized = ["rgb", "rgb"]\n'), ("bench empty", 'bench_sized = ["rgb"]\nbench = []\n'),
            ("defs", 'bench_sized = ["rgb"]\ndefs = ["-DX=1"]\n'),
            ("repo_srcs", 'bench_sized = ["rgb"]\nrepo_srcs = ["scripts/tracker/classics/words.c"]\n'),
            ("own build", 'bench_sized = ["rgb-plain"]\n'), ("two owners", 'bench_sized = ["rgb"]\n' + bs_two_),
            ("row input", 'bench_sized = ["rgb-plain"]\nstdin = "scripts/tracker/classics/wc.input"\n'),
            ("bad srcs", 'bench_sized = ["rgb"]\nargs = true\n'))}
    finally:
        gen.bench_run().WORKLOADS.remove(bs_plain_)
    check("bench_sized: a workload named twice or by two rows, a row with the key bench (even empty) or a "
          "build other than its one source or operands not of their type, and a workload that is the row's own "
          "build and run (an input of the row's alone sizes nothing), are data errors",
          "names a workload twice" in bs_err2_["twice"]
          and "has both bench and bench_sized" in bs_err2_["bench empty"]
          and "its build is not its one source alone (defs)" in bs_err2_["defs"]
          and "its build is not its one source alone (repo_srcs)" in bs_err2_["repo_srcs"]
          and all("is not the row's own build sized by defines, arguments or standard input alone" in bs_err2_[k_]
                  for k_ in ("own build", "row input"))
          and "is not of its type" in bs_err2_["bad srcs"]
          and "bench_sized workload rgb is also rgb's" in bs_err2_["two owners"])
    # Attached only to a collected row of the workload's own source.
    check("bench_sized: a collected row whose recorded unit is another source, or that has a workload of its "
          "own, gets no bench-sized workload",
          gen.sized_row(bs_p_, {"rgb": ["rgb"]})
          and not gen.sized_row(dict(bs_p_, units=["scripts/tracker/classics/words.c"]), {"rgb": ["rgb"]})
          and not gen.sized_row(dict(bs_p_, units=bs_p_["units"] * 2), {"rgb": ["rgb"]})
          and not gen.sized_row(dict(bs_p_, bench=["rgb"]), {"rgb": ["rgb"]}))
    bs_def_ = os.path.join(work, "bs-out-default")
    gen.generate(dict(results, programs=[bs_p_]), bs_bb_, ubs, rules, bs_def_, thms=bs_thms_)
    with open(os.path.join(bs_def_, "index.html"), encoding="utf-8") as f:
        bs_index_def_ = f.read()
    with open(os.path.join(bs_def_, "p", "rgb.html"), encoding="utf-8") as f:
        bs_page_def_ = f.read()
    bs_other_ = os.path.join(work, "bs-out-other")
    gen.generate(dict(results, programs=[dict(bs_p_, units=["scripts/tracker/classics/words.c"])]), bs_bb_, ubs,
                 rules, bs_other_, thms=bs_thms_, sized={"rgb": ["rgb"]})
    with open(os.path.join(bs_other_, "index.html"), encoding="utf-8") as f:
        bs_index_other_ = f.read()
    check("bench_sized: without sized=, generate links programs.toml's bench-sized workloads (the index labels "
          "the ratio, the program page shows it); a row of another recorded unit shows none",
          "bench-sized: -DRGB_REPEAT=33000" in bs_index_def_ and "bench-measured-rgb" in bs_index_def_
          and "2.00×" in bs_page_def_.split("Bench-sized workloads", 1)[-1]
          and "rgb (bench-sized: -DRGB_REPEAT=33000)" in bs_page_def_
          and '<span class="small sized-label">bench-sized: -DRGB_REPEAT=33000</span>' in bs_index_def_
          and "bench-sized: -DRGB_REPEAT=33000" not in bs_index_other_
          and "bench-measured-rgb" not in bs_index_other_)
    with open(os.path.join(ROOT, "scripts", "tracker", "static", "tracker.css"), encoding="utf-8") as f:
        bs_css_ = re.search(r"(?m)^\.sized-label \{([^}]*)\}", f.read())
    check("tracker.css: a bench-sized ratio's label wraps in its ratio cell (the cells are nowrap)",
          bs_css_ is not None and "white-space: normal" in bs_css_.group(1)
          and "overflow-wrap: anywhere" in bs_css_.group(1) and "max-width" in bs_css_.group(1))
    # Files recording a build other than the current table's: the ratio is
    # labelled as such, without the table's sizing.
    bs_bb2_ = {k_: {kd_: [dict(f_, workloads=dict(f_["workloads"], rgb=dict(f_["workloads"]["rgb"],
                                                                           build_id="0" * 64)))
                          if "rgb" in (f_.get("workloads") or {}) else f_ for f_ in fs_]
                    for kd_, fs_ in v_.items()} for k_, v_ in bs_bb_.items()}
    check("bench_sized: a ratio from files recording another build than the table's is labelled as not the "
          "table's sizing",
          gen.ratio_sized_label(bs_bb_, base_key, "rgb", True) == "bench-sized: -DRGB_REPEAT=33000"
          and gen.bench_ratio(bs_bb2_, lean_key, base_key, "rgb", True) == 2.0
          and gen.ratio_sized_label(bs_bb2_, base_key, "rgb", True) == gen.OTHER_BUILD_LABEL
          and gen.ratio_sized_label(bs_bb2_, base_key, "rgb", False) == gen.OTHER_BUILD_LABEL)
    # A runtime needs the same standard input on both sides, and the table's.
    bs_wc_ = {w_["name"]: w_ for w_ in br.WORKLOADS}["wc"]
    bs_wcrec_ = dict(g1["workloads"]["fib"], build_id=br.build_id(bs_wc_), args=br.recorded_args(bs_wc_),
                     stdin=gen.recipe_stdin("wc"))

    def bs_wc_bb_(lean_stdin_, base_stdin_):
        lean_ = variant(workloads={"wc": dict(bs_wcrec_, stdin=lean_stdin_)},
                        protocol=dict(g1["protocol"], inputs=bs_inputs_))
        bb_ = bset_of(lean_)
        bb_[base_key] = {"runtime": [dict(g1, workloads={"wc": dict(bs_wcrec_, stdin=base_stdin_)},
                                          protocol=dict(g1["protocol"], inputs=bs_inputs_))], "size": []}
        return bb_
    bs_one_ = dict(gen.recipe_stdin("wc"), repeat=1)
    check("pair_problem: a runtime needs the same standard input on both sides, and the current table's",
          gen.recipe_stdin("wc") == {"file": "scripts/tracker/classics/wc.input", "repeat": 90000}
          and gen.pair_problem(bs_wc_bb_(gen.recipe_stdin("wc"), gen.recipe_stdin("wc")),
                               lean_key, base_key, "wc", True) is None
          and gen.pair_problem(bs_wc_bb_(bs_one_, gen.recipe_stdin("wc")), lean_key, base_key, "wc", True)
          == "different standard input"
          and gen.pair_problem(bs_wc_bb_(bs_one_, bs_one_), lean_key, base_key, "wc", True)
          == "different standard input"
          and gen.pair_problem(bs_wc_bb_(None, None), lean_key, base_key, "wc", True)
          == "different standard input")
    # A data error in programs.toml's bench_sized: the CLI exits 1 and
    # writes no page.
    bs_res_ = os.path.join(work, "bs-results.json")
    with open(bs_res_, "w", encoding="utf-8") as f:
        json.dump(dict(results, programs=[bs_p_]), f)
    bs_cli_out_ = os.path.join(work, "bs-out-cli")
    bs_saved_ = gen.load_bench_sized

    def bs_bad_(path=None):
        raise gen.DataError("programs.toml: rgb: bench_sized names no-such-workload, not a bench/run.py workload")
    gen.load_bench_sized = bs_bad_
    bs_cerr_ = io.StringIO()
    try:
        with contextlib.redirect_stderr(bs_cerr_), contextlib.redirect_stdout(io.StringIO()):
            bs_rc_ = gen.main(["--results", bs_res_, "--out", bs_cli_out_])
    finally:
        gen.load_bench_sized = bs_saved_
    check("bench_sized: a data error in programs.toml makes generate.py exit 1, naming it, and write no page",
          bs_rc_ == 1 and "bench_sized names no-such-workload" in bs_cerr_.getvalue()
          and not os.path.exists(bs_cli_out_))
    bb = bset_of(variant(host=dict(libc_release=None)))
    bb[base_key] = {"runtime": [dict(g1, host=dict(g1["host"], libc_release=None))], "size": []}
    check("pair_problem: a host field recorded as null on both sides matches nothing",
          gen.pair_problem(bb, lean_key, base_key, "coremark", True) == "host not fully recorded")
    bb = bset_of(variant(cflags=["-O1", "-march=native"]))
    check("pair_problem: flags other than -O must agree",
          gen.pair_problem(bb, lean_key, base_key, "coremark", True) == "different flags")
    bb = bset_of(variant(ldflags=["-static"]))
    check("pair_problem: link flags must agree",
          gen.pair_problem(bb, lean_key, base_key, "coremark", False) == "different flags")
    only_cm = variant(workloads={"coremark": g1["workloads"]["coremark"]})
    only_bg = variant(workloads={"bg-nbody": g1["workloads"]["bg-nbody"]})
    bb = bset_of(only_cm, only_bg)
    check("load_bench: two partial runs of one configuration combine",
          gen.bench_ratio(bb, lean_key, base_key, "coremark", True) == 1.0
          and gen.bench_ratio(bb, lean_key, base_key, "bg-nbody", True) == 1.0)
    failed = variant(workloads={}, failures={"coremark": "WRONG OUTPUT"})
    bb = bset_of(variant(), failed)
    check("bench_file: a later recorded failure supersedes an older success",
          gen.median(bb, lean_key, "coremark") is None
          and gen.bench_ratio(bb, lean_key, base_key, "coremark", True) is None
          and gen.pair_problem(bb, lean_key, base_key, "coremark", True)
          == f"the latest {' '.join(lean_key)} runtime run of the workload failed"
          and gen.bench_ratio(bb, lean_key, base_key, "bg-nbody", True) == 1.0)
    bb = bset_of(variant(protocol=dict(g1["protocol"], inputs=dict(g1["protocol"]["inputs"], manifest_sha256="0" * 64))))
    check("pair_problem: another tests/MANIFEST is other inputs",
          gen.pair_problem(bb, lean_key, base_key, "coremark", True).startswith("different inputs"))
    # Both files with the same placeholder for tests/MANIFEST's digest: no
    # fingerprint, so no ratio.
    for ph_ in ("", "unknown", None, "0" * 63):
        pin_ = dict(g1["protocol"], inputs=dict(g1["protocol"]["inputs"], manifest_sha256=ph_))
        gph_ = json.loads(json.dumps(g1))
        gph_["protocol"] = pin_
        bb = bset_of(variant(protocol=pin_), gph_)
        check(f"pair_problem: matching placeholders ({ph_!r}) for tests/MANIFEST's digest are no fingerprint",
              gen.pair_problem(bb, lean_key, base_key, "coremark", True)
              == "inputs not recorded (no fingerprint of tests/MANIFEST)"
              and gen.bench_ratio(bb, lean_key, base_key, "coremark", True) is None)
    bb = bset_of(variant(protocol=dict(g1["protocol"], inputs=dict(
        g1["protocol"]["inputs"], repo=dict(g1["protocol"]["inputs"]["repo"], **{"bench/lua/tables.lua": "0" * 64})))))
    check("pair_problem: a repository input the workload reads that differs is named, not blamed on tests/MANIFEST, "
          "and does not stop a workload that does not read it",
          gen.pair_problem(bb, lean_key, base_key, "lua-tables", True)
          == "different repository inputs (re-measure with the same bench/lua/tables.lua)"
          and gen.pair_problem(bb, lean_key, base_key, "coremark", True) is None)
    # One file only with a fingerprint of an input the workload does not
    # read: compared; with an include option in the flags, every
    # repository input counts.
    bb = bset_of(variant(protocol=dict(g1["protocol"], inputs=dict(
        g1["protocol"]["inputs"], repo=dict(g1["protocol"]["inputs"]["repo"], **{"bench/libs/bcon-aes.c": "1" * 64})))))
    check("pair_problem: a fingerprint one file has of an input the workload does not read neither stops nor "
          "allows the comparison; with an include option, every repository input is compared",
          gen.pair_problem(bb, lean_key, base_key, "coremark", True) is None
          and gen.pair_problem(bb, lean_key, base_key, "embench-md5sum", True) is None
          and gen.pair_repo_inputs(g1, dict(g1, cflags=["-O1", "-I", "x"]), "coremark") == gen.repo_inputs()
          and gen.pair_repo_inputs(g1, g1, "coremark") == [])
    lua_ue_ = dict(g1["protocol"], unset_env=["CCC_OVERRIDE_OPTIONS", "CL", "_CL_", "LUA_INIT", "LUA_INIT_5_4"])
    bb = bset_of(variant(protocol=lua_ue_))
    bb[base_key] = {"runtime": [g1], "size": []}  # the base without the record
    bb_lua_ok_ = gen.pair_problem(bb, lean_key, base_key, "lua-tables", True)
    bb[base_key] = {"runtime": [dict(g1, protocol=lua_ue_)], "size": []}
    check("pair_problem: a Lua runtime is compared only when both files record Lua's startup variables removed "
          "(sizes and other workloads regardless)",
          bb_lua_ok_ == "Lua's startup code (LUA_INIT) not recorded as removed"
          and gen.pair_problem(bb, lean_key, base_key, "lua-tables", True) is None
          and gen.pair_problem(bset_of(variant(protocol=lua_ue_)), lean_key, base_key, "lua-tables", False) is None
          and gen.pair_problem(bset_of(variant(protocol=lua_ue_)), lean_key, base_key, "coremark", True) is None)
    check("pair_problem: a file whose flags add an include or library search path is not compared (the files "
          "those select are not recorded)",
          all(gen.pair_problem(bset_of(variant(cflags=["-O1", fl_])), lean_key, base_key, "coremark", True)
              == "include or library search flags (the files they select are not recorded)"
              for fl_ in ("-Ibench/libs", "-L/x", "-lfoo"))
          and gen.pair_problem(bset_of(variant(ldflags=["-L/x"])), lean_key, base_key, "coremark", True)
          == "include or library search flags (the files they select are not recorded)")
    bad_ue_ = dict(g1["protocol"], unset_env=5)
    bb = bset_of(variant(protocol=lua_ue_))
    bb[base_key] = {"runtime": [dict(g1, protocol=bad_ue_)], "size": []}
    check("pair_problem: a malformed unset_env is no record of Lua's startup variables removed (not a crash), and "
          "a Clang file with one is not shown",
          gen.pair_problem(bb, lean_key, base_key, "lua-tables", True)
          == "Lua's startup code (LUA_INIT) not recorded as removed"
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=dict(unset_env=5),
                                 cc_version="clang version 18.1.8", cflags=["--no-default-config", "-O2"],
                                 ldflags=[])) is None)
    # The Lua startup rule follows the workload's recipe, not a file's label.
    nosuite_ = json.loads(json.dumps(g1))
    for w_ in nosuite_["workloads"].values():
        w_.pop("suite", None)
    # Both sides lose the label; the control records the variables removed on both.
    bb = bset_of(dict(nosuite_, cc="lean-cc", cc_version="lean-cc 0.1.0"))
    bb[base_key] = {"runtime": [nosuite_], "size": []}
    nosuite_ue_ = dict(nosuite_, protocol=lua_ue_)
    bb_ue_ = bset_of(dict(nosuite_ue_, cc="lean-cc", cc_version="lean-cc 0.1.0"))
    bb_ue_[base_key] = {"runtime": [nosuite_ue_], "size": []}
    check("pair_problem: a Lua workload needs Lua's startup variables recorded removed whatever the files' suite "
          "labels (and with them recorded on both sides, no label is needed)",
          gen.pair_problem(bb, lean_key, base_key, "lua-tables", True)
          == "Lua's startup code (LUA_INIT) not recorded as removed"
          and gen.pair_problem(bb_ue_, lean_key, base_key, "lua-tables", True) is None)
    # Malformed noise evidence of another workload, and a spread no float
    # holds: an explicit reason, not a crash.
    badrt_ = json.loads(json.dumps(g1))
    badrt_["workloads"]["hanoi"]["runtime"] = [1]
    hugesp_ = json.loads(json.dumps(g1))
    hugesp_["workloads"]["hanoi"]["runtime"]["rel_spread"] = 10**400
    for t_, f_ in (("runtime [1]", badrt_), ("spread 10**400", hugesp_)):
        bb = bset_of(dict(f_, cc="lean-cc", cc_version="lean-cc 0.1.0"))
        rg_ = gen.ratio_grade(bb, lean_key, base_key, "fib", True)
        check(f"ratio_grade: another workload's malformed noise evidence ({t_}) is a reason, not a crash",
              "lean-cc -O1: no spread recorded for hanoi" in rg_)
    # A negative spread ((max - min) / median never is), of the compared
    # workload or another, on the new or the base side: no evidence of quiet.
    for wn_ in ("fib", "hanoi"):
        neg_ = json.loads(json.dumps(g1))
        neg_["workloads"][wn_]["runtime"]["rel_spread"] = -0.2
        quiet_ok_ = gen.ratio_grade(bset_of(dict(g1, cc="lean-cc", cc_version="lean-cc 0.1.0")),
                                    lean_key, base_key, "fib", True)
        rg_new_ = gen.ratio_grade(bset_of(dict(neg_, cc="lean-cc", cc_version="lean-cc 0.1.0")),
                                  lean_key, base_key, "fib", True)
        rg_base_ = gen.ratio_grade(bset_of(neg_), lean_key, base_key, "fib", True)
        check(f"ratio_grade: a negative spread of {wn_} is invalid evidence, on either side",
              f"lean-cc -O1: an invalid spread recorded for {wn_} (-0.2)" in rg_new_
              and f"gcc -O1: an invalid spread recorded for {wn_} (-0.2)" in rg_base_
              and not any("invalid spread" in r_ for r_ in quiet_ok_))
    # Sizes: the search-path record counts; host load and noise do not.
    bb = bset_of(variant(host=dict(loadavg_start=[3.0, 3.0, 3.0])))
    bb[base_key] = {"runtime": [], "size": [g1]}  # the base without the record
    rg_size_ = gen.ratio_grade(bb, lean_key, base_key, "fib", False)
    check("ratio_grade: a size ratio is marked for the search-path record alone (not host load or noise)",
          rg_size_ == ["lean-cc -O1: compiler search-path environment not recorded as removed",
                       "gcc -O1: compiler search-path environment not recorded as removed"])
    # A host note alone (a quiet host, low spreads, the search-path record):
    # both a runtime and a size ratio are marked, for the note.
    full_ue_ = dict(g1["protocol"], unset_env=br.UNSET_ENV + br.RUN_UNSET_ENV + br.SEARCH_UNSET_ENV)
    quiet_g1_ = json.loads(json.dumps(g1))
    quiet_g1_.update(protocol=full_ue_, host=dict(g1["host"], loadavg_start=[0.5] * 3, loadavg_end=[1.0] * 3))
    for w_ in quiet_g1_["workloads"].values():
        if isinstance(w_.get("runtime"), dict):
            w_["runtime"]["rel_spread"] = 0.01
    noted_ = dict(quiet_g1_, cc="lean-cc", cc_version="lean-cc 0.1.0",
                  host=dict(quiet_g1_["host"], note="the dev host"))
    bb = bset_of(noted_)
    bb[base_key] = {"runtime": [quiet_g1_], "size": [quiet_g1_]}
    check("ratio_grade: a host note alone marks a runtime and a size ratio, for the note; without it, neither",
          gen.ratio_grade(bb, lean_key, base_key, "fib", True) == ["lean-cc -O1: measured on the dev host"]
          and gen.ratio_grade(bb, lean_key, base_key, "fib", False) == ["lean-cc -O1: measured on the dev host"]
          and gen.ratio_grade(bset_of(dict(noted_, host=quiet_g1_["host"])) | {base_key: bb[base_key]},
                              lean_key, base_key, "fib", True) == [])
    bb = bset_of(variant(protocol={k: v for k, v in g1["protocol"].items() if k != "inputs"}))
    check("pair_problem: a file without input fingerprints says so",
          gen.pair_problem(bb, lean_key, base_key, "coremark", True) == "inputs not recorded")
    norepo_ = {k: v for k, v in g1["protocol"]["inputs"].items() if k != "repo"}
    bb = bset_of(variant(protocol=dict(g1["protocol"], inputs=norepo_)))
    bb[base_key] = {"runtime": [dict(g1, protocol=dict(g1["protocol"], inputs=norepo_))], "size": []}
    check("pair_problem: without the repository inputs' fingerprints (both sides), nothing is compared",
          gen.pair_problem(bb, lean_key, base_key, "coremark", True) == "inputs not recorded")
    one_ = dict(g1["protocol"]["inputs"], repo={k: v for k, v in g1["protocol"]["inputs"]["repo"].items()
                                                if k != "bench/lua/tables.lua"})
    bb = bset_of(variant(protocol=dict(g1["protocol"], inputs=one_)))
    bb[base_key] = {"runtime": [dict(g1, protocol=dict(g1["protocol"], inputs=one_))], "size": []}
    check("pair_problem: both files missing the same fingerprint of a repository input the workload reads compare "
          "nothing, and do not stop a workload that does not read it",
          gen.pair_problem(bb, lean_key, base_key, "lua-tables", True)
          == "inputs not recorded (no fingerprint of bench/lua/tables.lua)"
          and gen.pair_problem(bb, lean_key, base_key, "coremark", True) is None)
    check("bench_key: lean-cc and clang recognised",
          gen.bench_key(dict(cc="/x/lean-cc", cc_argv=["/x/lean-cc"], cflags=["-O1"], ldflags=[])) == ("lean-cc", "-O1")
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=UE_, cc_version="clang version 18.1.8",
                                 cflags=["--no-default-config", "-O2"], ldflags=[])) == ("clang", "-O2"))
    c18_, c15_ = "Ubuntu clang version 18.1.8", "clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.1)"
    check("bench_key: a Clang 16+ file without --no-default-config (an implicit clang.cfg may set -O3) is not labelled",
          gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=UE_, cc_version=c18_, cflags=[], ldflags=[])) is None
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=UE_, cc_version=c18_, cflags=["-O2"], ldflags=[])) is None
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=UE_, cflags=["--no-default-config", "-O2"],
                                 ldflags=[])) is None
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=["--no-default-config", "-O2"], ldflags=[]))
          == ("gcc", "-O2"))
    check("bench_key: Clang 15 (which rejects --no-default-config) is labelled under a plain driver name only",
          gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=UE_, cc_version=c15_, cflags=["-O2"], ldflags=[]))
          == ("clang", "-O2")
          and gen.bench_key(dict(cc="/usr/bin/clang-15", cc_argv=["/usr/bin/clang-15"], protocol=UE_, cc_version=c15_,
                                 cflags=["-O1"], ldflags=[])) == ("clang", "-O1")
          and gen.bench_key(dict(cc="x86_64-linux-gnu-clang", cc_argv=["x86_64-linux-gnu-clang"], protocol=UE_,
                                 cc_version=c15_, cflags=["-O2"], ldflags=[])) is None
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], protocol=UE_, cc_version="clang", cflags=["-O2"], ldflags=[]))
          is None)
    check("bench_key: Clang 15 is judged by the driver it ran (cc_argv), not the shell-quoted --cc string",
          gen.bench_key(dict(cc="'/opt/LLVM 15/bin/clang'", cc_argv=["/opt/LLVM 15/bin/clang"], protocol=UE_,
                             cc_version=c15_, cflags=["-O2"], ldflags=[])) == ("clang", "-O2"))
    check("bench_key: a file that does not record its cflags or ldflags is not labelled (an empty list is)",
          gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], ldflags=[])) is None
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=["-O1"])) is None
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=None, ldflags=[])) is None
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=[], ldflags=[])) == ("gcc", "-O0"))
    check("bench_key: a Clang file from a CL-mode (or other non-GCC-mode) driver is not labelled",
          gen.bench_key(dict(cc="clang-cl", cc_argv=["/usr/bin/clang-cl"], protocol=UE_, cc_version=c18_,
                             cflags=["--no-default-config", "-O2"], ldflags=[])) is None
          and gen.bench_key(dict(cc="clang++", cc_argv=["clang++"], protocol=UE_, cc_version=c18_,
                                 cflags=["--no-default-config", "-O2"], ldflags=[])) is None
          and gen.bench_key(dict(cc="x86_64-linux-gnu-clang-18", cc_argv=["x86_64-linux-gnu-clang-18"], protocol=UE_,
                                 cc_version=c18_, cflags=["--no-default-config", "-O2"], ldflags=[])) == ("clang", "-O2"))
    check("bench_key: a Clang file from a run that did not clear CCC_OVERRIDE_OPTIONS, CL and _CL_ is not labelled",
          gen.bench_key(dict(cc="clang", cc_argv=["clang"], cc_version=c15_, cflags=["-O2"], ldflags=[])) is None
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], cc_version=c15_, cflags=["-O2"], ldflags=[],
                                 protocol=dict(unset_env=[]))) is None
          # A file from before CL mode's CL and _CL_ were cleared too.
          and gen.bench_key(dict(cc="clang", cc_argv=["clang"], cc_version=c15_, cflags=["-O2"], ldflags=[],
                                 protocol=dict(unset_env=["CCC_OVERRIDE_OPTIONS"]))) is None
          and gen.bench_key(dict(cc="gcc", cc_argv=["gcc"], cflags=["-O2"], ldflags=[])) == ("gcc", "-O2"))
    with open(os.path.join(ROOT, "bench", "run.py"), encoding="utf-8") as f:
        runpy_ = f.read()
    check("bench/run.py: clears CCC_OVERRIDE_OPTIONS, CL and _CL_ before any compiler runs, and records them "
          "(protocol.unset_env)",
          'UNSET_ENV = ["CCC_OVERRIDE_OPTIONS", "CL", "_CL_"]' in runpy_
          and 'RUN_UNSET_ENV = ["LUA_INIT", "LUA_INIT_5_4"]' in runpy_
          and "unset_env=UNSET_ENV + RUN_UNSET_ENV + SEARCH_UNSET_ENV," in runpy_
          and re.search(r"def main\(\):\n    for v in UNSET_ENV \+ RUN_UNSET_ENV \+ SEARCH_UNSET_ENV:\n"
                        r"        os\.environ\.pop\(v, None\)\n",
                        runpy_))
    check("other_flags: Clang's --no-default-config, in cflags or ldflags, is not a flag difference from lean-cc's",
          gen.other_flags(dict(cflags=["--no-default-config", "-O2", "-Wall"], ldflags=["--no-default-config"]))
          == gen.other_flags(dict(cflags=["-O1", "-Wall"], ldflags=[])))
    check("compiler_of: the version banner wins over the driver's name; an ambiguous name alone is no compiler",
          gen.compiler_of(dict(cc="lean-cc-clang", cc_version=c18_)) == "clang"
          and gen.compiler_of(dict(cc="cc", cc_version="gcc (GCC) 11.5.0 20240719 (Red Hat 11.5.0-5)")) == "gcc"
          and gen.compiler_of(dict(cc="clang", cc_version="lean-cc 0.1.0")) == "lean-cc"
          and gen.compiler_of(dict(cc="/x/lean-cc", cc_version="unknown")) == "lean-cc"
          and gen.compiler_of(dict(cc="lean-cc-clang", cc_version="unknown")) is None
          and gen.bench_key(dict(cc="lean-cc-clang", cc_argv=["lean-cc-clang"], cc_version=c18_,
                                 cflags=["-O1"], ldflags=[], protocol=UE_)) is None)
    check("fmt_s: a sub-millisecond time is not shown as 0 ms",
          gen.fmt_s(0.0004) == "0.40 ms" and gen.fmt_s(0.25) == "250 ms" and gen.fmt_s(1.5) == "1.50 s")
finally:
    shutil.rmtree(work, ignore_errors=True)

# --- tomlsubset ---------------------------------------------------------------
try:
    import tomllib
except ImportError:
    tomllib = None
for t in ("programs.toml", "unblockers.toml"):
    path = os.path.join(ROOT, "scripts", "tracker", t)
    if tomllib is not None:
        with open(path, "rb") as f:
            check(f"tomlsubset: reads {t} as tomllib does", tomlsubset.load(path) == tomllib.load(f))
    else:
        check(f"tomlsubset: reads {t}", isinstance(tomlsubset.load(path).get("program" if t[0] == "p" else "rule"), list))
check("tomlsubset: values", tomlsubset.loads('[[t]]\na = "x\\"\\u00e9" # c\nb = [1, -2,\n "s",]\nc = true\n')
      == {"t": [dict(a='x"\u00e9', b=[1, -2, "s"], c=True)]})
for bad in ('a = 1\n', '[[t]]\na = 1\na = 2\n', '[t]\n', '[[t]]\na = """x"""\n', '[[t]]\na = 1.5\n',
            '[[t]]\na = "x" y\n', '[[t]]\na = "x\n'):
    check(f"tomlsubset: refuses {bad!r}", raises(lambda: tomlsubset.loads(bad), tomlsubset.TomlError))

# --- Static files: nothing loaded from elsewhere ---------------------------------
for f in gen.STATIC:
    if f.endswith(".css"):
        with open(os.path.join(ROOT, "scripts", "tracker", "static", f), encoding="utf-8") as h:
            css = h.read()
        check(f"static/{f}: no @import and no remote url()",
              "@import" not in css and not re.search(r"url\(\s*['\"]?(https?:)?//", css))

with open(os.path.join(ROOT, "scripts", "tracker", "static", "tracker.css"), encoding="utf-8") as f:
    tcss = f.read()
check("tracker.css: the second header row's first cell is unstuck by a rule more specific than style.css's",
      ".sticky-table thead tr:not(:first-child) th:first-child" in tcss)
# The tables fit the 1200 px content column (measured in headless Chromium
# at 1280 to 1920 px wide): every text column wraps, names and codes
# anywhere if they must, and the numeric columns' padding is tighter.
check("tracker.css: the programs and unblockers tables' text cells wrap, so they fit the content column",
      all(re.search(r"td\." + c + r" \{ white-space: normal;[^}]*min-width: [0-9.]+em;", tcss)
          for c in ("wrap", "tags", "name", "codes"))
      and all(re.search(r"td\." + c + r" \{[^}]*overflow-wrap: anywhere", tcss) for c in ("wrap", "name", "codes"))
      and "table th.num, table td.num { padding-left: 0.5em; padding-right: 0.5em; }" in tcss)

# --- The only-blocker demos through lean-cc (docs/TRACKER.md, Unblockers) ---------
# Every unblocker has a demo, or says why none can exist (no_demo); and,
# through collect.py and lean-cc, each demo is refused at -O1 for its
# witness alone, so that every unblocker with a demo is some program's only
# blocker, and generate.py --check-witnesses passes. A demo that lean-cc
# compiles fails here: its unblocker has landed (retire it from
# unblockers.toml) or needs a new demo. lean-cc is the built one
# (VCC_TRACKER_LEAN_CC, else .lake/build/bin/lean-cc), which tests/run.sh
# and the gate build first.
# Every refusal of the driver's own that says "outside the verified
# subset" is built by Driver.subsetRefusal (Driver/Refusal.lean), which
# ends it with its code, so that it is collected as a refusal with its
# code (a codeless one reaches collect.py as an other error, and its row
# as "error": a bug, not a category; Lua's visibility refusal was one,
# #469). The phrase appears in Driver/ only there (a lint against a
# refusal written without the helper); the helper's codes are
# collect.py's; each is used where it is expected; each has its rule in
# unblockers.toml.
PHRASE_ = "outside the verified subset"
codeless_, uses_ = [], {}
for dirpath_, _, files_ in os.walk(os.path.join(ROOT, "Driver")):
    for fn_ in files_:
        if fn_.endswith(".lean"):
            fp_ = os.path.join(dirpath_, fn_)
            rel_ = os.path.relpath(fp_, ROOT)
            text_ = open(fp_, encoding="utf-8").read()
            if rel_ != os.path.join("Driver", "Refusal.lean"):
                codeless_ += [f"{rel_}:{i_}" for i_, l_ in enumerate(text_.split("\n"), 1) if PHRASE_ in l_]
            for u_ in re.findall(r"\bsubsetRefusal \.([A-Za-z]+)\b", text_):
                uses_[(rel_, u_)] = uses_.get((rel_, u_), 0) + 1
refusal_src_ = open(os.path.join(ROOT, "Driver", "Refusal.lean"), encoding="utf-8").read()
code_names_ = dict(re.findall(r'^  \| \.([A-Za-z]+) => "([a-z0-9-]+)"$', refusal_src_, re.M))
# The refusal codes (14, used at 20 sites): where each code is used, and how
# often.
USES_ = {(os.path.join("Driver", "Frontend.lean"), "overflow"): 2,
         (os.path.join("Driver", "Frontend.lean"), "overflowCheck"): 1,
         (os.path.join("Driver", "Frontend.lean"), "foldedRem"): 1,
         (os.path.join("Driver", "Frontend.lean"), "boolInit"): 1,
         (os.path.join("Driver", "Frontend.lean"), "visibility"): 1,
         (os.path.join("Driver", "Frontend.lean"), "hiddenLibrary"): 1,
         (os.path.join("Driver", "CUnit.lean"), "hiddenLibrary"): 1,
         (os.path.join("Driver", "Frontend.lean"), "hiddenSysdef"): 3,
         (os.path.join("Driver", "Frontend.lean"), "alignofFunction"): 1,
         (os.path.join("Driver", "Frontend.lean"), "alignofAssign"): 1,
         (os.path.join("Driver", "Frontend.lean"), "alignofComma"): 1,
         (os.path.join("Driver", "FnAddr.lean"), "fnAddrPic"): 2,
         (os.path.join("Driver", "FnAddr.lean"), "fnAddrNoPie"): 1}
check("Driver/: 'outside the verified subset' only in Driver/Refusal.lean, whose codes are collect.py's"
      + (f" (outside it: {codeless_})" if codeless_ else "")
      + ("" if uses_ == USES_ else f" (uses: {sorted(uses_.items())})"),
      not codeless_ and code_names_ == {"overflow": "overflow", "overflowCheck": "overflow-check",
                                        "foldedRem": "folded-rem", "boolInit": "bool-init",
                                        "visibility": "visibility", "hiddenLibrary": "hidden-library",
                                        "hiddenSysdef": "hidden-sysdef", "alignofFunction": "alignof-function",
                                        "alignofAssign": "alignof-assign",
                                        "alignofComma": "alignof-comma",
                                        "fnAddrPic": "fn-addr-pic", "fnAddrNoPie": "fn-addr-nopie"}
      and sorted(code_names_.values()) == sorted(collect.DRIVER_REFUSAL_CODES)
      and uses_ == USES_
      and f'{PHRASE_}{{after}} [driver.{{code.name}}]"' in refusal_src_)
ub_rules_ = gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))[1]
dcodes_ = {"driver." + c_ for c_ in collect.DRIVER_REFUSAL_CODES}
# Each code's unblocker, by a rule that names the code (not the `*`
# catch-all) and holds whatever its message (no `match`).
DCODE_UB_ = {"driver.overflow": "driver", "driver.overflow-check": "driver", "driver.folded-rem": "driver",
             "driver.bool-init": "driver", "driver.visibility": "pic", "driver.hidden-library": "pic",
             "driver.hidden-sysdef": "pic", "driver.alignof-function": "gnu-ext",
             "driver.alignof-assign": "gnu-ext",
             "driver.alignof-comma": "driver",
             "driver.fn-addr-pic": "got", "driver.fn-addr-nopie": "got"}


def dcode_rule_ok_(c_):
    r_ = gen.first_rule(c_, "x", ub_rules_)
    codes_ = r_["code"] if r_ is not None and isinstance(r_["code"], list) else [r_ and r_["code"]]
    return (r_ is not None and c_ in codes_ and r_["match"] is None
            and r_["unblocker"] == DCODE_UB_.get(c_))


check("unblockers.toml: each driver code is named by its own rule, under its unblocker"
      + (f" (rules: {sorted(c_ for c_ in dcodes_ if not dcode_rule_ok_(c_))})"
         if not all(dcode_rule_ok_(c_) for c_ in dcodes_) else ""),
      set(DCODE_UB_) == dcodes_ and all(dcode_rule_ok_(c_) for c_ in dcodes_))
# The located refusals of issue #980, composed from Driver/Frontend.lean
# as subsetRefusal prints them, with a `#line` name holding a newline (C17
# 6.10.4) and one holding `:4:8: `: joined into one record, a refusal under
# its code, at the position of the presumed name, not the name's colons.
fe_src_ = open(os.path.join(ROOT, "Driver", "Frontend.lean"), encoding="utf-8").read()
gf_ok_ = True
for ctor_, code_ in (("alignofFunction", "alignof-function"), ("alignofAssign", "alignof-assign")):
    m_ = re.search(r'subsetRefusal \.' + ctor_ + r' \(toString pos\) "((?:[^"\\]|\\.)*)" "((?:[^"\\]|\\.)*)"\)', fe_src_)
    if m_ is None:
        gf_ok_ = False
        continue
    msg_ = m_.group(1) + PHRASE_ + m_.group(2) + f" [driver.{code_}]"
    split_ = ["lean-cc: part", " generated.c:30:10: " + msg_]
    j_ = collect.join_refusals(split_)
    r_ = collect.driver_refusal(j_[0]) if len(j_) == 1 else {}
    c_ = collect.driver_refusal("lean-cc: part:4:8: generated.c:30:10: " + msg_)
    gf_ok_ = (gf_ok_ and j_ == ["\n".join(split_)] and bool(collect.REJECTED.search(j_[0]))
              and r_.get("code") == f"driver.{code_}" and r_.get("file") == "part\n generated.c"
              and r_.get("line") == 30 and r_.get("col") == 10
              and c_.get("file") == "part:4:8: generated.c" and c_.get("line") == 30
              and bool(collect.LOCATED_ONLY_END.search(msg_)))
check("collect: the GNU-fold refusals (#980), under a #line name with a newline or with ':4:8: ', are one "
      "located refusal each, under its code", gf_ok_)
# The overflow check's refusal quotes a located diagnostic (sysvoid.c in
# tests/run.sh, at -std=c17): it is the driver's refusal, under its own
# code, not the quoted diagnostic.
OVC_ = ("lean-cc: sysvoid.c: the check for overflowing constant expressions (C11 6.6p4) could not be completed: "
        "the program depends on the leniency the frontend gives system headers, and elaborated without it, it is "
        "rejected (sysvoid.h:1:13: error: sizeof applied to void [expr.sizeof-incomplete]); outside the verified "
        "subset [driver.overflow-check]")
ovd_, ovo_ = collect.parse_diagnostics(OVC_ + "\n", lean=True)
ovr_ = collect.driver_refusal(OVC_, "sysvoid.c")
check("collect: the overflow check's refusal, quoting a located error, is the driver's refusal under its code",
      ovd_ == [] and ovo_ == [OVC_] and bool(collect.REJECTED.search(OVC_))
      and ovr_["code"] == "driver.overflow-check" and ovr_["message"].startswith("the check for overflowing")
      and ovr_.get("file") == "sysvoid.c" and "line" not in ovr_ and gen.classify_all(ovr_["code"], ovr_["message"], ub_rules_) == ["driver"])
# Lua's refusal as lean-cc prints it now (lobject.h, its LUAI_FUNC
# visibility("internal")) is a refusal, under pic; the same line without
# its code (as before) is not a refusal but an other error, so that its
# row shows "error", never a category.
VIS_ = "lean-cc: lua/unpacked/lua-5.4.9/src/lobject.h:797:16: " + VIS_MSG
vd_ = collect.driver_refusal(VIS_ + " [driver.visibility]")
check("collect: the driver's coded visibility refusal is a refusal under pic; without its code it is not one",
      bool(collect.REJECTED.search(VIS_ + " [driver.visibility]")) and not collect.REJECTED.search(VIS_)
      and (vd_["code"], vd_["file"], vd_["line"], vd_["col"]) == ("driver.visibility", "lua/unpacked/lua-5.4.9/src/lobject.h", 797, 16)
      and vd_["message"] == VIS_MSG
      and gen.classify_all(vd_["code"], vd_["message"], ub_rules_) == ["pic"])
ubs_d_, rules_d_ = gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))
no_demo_ = {u_ for u_, d_ in ubs_d_.items() if "no_demo" in d_}
witnesses_ = {w_ for _, w_ in DEMOS.values()}
check("unblockers.toml: every unblocker has an only-blocker demo or a no_demo reason, never both"
      + ("" if witnesses_ == set(ubs_d_) - no_demo_ else
         f" (no demo: {sorted(set(ubs_d_) - no_demo_ - witnesses_)}; both: {sorted(witnesses_ & no_demo_)})"),
      witnesses_ == set(ubs_d_) - no_demo_ and "unclassified" in no_demo_)
lean_cc_ = os.environ.get("VCC_TRACKER_LEAN_CC") or os.path.join(ROOT, ".lake", "build", "bin", "lean-cc")
if not (os.path.isfile(lean_cc_) and os.access(lean_cc_, os.X_OK) and shutil.which("gcc")):
    check(f"demos through lean-cc: lean-cc ({lean_cc_}) and gcc are there (build lean-cc first)", False)
else:
    ldir_ = tempfile.mkdtemp(prefix="vcc-tracker-lean-demos-")
    try:
        lout_ = os.path.join(ldir_, "results.json")
        try:
            # Bounded in a process group of its own (procgroup.py), its
            # scratch (TMPDIR) under this test's directory, so a timeout
            # leaves neither compilers nor files behind.
            ltmp_ = os.path.join(ldir_, "tmp")
            os.makedirs(ltmp_)
            lr_ = procgroup.run_group([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "collect.py"),
                                       "--lean-cc", lean_cc_, "--gcc", "gcc", "--clang", "none", "--levels=-O1",
                                       "--run-reps", "1", "--only", ",".join(list(DEMOS) + LEAN_OK + LEAN_LIB_OK), "--out", lout_],
                                      3600, input=None, text=True, tmpdir=ltmp_,
                                      taken={signal.SIGTERM, signal.SIGHUP, signal.SIGINT},
                                      env=dict(os.environ, TMPDIR=ltmp_))
            lres_ = None
            if lr_.returncode == 0:
                with open(lout_, encoding="utf-8") as f:
                    lres_ = json.load(f)
        except subprocess.TimeoutExpired:
            lr_, lres_ = None, None
        check("demos through lean-cc: collect.py collects them"
              + ("" if lres_ else f": {(lr_.stderr[-300:] if lr_ else 'timed out')!r}"), lres_ is not None)
        if lres_ is not None:
            lper_, lust_, _ = gen.analyse(lres_, ubs_d_, rules_d_)
            got_ = {p_["name"]: (gen.program_status(p_), sorted(lper_.get(p_["name"], {})))
                    for p_ in lres_["programs"]}
            off_ = {n_: got_.get(n_) for n_, (_, w_) in DEMOS.items() if got_.get(n_) != ("refused", [w_])}
            runs_ = {p_["name"]: p_.get("results", {}).get("lean-cc", {}).get("-O1", {}).get("run")
                     for p_ in lres_["programs"]}
            notok_ = {n_: (got_.get(n_), runs_.get(n_)) for n_ in LEAN_OK
                      if got_.get(n_, ("missing",))[0] != "ok" or runs_.get(n_) != "same"}
            check("demos through lean-cc: the former demos lean-cc now compiles still compile at -O1 and run as gcc's"
                  + ("" if not notok_ else f": {notok_}"), not notok_)
            libbad_ = {n_: (got_.get(n_), runs_.get(n_)) for n_ in LEAN_LIB_OK
                       if got_.get(n_, ("missing",))[0] != "ok" or runs_.get(n_) is not None}
            # fnaddr is refused at its -fPIC compile for the PIC guard alone
            # (driver.fn-addr-pic, once), not for a link's guard, which the
            # same unblocker also takes.
            fa_codes_ = [d_.get("code") for p_ in lres_["programs"] if p_["name"] == "fnaddr"
                         for d_ in p_.get("diagnostics", [])]
            check("demos through lean-cc: fnaddr is refused for driver.fn-addr-pic alone, once"
                  + ("" if fa_codes_ == ["driver.fn-addr-pic"] else f": {fa_codes_}"),
                  fa_codes_ == ["driver.fn-addr-pic"])
            check("demos through lean-cc: the former library-unit demos (trace.c) compile at -O1 with their "
                  "compile-only settings, not run" + ("" if not libbad_ else f": {libbad_}"), not libbad_)
            # vsum (va_arg, varargs-defs PR 2) at every level the tracker
            # runs, not only -O1: each compiles and runs as gcc's.
            vout_ = os.path.join(ldir_, "vsum.json")
            try:
                vr_ = procgroup.run_group([sys.executable, "-I", os.path.join(ROOT, "scripts", "tracker", "collect.py"),
                                           "--lean-cc", lean_cc_, "--gcc", "gcc", "--clang", "none",
                                           "--levels=-O0,-O1,-O2,-O3,-Os", "--run-reps", "1", "--only", "vsum",
                                           "--out", vout_],
                                          3600, input=None, text=True, tmpdir=ltmp_,
                                          taken={signal.SIGTERM, signal.SIGHUP, signal.SIGINT},
                                          env=dict(os.environ, TMPDIR=ltmp_))
                vres_ = None
                if vr_.returncode == 0:
                    with open(vout_, encoding="utf-8") as f:
                        vres_ = json.load(f)
            except subprocess.TimeoutExpired:
                vres_ = None
            vlv_ = {}
            for p_ in (vres_ or {}).get("programs", []):
                if p_["name"] == "vsum":
                    vlv_ = {lv_: (r_.get("status"), r_.get("run"))
                            for lv_, r_ in p_.get("results", {}).get("lean-cc", {}).items()}
            check("demos through lean-cc: vsum compiles and runs as gcc's at -O0, -O1, -O2, -O3 and -Os"
                  + ("" if vlv_ == {lv_: ("ok", "same") for lv_ in ("-O0", "-O1", "-O2", "-O3", "-Os")} else f": {vlv_}"),
                  vlv_ == {lv_: ("ok", "same") for lv_ in ("-O0", "-O1", "-O2", "-O3", "-Os")})
            badw_ = {p_["name"]: p_.get("witness") for p_ in lres_["programs"]
                     if p_.get("witness") != DEMOS.get(p_["name"], (None, None))[1]}
            check("demos through lean-cc: each collected row carries its declared witness"
                  + ("" if not badw_ else f": {badw_}"), not badw_)
            check("demos through lean-cc: each is refused at -O1 for its witness alone"
                  + ("" if not off_ else f": {off_}"), not off_ and sorted(got_) == sorted(list(DEMOS) + LEAN_OK + LEAN_LIB_OK))
            # The general refusal of a call without a prototype, as lean-cc
            # prints it (knr-arity.c), is classified functions: a change of
            # its text cannot move such refusals to unclassified unseen.
            kr_ = subprocess.run([lean_cc_, "-fsyntax-only", os.path.join(ROOT, "tests", "intake", "reject", "knr-arity.c")],
                                 capture_output=True, text=True, timeout=600, env=dict(os.environ, TMPDIR=ltmp_))
            kd_ = [d_ for d_ in collect.parse_diagnostics(kr_.stderr, lean=True)[0] if d_["code"] == "slice.call"]
            check("demos through lean-cc: knr-arity.c's slice.call refusal, as lean-cc prints it, is classified functions"
                  + ("" if kd_ else f": {kr_.stderr[-300:]!r}"),
                  kr_.returncode == 1 and bool(kd_)
                  and all(gen.classify(d_["code"], d_["message"], rules_d_) == "functions" for d_ in kd_))
            # And the refusal of a call without a prototype through a
            # function pointer (knr-indirect.c, Slice.unprotoIndirectMsg)
            # is classified fn-ptr.
            ki_ = subprocess.run([lean_cc_, "-fsyntax-only", os.path.join(ROOT, "tests", "intake", "reject", "knr-indirect.c")],
                                 capture_output=True, text=True, timeout=600, env=dict(os.environ, TMPDIR=ltmp_))
            kid_ = [d_ for d_ in collect.parse_diagnostics(ki_.stderr, lean=True)[0] if d_["code"] == "slice.call"]
            check("demos through lean-cc: knr-indirect.c's slice.call refusal, as lean-cc prints it, is classified fn-ptr"
                  + ("" if kid_ else f": {ki_.stderr[-300:]!r}"),
                  ki_.returncode == 1 and bool(kid_)
                  and all(gen.classify(d_["code"], d_["message"], rules_d_) == "fn-ptr" for d_ in kid_))
            # fn-ptr F3e's live refusals, as lean-cc prints them: the
            # parameter-merge refusal (N2, slice.function) is fn-ptr's,
            # and every refusal of a 23-pointer call through `void (*)()`
            # (its slice.call and bounds.params) is unclassified, the
            # 22-pointer one being admitted.
            for fx_, code_, want_ in (("fnptr-unproto-param-merge", "slice.function", ["fn-ptr"]),
                                      ("fnptr-unproto-many-args", None, ["unclassified"])):
                # The N2 refusal itself (checkProtoParams' message), not
                # only checkRedeclShape's of the same code.
                fr_ = subprocess.run([lean_cc_, "-fsyntax-only", os.path.join(ROOT, "tests", "intake", "reject", fx_ + ".c")],
                                     capture_output=True, text=True, timeout=600, env=dict(os.environ, TMPDIR=ltmp_))
                fd_ = [d_ for d_ in collect.parse_diagnostics(fr_.stderr, lean=True)[0] if code_ is None or d_["code"] == code_]
                n2_ = code_ is None or any("but with different slice types" in d_["message"] for d_ in fd_)
                codes_ = sorted(d_["code"] for d_ in fd_)
                check(f"demos through lean-cc: {fx_}.c's refusals, as lean-cc prints them, are each classified {want_}"
                      + ("" if fd_ else f": {fr_.stderr[-300:]!r}"),
                      fr_.returncode == 1 and bool(fd_) and n2_
                      and (code_ is not None or codes_ == ["bounds.params", "slice.call"])
                      and all(gen.classify_all(d_["code"], d_["message"], rules_d_) == want_ for d_ in fd_))
            nowit_ = sorted(u_ for u_ in ubs_d_ if u_ not in no_demo_ and not lust_[u_]["only"])
            check("demos through lean-cc: every unblocker but those with no_demo is some program's only blocker"
                  + ("" if not nowit_ else f" (none for: {nowit_})"), not nowit_)
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as lerr_:
                lrc_ = gen.main(["--results", lout_, "--out", os.path.join(ldir_, "site"), "--check-witnesses"])
            check(f"demos through lean-cc: generate.py --check-witnesses exits 0 (got {lrc_})"
                  + ("" if lrc_ == 0 else f": {lerr_.getvalue()[-300:]!r}"), lrc_ == 0)
    finally:
        shutil.rmtree(ldir_, ignore_errors=True)

# --- The workflow ------------------------------------------------------------------
wf_path = os.path.join(ROOT, ".github", "workflows", "tracker.yml")
with open(wf_path, encoding="utf-8") as f:
    wf = f.read()
on_block = re.search(r"(?ms)^on:\n(.*?)^\S", wf).group(1)
triggers = re.findall(r"(?m)^  ([a-z_]+):", on_block)
check("tracker.yml: triggered only by CI's completion on main and by hand, on no schedule",
      sorted(triggers) == ["workflow_dispatch", "workflow_run"] and "cron" not in wf
      and "schedule" not in re.sub(r"(?m)#.*$", "", wf)
      and re.search(r"workflows: \[CI\]", on_block) and re.search(r"branches: \[main\]", on_block)
      and re.search(r"types: \[completed\]", on_block))
job_text = {m.group(1): m.group(2) for m in re.finditer(r"(?ms)^  ([a-z][a-z0-9-]*):\n(.*?)(?=^  [a-z][a-z0-9-]*:\n|\Z)",
                                                        wf.split("\njobs:\n", 1)[1])}
cond = re.sub(r"\s+", " ", re.search(r"(?ms)^    if: >-\n(.*?)\n    runs-on:", job_text.get("current", ""))
              .group(1)).strip()
# Each step up to the next (or the next job), less any blank or comment
# lines before it.
newer_steps = {k: [re.sub(r"(?:\n(?: *#.*)?)+\Z", "\n", st)
                   for st in re.findall(r"(?ms)^      - id: newer\n(.*?)(?=^      - |\Z)", v)]
               for k, v in job_text.items()}
check("tracker.yml: one `newer` check, the same in the current, build, ready and deploy jobs (but for FINAL)",
      all(len(newer_steps.get(k, [])) == 1 for k in ("current", "build", "ready", "deploy"))
      and len({re.sub(r"(?m)^          FINAL: \S+\n", "", v[0])
               for k, v in newer_steps.items() if k in ("current", "build", "ready", "deploy")}) == 1)
# Each check reads the revision collected (the CI run's, or a manual run's
# own), as checkout builds and the deploy job's URL records.
REV_ = "${{ github.event.workflow_run.head_sha || github.sha }}"
check("tracker.yml: both checkouts, every `newer` check and the deploy job's URL use the collected revision",
      all(f"          SHA: {REV_}\n" in newer_steps[k][0] and len(re.findall(r"(?m)^ +SHA:", newer_steps[k][0])) == 1
          and "          GH_TOKEN: ${{ github.token }}\n" in newer_steps[k][0]
          and "          REPO: ${{ github.repository }}\n" in newer_steps[k][0]
          and len(re.findall(r"(?m)^ +(GH_TOKEN|REPO):", newer_steps[k][0])) == 2
          # No condition of its own: it runs whenever its job does.
          and not re.search(r"(?m)^ +if:", newer_steps[k][0])
          for k in ("current", "build", "ready", "deploy") if newer_steps.get(k))
      and all(re.search(r"(?m)^      - uses: actions/checkout@[0-9a-f]{40} # \S+\n        with:\n"
                        rf"(?:          [a-z-]+: .*\n)*?          ref: {re.escape(REV_)}\n", job_text.get(k, ""))
              for k in ("build", "stale-prs"))
      and wf.count("ref: ") == 2
      and "github.event.workflow_run.head_sha || github.sha) || '' }}" in job_text.get("deploy", ""))
check("tracker.yml: only an eligible run that the `newer` check passes builds",
      cond == ("github.repository == 'kim-em/lean-verified-c-compiler' && ((github.event_name == "
               "'workflow_dispatch' && github.ref == 'refs/heads/main')"
               " || (github.event_name == 'workflow_run' && github.event.workflow_run.conclusion == "
               "'success'))")
      and "publish: ${{ steps.newer.outputs.publish }}" in job_text["current"]
      and "    needs: current\n    if: needs.current.outputs.publish == 'true'\n" in job_text.get("build", ""))
build_steps = job_text["build"]
check("tracker.yml: the build checks again after generating, and uploads and deploys only then",
      build_steps.index("- id: newer") > build_steps.index("generate.py")
      and re.search(r"- if: steps\.newer\.outputs\.publish == 'true'\n\s+uses: actions/upload-pages-artifact@",
                    build_steps)
      and "publish: ${{ steps.newer.outputs.publish }}" in build_steps
      and "    needs: build\n    if: needs.build.outputs.publish == 'true'\n" in job_text.get("ready", ""))
# A build of a revision not on main must not reach the deploy group, where
# it would replace a pending deploy job.
ready_ = job_text.get("ready", "")
check("tracker.yml: a `ready` job checks again after the upload, outside the deploy group, and gates deploy",
      "concurrency:" not in ready_ and "publish: ${{ steps.newer.outputs.publish }}" in ready_
      and "    needs: ready\n    if: needs.ready.outputs.publish == 'true' && needs.ready.outputs.attempt == "
          "format('{0}', github.run_attempt)\n" in job_text.get("deploy", "")
      # A re-run of the deploy job alone reuses an earlier attempt's
      # verdict: deploy runs only in the attempt in which ready ran.
      and "      attempt: ${{ github.run_attempt }}\n" in ready_
      and list(job_text) == ["current", "build", "stale-prs", "ready", "deploy"])


def job_perms(text):
    """A job's own `permissions:` block, whole: every line after it up to
    the next line indented no deeper than it that is not blank or a
    comment (YAML lets a comment sit at any indentation), blank lines and
    comments left out, each as (scope, level), or the raw line if it is
    not one."""
    m = re.search(r"(?m)^    permissions:[ \t]*\n((?:(?:[ \t]*(?:#.*)?|      .*)\n)*)", text)
    if not m:
        return []
    return [(lambda p_: (p_.group(1), p_.group(2)) if p_ else ln.strip())(
                re.fullmatch(r"      ([a-z-]+): (read|write|none)(?:[ \t]+#.*)?", ln))
            for ln in m.group(1).splitlines() if ln.strip() and not ln.strip().startswith("#")]


deploy_steps = job_text.get("deploy", "")
perms_deploy_ = job_perms(deploy_steps)
# The last check is the step immediately before deploy-pages: no other
# step (configure-pages's API call among them) comes between.
dsteps_ = re.findall(r"(?m)^      - (.*)$", deploy_steps)
check("tracker.yml: the deploy job checks inside its slot, configure-pages first, deploy-pages immediately after",
      0 <= deploy_steps.find("uses: actions/configure-pages@") < deploy_steps.find("- id: newer")
      < deploy_steps.find("uses: actions/deploy-pages@")
      and [d.split(":")[0] for d in dsteps_] == ["uses", "id", "id"]
      and dsteps_[1] == "id: newer" and dsteps_[2] == "id: deployment"
      and re.search(r"- id: deployment\n\s+if: steps\.newer\.outputs\.publish == 'true'\n\s+"
                    r"uses: actions/deploy-pages@", deploy_steps)
      and perms_deploy_ == [("contents", "read"), ("deployments", "read"), ("pages", "write"), ("id-token", "write")])
# The deploy job's environment URL is the record the `newer` check reads
# the page's revision from: the collected revision, and only when
# deploy-pages ran (no page URL otherwise: a skipped deploy step leaves a record with an empty URL, a no-op).
check("tracker.yml: the deploy job's environment URL carries the collected revision, only when deploy-pages ran",
      "      url: ${{ steps.deployment.outputs.page_url && format('{0}?revision={1}', "
      "steps.deployment.outputs.page_url, github.event.workflow_run.head_sha || github.sha) || '' }}\n"
      in deploy_steps and len(re.findall(r"(?m)^ +url:", deploy_steps)) == 1
      # The URL is a child of the environment mapping, beside its name.
      and "    environment:\n      name: github-pages\n      url: ${{ steps.deployment.outputs.page_url" in deploy_steps
      and wf.count("environment=github-pages&per_page=100") == 4)

# The `newer` script itself, run with a stand-in gh that answers each
# endpoint with raw JSON, put through the script's own --jq by jq (as gh
# does), and logs every call; an endpoint it has no answer for is an API
# error, and an answer may also exit nonzero. A revision publishes if it
# is main's head; otherwise only if it is an ancestor of the head and, in
# the deploy job (FINAL), follows the page's revision, read from the
# github-pages deployments. The cases run the deploy job's copy, with
# FINAL=true, or the early jobs' copies with FINAL=false (or all four for
# the head and the not-on-main cases); the identity check above makes the
# copies the same script.
scripts_ = {k: "\n".join(ln[10:] for ln in newer_steps[k][0].split("        run: |\n", 1)[1].splitlines())
            for k in ("current", "build", "ready", "deploy") if len(newer_steps.get(k, [])) == 1}
script_ = scripts_.get("deploy", "")
# Each `newer` step's own keys (any line at the step's indentation, a
# quoted key or a multiline value's first line included) are env, shell
# and run, in that order, and its env mapping is exactly the four
# bindings: a binding moved elsewhere (into a multiline name, say) or a
# condition of its own fails, and the replay below takes FINAL from it.
def step_env_(st_):
    """The env bindings of step ST_ (its text after `- id: newer`), as a
    dict, or None unless its keys are exactly env, shell and run."""
    keys_ = re.findall(r"(?m)^        (\S.*?)\s*:(?:\s|$)", st_)
    m_ = re.match(r"        env:\n((?:          [A-Z_]+: .*\n)+)        shell: bash\n        run: \|\n", st_)
    if keys_ != ["env", "shell", "run"] or not m_:
        return None
    return dict(re.fullmatch(r"          ([A-Z_]+): (.*)", ln).groups() for ln in m_.group(1).splitlines())
envs_ = {k: step_env_(newer_steps[k][0]) for k in ("current", "build", "ready", "deploy")
         if len(newer_steps.get(k, [])) == 1}
finals_ = {k: (v or {}).get("FINAL") for k, v in envs_.items()}
check("tracker.yml newer: FINAL is true in the deploy job only, each step's env is its four bindings, and the "
      "script runs under bash with pipefail",
      finals_ == dict(current="false", build="false", ready="false", deploy="true")
      and all(v is not None and sorted(v) == ["FINAL", "GH_TOKEN", "REPO", "SHA"]
              and v["SHA"] == REV_ and v["GH_TOKEN"] == "${{ github.token }}" and v["REPO"] == "${{ github.repository }}"
              for v in envs_.values()))
jq_ = shutil.which("jq")
check("tracker.yml newer: jq is installed for the stand-in gh (CI installs it)", jq_ is not None)
nb = tempfile.mkdtemp(prefix="vcc-tracker-newer-")
A_, B_, C_, D_ = "a" * 40, "b" * 40, "c" * 40, "d" * 40
RUN_ = "4242"
PAGE_ = "https://o.github.io/r/"
try:
    with open(os.path.join(nb, "gh"), "w") as f:
        f.write('#!/bin/bash\nprintf "%s\\n" "$2" >> "$DATA/calls"\n'
                '[ "$1" = api ] && { [ $# = 2 ] || { [ $# = 4 ] && [ "$3" = --jq ]; }; } || exit 9\n'
                'f="$DATA/$(printf %s "$2" | sha1sum | cut -c1-40)"\n'
                '[ -f "$f.json" ] || exit 1\n'
                'if [ $# = 4 ]; then "$JQ" -r "$4" < "$f.json" || exit 1; else cat "$f.json"; fi\n'
                'exit "$(cat "$f.rc" 2>/dev/null || echo 0)"\n')
    os.chmod(os.path.join(nb, "gh"), 0o755)
    HEAD_ = "repos/o/r/git/ref/heads/main"
    DEPS_ = "repos/o/r/deployments?environment=github-pages&per_page=100"

    def stat_(i):
        return f"repos/o/r/deployments/{i}/statuses?per_page=100"

    def cmp_(x, y):
        return f"repos/o/r/compare/{x}...{y}?per_page=1"

    def cmpj_(base, status, head=None):
        """A compare body BASE...HEAD as GitHub's: for `ahead`, a positive
        ahead_by, no behind_by, the base and merge base BASE; for `behind`,
        HEAD (an ancestor of BASE) the merge base; for `diverged`, another
        commit."""
        by_ = dict(ahead=(3, 0), behind=(0, 2), diverged=(1, 1), identical=(0, 0)).get(status, (0, 0))
        mb_ = base if status in ("ahead", "identical") else head if status == "behind" and head else D_
        return dict(status=status, ahead_by=by_[0], behind_by=by_[1], base_commit=dict(sha=base),
                    merge_base_commit=dict(sha=mb_))

    def st(state, url="", run="17", job="9"):
        """A status as GitHub's (its deployment_url is filled in by world)."""
        return dict(state=state, environment_url=url,
                    log_url=f"https://github.com/o/r/actions/runs/{run}/job/{job}")

    def deployed(rev, run="17"):
        """A real deployment's statuses, newest first, as GitHub records them
        (deployment 8623251648, run 49982878310)."""
        return [st("success", PAGE_ + "?revision=" + rev, run), st("in_progress", "", run),
                st("queued", "", run), st("waiting", "", run)]
    NOOP_ = [st("success"), st("in_progress"), st("queued")]

    def world(head=C_, on_main="ahead", deps=((7, C_, deployed(A_)),), rels=None, rcs=None, sha=B_):
        """The API's answers (endpoint: JSON; None: no answer, an API
        error): main's head, SHA...head's compare status, the deployments
        (id, sha, statuses or None) and page...SHA's compare status for
        each page in RELS (default: A, ahead)."""
        w = {}
        if head is not None:
            w[HEAD_] = dict(ref="refs/heads/main", object=dict(sha=head, type="commit"))
        if on_main is not None:
            w[cmp_(sha, head)] = cmpj_(sha, on_main, head) if isinstance(on_main, str) else on_main
        if deps is not None:
            w[DEPS_] = (deps if isinstance(deps, (str, dict))
                        else [dict(id=i, sha=s, environment="github-pages") for i, s, _ in deps])
            for i, _, sts in (deps if isinstance(deps, (tuple, list)) else ()):
                if sts is not None:
                    w[stat_(i)] = ([dict(dict(deployment_url=f"https://api.github.com/repos/o/r/deployments/{i}"),
                                         **x_) if isinstance(x_, dict) else x_ for x_ in sts]
                                   if isinstance(sts, list) else sts)
        for p_, r_ in (rels if rels is not None else {A_: "ahead"}).items():
            w[cmp_(p_, sha)] = cmpj_(p_, r_, sha) if isinstance(r_, str) else r_
        return dict(answers=w, rcs=rcs or {}, sha=sha)

    last_calls_ = {}

    def newer(w, jobs=None):
        """The scripts' common verdict in world W (JOBS: those whose
        copies run, default all four); if they disagree, each job's."""
        jobs = jobs or ["current", "build", "ready", "deploy"]
        got = {k: newer1(scripts_[k], w, finals_[k] or "", k) for k in jobs}
        vals = set(got.values())
        return vals.pop() if len(vals) == 1 else repr(got)

    calls_seen_ = set()

    def newer1(script, w, final, job):
        """Run SCRIPT, job JOB's copy, in world W with FINAL as its env binds it."""
        data = os.path.join(nb, "data")
        shutil.rmtree(data, ignore_errors=True)
        os.makedirs(data)
        for k, v in w["answers"].items():
            h_ = hashlib.sha1(k.encode()).hexdigest()
            with open(os.path.join(data, h_ + ".json"), "w") as f:
                f.write(v if isinstance(v, str) else json.dumps(v))
            if k in w["rcs"]:
                with open(os.path.join(data, h_ + ".rc"), "w") as f:
                    f.write(str(w["rcs"][k]))
        out_ = os.path.join(nb, "out")
        open(out_, "w").close()
        # As the runner runs a `shell: bash` step (bash --noprofile --norc
        # -eo pipefail), with no stdin, so that no startup file resets PATH.
        r_ = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", script],
                            stdin=subprocess.DEVNULL,
                            env=dict(PATH=nb + os.pathsep + "/usr/bin:/bin", GITHUB_OUTPUT=out_, DATA=data,
                                     JQ=jq_ or "jq", RUNNER_TEMP=nb, REPO="o/r", SHA=w["sha"],
                                     GITHUB_RUN_ID=RUN_, FINAL=final),
                            capture_output=True, check=False)
        calls_ = []
        if os.path.exists(os.path.join(data, "calls")):
            with open(os.path.join(data, "calls")) as f:
                calls_ = f.read().split()
        calls_seen_.update(calls_)
        last_calls_[job] = calls_
        with open(out_) as f:
            return f.read().strip() if r_.returncode == 0 else f"exit {r_.returncode}: {r_.stderr[-300:]!r}"
    T_, F_ = "publish=true", "publish=false"
    ALL_, DEPLOY_, EARLY_ = None, ["deploy"], ["current", "build", "ready"]
    SELF_ = [st("in_progress", "", RUN_, "10"), st("queued", "", RUN_, "10"), st("waiting", "", RUN_, "10")]

    def deps_(rows):
        """World answers with the deployments list replaced by ROWS (raw)."""
        w_ = world(deps=((7, A_, deployed(A_)),), rels={A_: "ahead"})
        return dict(w_, answers=dict(w_["answers"], **{DEPS_: rows}))

    def stat7_(sts, rels=None):
        """World answers with deployment 7's statuses replaced by STS (raw)."""
        w_ = world(deps=((7, C_, deployed(A_)),), rels=rels)
        return dict(w_, answers=dict(w_["answers"], **{stat_(7): sts}))
    cases_ = [
        # (what, verdict, jobs, worlds)
        ("main's current head, reading no history (none is answered)", T_, ALL_,
         [world(head=B_, on_main=None, deps=None, rels={})]),
        ("in the early jobs, an ancestor of main's head, whatever the history", T_, EARLY_,
         [world(deps=None, rels={}), world(rels={A_: "behind"})]),
        ("an ancestor that follows the page's revision (rows after the decisive one unread, even malformed)",
         T_, DEPLOY_, [world(), deps_([dict(id=7, sha=A_, environment="github-pages"), 22])]),
        ("the page's own revision again (equal, read from the record, not from compare)", T_, DEPLOY_,
         [world(deps=((7, C_, deployed(B_)),), rels={})]),
        ("past no-op successes and the newest record when it is this run's own and unfinished", T_, DEPLOY_,
         [world(deps=((9, C_, SELF_), (8, C_, NOOP_), (6, C_, [st("inactive")] + NOOP_),
                      (5, C_, deployed(A_)))),
          world(deps=((9, C_, [st("pending", "", RUN_, "10")]), (5, C_, deployed(A_)))),
          world(deps=((9, C_, [st("queued", "", RUN_, "10")]), (5, C_, deployed(A_)))),
          world(deps=((9, C_, [st("waiting", "", RUN_, "10")]), (5, C_, deployed(A_))))]),
        ("a real deployment marked inactive since (the status under the inactive one decides)", T_, DEPLOY_,
         [world(deps=((7, C_, [st("inactive"), st("inactive")] + deployed(A_)),))]),
        ("a deployment from before the URL carried the revision (the page URL alone): its sha", T_, DEPLOY_,
         [world(deps=((7, A_, [st("success", PAGE_), st("in_progress")]),))]),
        ("a malformed collected revision, or main's head unreadable or malformed", F_, ALL_,
         [world(sha="x" * 40), world(head=None), world(head=""), world(head="x; rm -rf /"),
          world(head=B_[:39]), world(head=C_, rcs={HEAD_: 1}),
          dict(world(), answers=dict(world()["answers"], **{HEAD_: dict(ref="refs/heads/other",
                                                                         object=dict(sha=C_, type="commit"))})),
          dict(world(head=B_), answers=dict(world(head=B_)["answers"],
                                            **{HEAD_: dict(ref="refs/heads/main", object=dict(sha=B_, type="tag"))})),
          dict(world(head=B_), answers=dict(world(head=B_)["answers"],
                                            **{HEAD_: dict(ref="refs/heads/main", object=dict(sha=B_ + "\n",
                                                                                             type="commit"))}))]),
        ("a revision not on main (behind, diverged, an API error, 'ahead' from a failed call, or 'ahead' that "
         "its counts or merge base contradict)", F_, ALL_,
         [world(on_main="behind"), world(on_main="diverged"), world(on_main=None),
          world(rcs={cmp_(B_, C_): 1}),
          world(on_main=dict(cmpj_(B_, "ahead"), ahead_by=0)),
          world(on_main=dict(cmpj_(B_, "ahead"), behind_by=1)),
          world(on_main=dict(cmpj_(B_, "ahead"), merge_base_commit=dict(sha=C_))),
          world(on_main=dict(cmpj_(B_, "ahead"), ahead_by="3")),
          world(on_main=dict(cmpj_(B_, "ahead"), ahead_by=1.5)),
          world(on_main=dict(cmpj_(B_, "ahead"), behind_by="0")),
          world(on_main=dict(cmpj_(B_, "ahead"), base_commit=dict(sha=C_)))]),
        ("a revision older than the page's, beside it, an API error comparing them, 'identical' for "
         "different revisions, or 'ahead' that its counts or merge base contradict", F_, DEPLOY_,
         [world(rels={A_: "behind"}), world(rels={A_: "diverged"}), world(rels={}),
          world(rels={A_: "identical"}), world(rcs={cmp_(A_, B_): 1}),
          world(rels={A_: dict(cmpj_(A_, "ahead"), ahead_by=0)}),
          world(rels={A_: dict(cmpj_(A_, "ahead"), behind_by=1)}),
          world(rels={A_: dict(cmpj_(A_, "ahead"), merge_base_commit=dict(sha=B_))}),
          world(rels={A_: dict(cmpj_(A_, "ahead"), ahead_by="3")}),
          world(rels={A_: dict(cmpj_(A_, "ahead"), ahead_by=1.5)}),
          world(rels={A_: dict(cmpj_(A_, "ahead"), base_commit=dict(sha=D_))})]),
        ("the newest real deployment newer than this revision, an older one beneath it", F_, DEPLOY_,
         [world(deps=((8, C_, deployed(D_)), (7, C_, deployed(A_))), rels={D_: "behind", A_: "ahead"})]),
        # Each with an older real deployment, and (where one is named) the
        # newer record's own revision, answered as followed: only the
        # record's reading refuses.
        ("main moved on and the page's revision unknown: no deployments, an API error, a malformed list, a "
         "newest record that failed (also over an earlier success), errored, is another run's or an earlier "
         "attempt's unfinished one, is malformed, or has a malformed or foreign URL", F_, DEPLOY_,
         [world(deps=None), world(deps=()), world(rcs={DEPS_: 1}),
          # An object, not a list, whose one value would be a usable record
          # (its status answered as GitHub's): only the wrapper is wrong.
          deps_({"deployment": dict(id=7, sha=A_, environment="github-pages")}),
          # A malformed status under a good latest one.
          world(deps=((7, C_, deployed(A_) + ["junk"]),)),
          # A string id, the row otherwise valid.
          deps_([dict(id="7", sha=A_, environment="github-pages")]),
          # An older status without a state, under a valid latest success.
          stat7_([dict(st("success", PAGE_ + "?revision=" + A_),
                       deployment_url="https://api.github.com/repos/o/r/deployments/7"),
                  {k_: v_ for k_, v_ in dict(st("in_progress"),
                                              deployment_url="https://api.github.com/repos/o/r/deployments/7").items()
                   if k_ != "state"}]),
          world(deps=((8, C_, None), (7, C_, deployed(A_)))),
          world(deps=((8, C_, deployed(D_)), (7, C_, deployed(A_))), rcs={stat_(8): 1},
                rels={A_: "ahead", D_: "ahead"}),
          world(deps=((8, C_, [st("failure")] + deployed(D_)), (7, C_, deployed(A_))), rels={A_: "ahead", D_: "ahead"}),
          world(deps=((8, C_, [st("failure"), st("success"), st("in_progress")]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("error")]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("inactive"), st("failure")]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("in_progress", "", "99")]), (7, C_, deployed(A_)))),
          # An earlier attempt of this run, not the newest record.
          world(deps=((9, C_, SELF_), (8, C_, [st("in_progress", "", RUN_, "9")]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, NOOP_), (7, C_, SELF_), (6, C_, deployed(A_)))),
          world(deps=((8, C_, [st("failure", "", RUN_)]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [dict(st("in_progress", "", RUN_), state="weird")]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("inactive")]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, []), (7, C_, deployed(A_)))),
          # A status object, not a list, otherwise a valid success.
          stat7_(dict(st("success", PAGE_ + "?revision=" + A_),
                      deployment_url="https://api.github.com/repos/o/r/deployments/7")),
          # A failure between an inactive status and an older success.
          world(deps=((8, C_, [st("inactive"), st("failure")] + deployed(D_)), (7, C_, deployed(A_))),
                rels={A_: "ahead", D_: "ahead"}),

          world(deps=((8, C_, [{k_: v_ for k_, v_ in st("success").items() if k_ != "environment_url"}]),
                      (7, C_, deployed(A_)))),
          world(deps=((8, C_, [{k_: v_ for k_, v_ in st("success", PAGE_ + "?revision=" + D_).items()
                                if k_ != "state"}]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("success", False)]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("success", None)]), (7, C_, deployed(A_)))),
          world(deps=((8, C_, [st("success", 7)]), (7, C_, deployed(A_)))),
          world(deps=((7, A_, [st("success", "not a URL")]),)),
          world(deps=((7, A_, [st("success", PAGE_ + "?revision")]),)),
          world(deps=((7, A_, [st("success", PAGE_ + "?revision=" + D_[:39])]),)),
          world(deps=((7, A_, [st("success", PAGE_ + "?revision=" + D_ + "x")]),)),
          world(deps=((7, A_, [st("success", PAGE_ + "?revision=" + D_ + "\n")]),), rels={A_: "ahead", D_: "ahead"}),
          world(deps=((7, A_, [st("success", PAGE_ + "\n")]),)),
          world(deps=((7, A_, [st("success", PAGE_ + "#x")]),)),
          world(deps=((7, A_, [st("success", "https://example.net/")]),)),
          world(deps=((7, A_, [st("success", "https://example.net/?revision=" + D_)]),),
                rels={A_: "ahead", D_: "ahead"}),
          world(deps=((7, "zz", deployed(A_)),)),
          # A row's sha that the shell would trim or split into a valid one
          # (legacy and marked records, their revisions answered ahead).
          deps_([dict(id=7, sha=A_ + " ", environment="github-pages")]),
          deps_([dict(id=7, sha=A_ + "\n" + D_, environment="github-pages")]),
          deps_([dict(id=7, sha=A_[:20] + "\u0000" + A_[20:], environment="github-pages")]),
          deps_([dict(id=7.5, sha=A_, environment="github-pages")]),
          # A row of another environment, a status of another deployment.
          deps_([dict(id=7, sha=A_, environment="staging")]),
          stat7_([dict(st("success", PAGE_ + "?revision=" + A_),
                       deployment_url="https://api.github.com/repos/o/r/deployments/9")]),
          stat7_([dict(st("success", PAGE_ + "?revision=" + A_),
                       deployment_url="https://api.github.com/repos/x/r/deployments/7")]),
          # A success missing its log_url, or with a non-string one.
          stat7_([dict(deployment_url="https://api.github.com/repos/o/r/deployments/7", state="success",
                       environment_url=PAGE_ + "?revision=" + A_)]),
          stat7_([dict(st("success", PAGE_ + "?revision=" + A_), log_url=None,
                       deployment_url="https://api.github.com/repos/o/r/deployments/7")]),
          # An unfinished first record whose log URL names this run's id but
          # another repository, or is not a URL.
          world(deps=((8, C_, [dict(st("in_progress", "", RUN_),
                                    log_url=f"https://github.com/x/r/actions/runs/{RUN_}/job/9")]),
                      (7, C_, deployed(A_)))),
          world(deps=((8, C_, [dict(st("in_progress", "", RUN_), log_url=f"x/actions/runs/{RUN_}/job/9")]),
                      (7, C_, deployed(A_)))),
          world(deps=((8, C_, [dict(st("in_progress", "", RUN_),
                                    log_url=f"https://github.com/o/r/actions/runs/{RUN_}/job/9\n")]),
                      (7, C_, deployed(A_))))]),
    ]
    # Without jq every case would fail as an API error: the missing
    # prerequisite is reported above, once.
    if jq_ is not None:
        for what, want, jobs, ws in cases_:
            got_ = [newer(w, jobs) for w in ws]
            check(f"tracker.yml newer: {'publishes' if want == T_ else 'publishes nothing for'} {what}"
                  + ("" if got_ == [want] * len(ws) else f": {got_}"), got_ == [want] * len(ws))
        # The short cuts, by the calls each makes.
        short_ = []
        newer(world(head=B_, on_main=None, deps=None, rels={}))
        short_.append(all(v_ == [HEAD_] for v_ in last_calls_.values()))
        newer(world(), EARLY_)
        short_.append(all(last_calls_[k_] == [HEAD_, cmp_(B_, C_)] for k_ in EARLY_))
        newer(world(on_main="behind"))
        short_.append(all(v_ == [HEAD_, cmp_(B_, C_)] for v_ in last_calls_.values()))
        newer(world(deps=((7, C_, deployed(B_)),), rels={}), DEPLOY_)
        short_.append(last_calls_["deploy"] == [HEAD_, cmp_(B_, C_), DEPS_, stat_(7)])
        check(f"tracker.yml newer: the head reads nothing more; the early jobs and a revision not on main read only "
              f"the ref and one compare; the page's own revision is not compared ({short_})", all(short_))
        allowed_ = re.compile(r"^repos/o/r/(git/ref/heads/main|compare/[0-9a-f]{40}\.\.\.[0-9a-f]{40}\?per_page=1|"
                              r"deployments\?environment=github-pages&per_page=100|"
                              r"deployments/[0-9]+/statuses\?per_page=100)$")
        check("tracker.yml newer: calls only main's ref, compare and the github-pages deployments, through gh api"
              + ("" if all(allowed_.match(c) for c in calls_seen_) else
                 f": {sorted(c for c in calls_seen_ if not allowed_.match(c))}"),
              calls_seen_ and all(allowed_.match(c) for c in calls_seen_)
              and "curl" not in script_ and "wget" not in script_ and script_.count("gh api") == 4)
finally:
    shutil.rmtree(nb, ignore_errors=True)
check("tracker.yml: no workflow-level concurrency; builds one at a time in one group, whatever the "
      "revision, a running build never cancelled; deployments one at a time (group `pages`), never cancelled",
      not re.search(r"(?m)^concurrency:", wf)
      and re.search(r"concurrency:\n\s+group: \$\{\{ github\.workflow \}\}-build\n\s+cancel-in-progress: false\n",
                    job_text["build"])
      and re.search(r"(?m)^    concurrency:\n      group: pages\n      cancel-in-progress: false\n    (?! )",
                    job_text.get("deploy", "")))
uses = re.findall(r"(?m)^\s*(?:- )?uses:\s*(\S+)", wf)
check(f"tracker.yml: every action ({len(uses)}) pinned by a full commit SHA",
      uses and all(re.match(r"^[\w.-]+/[\w.-]+(/[\w./-]+)?@[0-9a-f]{40}$", u) for u in uses))
keys_ = re.findall(r"(?m)^\s*key: (.*)$", wf)
with open(os.path.join(ROOT, ".github", "workflows", "ci.yml"), encoding="utf-8") as f:
    ci_wf = f.read()
ci_keys = re.findall(r"(?m)^\s*key: (.*)$", ci_wf)
ci_restore = re.findall(r"(?m)^\s+(lean-\$\{\{ runner\.os.*-)$", ci_wf)
check("tracker.yml: restores under CI's key, and saves lean-cc's build under a key of its own, "
      "which CI's restore-keys never match",
      len(keys_) == 2 and keys_[0] in ci_keys
      and keys_[1] == "tracker-${{ steps.cache.outputs.cache-primary-key }}"
      and ci_restore and not any(keys_[1].startswith(r_) for r_ in ci_restore)
      and "steps.cache.outputs.cache-matched-key != format('tracker-{0}', steps.cache.outputs.cache-primary-key)" in wf
      and re.search(r"id: cache\n\s*uses: actions/cache/restore@", wf) is not None
      and re.search(r"if: >-\n\s*steps\.cache\.outputs\.cache-hit != 'true' &&\n\s*steps\.cache\.outputs\."
                    r"cache-matched-key != [^\n]*\n\s*uses: actions/cache/save@", wf) is not None)
check("tracker.yml: uses the Pages actions",
      all(any(u.startswith(a + "@") for u in uses)
          for a in ("actions/configure-pages", "actions/upload-pages-artifact", "actions/deploy-pages")))
# The whole top-level mapping: up to the next line at column 0 that is
# not blank or a comment (a comment may sit at any indentation).
top = re.search(r"(?m)^permissions:[ \t]*\n((?:(?:[ \t]*(?:#.*)?| +.*)\n)*)", wf)
check("tracker.yml: workflow permissions are contents: read only",
      top and [re.sub(r"[ \t]+#.*", "", ln).strip() for ln in top.group(1).splitlines()
               if ln.strip() and not ln.strip().startswith("#")] == ["contents: read"])

perms_ = {k: job_perms(v) for k, v in job_text.items()}
check("tracker.yml: only the deploy job (contents and deployments read, pages and id-token write) and the "
      "stale-prs job (contents and pull-requests read) have permissions of their own; the others have the "
      "workflow's contents: read, all their newer check needs",
      all(k in job_text and not re.search(r"""(?m)^ +["']?permissions["']?[ \t]*:""", job_text[k])
          for k in ("current", "build", "ready"))
      and perms_.get("deploy") == [("contents", "read"), ("deployments", "read"), ("pages", "write"),
                                   ("id-token", "write")]
      and perms_.get("stale-prs") == [("contents", "read"), ("pull-requests", "read")]
      and wf.count("deployments: read") == 1 and wf.count("pull-requests:") == 1 and "actions: read" not in wf)
with open(os.path.join(ROOT, ".github", "actionlint.yaml"), encoding="utf-8") as f:
    alcfg = f.read()
check("actionlint.yaml: no ignore for tracker.yml (it uses no key actionlint does not know)",
      "tracker.yml" not in alcfg and "queue" not in alcfg and "queue:" not in wf)
jobs = re.split(r"(?m)^  (?=[a-z][a-z0-9-]*:\n)", wf.split("\njobs:\n", 1)[1])
writes = [j.split(":", 1)[0] for j in jobs if re.search(r"(pages|id-token): write", j)]
check("tracker.yml: pages and id-token write only in the deploy job", writes == ["deploy"])
check("tracker.yml: no secrets used", "secrets." not in wf)
check("tracker.yml: checkout does not keep credentials",
      all("persist-credentials: false" in j for j in jobs if "actions/checkout@" in j))
check("tracker.yml: CompCert appears nowhere", "compcert" not in wf.lower())

# --- Packages: the four conditions of docs/TRACKER.md, *Packages* ------------
PACKAGE_RECORDS = ["nauty", "quake", "glibc-libm", "linux-lib", "lean4-compile-bench"]
progs_ = tomlsubset.load(os.path.join(ROOT, "scripts", "tracker", "programs.toml"))["program"]
manifest_ = collect.parse_manifest(os.path.join(ROOT, "tests", "MANIFEST"))
def workflow_fetch_records_(text):
    """The record operands of TEXT's first `run: bench/fetch.sh` step line
    (eight spaces in, then `run:` and spaces or tabs), for the one-line
    command of bare words this workflow uses (no quoting, escape or
    expansion): read as YAML reads that plain scalar, a `#` after a space
    or tab starts a comment, which is not part of the command (#1610);
    then split as bash splits bare words, at spaces and tabs only (a
    no-break space is part of a word). None if there is no such line."""
    m_ = re.search(r"(?m)^        run:[ \t]+(bench/fetch\.sh(?:[ \t].*)?)$", text)
    if m_ is None:
        return None
    return [w_ for w_ in re.split(r"[ \t]+", re.split(r"[ \t]#", m_.group(1), maxsplit=1)[0]) if w_][1:]
fetch_ = workflow_fetch_records_(wf) or []
wfr_cases_ = [("run: bench/fetch.sh nauty quake", ["nauty", "quake"]),
              ("run: bench/fetch.sh nauty # quake", ["nauty"]), ("run: bench/fetch.sh # nauty", []),
              ("run: bench/fetch.sh nauty\t# quake", ["nauty"]), ("run: bench/fetch.sh nauty#x quake", ["nauty#x", "quake"]),
              ("run: bench/fetch.sh", []), ("run:  bench/fetch.sh nauty", ["nauty"]), ("run:\tbench/fetch.sh nauty", ["nauty"]),
              ("run: bench/fetch.sh nauty\u00a0quake", ["nauty\u00a0quake"]), ("run: bench/fetch.sh  nauty\t\tquake ", ["nauty", "quake"])]
wfr_live_ = re.search(r"(?m)^        run:[ \t]+bench/fetch\.sh(?:[ \t].*)?$", wf)
# The two consumers of fetch_: every record a program uses is fetched, and
# so is every package record (the Packages check, below).
def progs_fetched_(f_):
    return all(p_.get("record") in ("repo", None) or (p_["record"] in manifest_ and p_["record"] in f_) for p_ in progs_)
def packages_fetched_(f_):
    return all(r_ in f_ for r_ in PACKAGE_RECORDS)
# The live step with nauty moved into a trailing comment: its records are
# exactly the others, which both consumers refuse.
wfr_cut_ = workflow_fetch_records_(
    wf[:wfr_live_.start()] + re.sub(r"(?<=[ \t])nauty(?=[ \t]|$)", "", wfr_live_.group(0)) + " # nauty"
    + wf[wfr_live_.end():]) if wfr_live_ is not None else None
check("tracker.yml: the fetch step's records are its command's bare words after bench/fetch.sh, split at spaces and tabs,"
      " not a trailing YAML comment's (" + "; ".join(repr(c_) for c_, _ in wfr_cases_) + "), and the live step's"
      " are unchanged by a trailing comment, and lose only nauty, which both consumers miss, when nauty is moved into one",
      all(workflow_fetch_records_("jobs:\n        " + c_ + "\n") == w_ for c_, w_ in wfr_cases_)
      and workflow_fetch_records_("        run: bench/fetch.shx nauty\n") is None
      and wfr_live_ is not None and bool(fetch_) and fetch_ == workflow_fetch_records_(wf)
      and workflow_fetch_records_(wf[:wfr_live_.end()] + " # pinned inputs, nauty" + wf[wfr_live_.end():]) == fetch_
      and "nauty" in fetch_ and wfr_cut_ == [r_ for r_ in fetch_ if r_ != "nauty"]
      and not progs_fetched_(wfr_cut_) and not packages_fetched_(wfr_cut_))
check("programs.toml: every record a program uses is a tests/MANIFEST record that the tracker workflow fetches",
      progs_fetched_(fetch_))
check("packages: each of the five new tool records is of kind tool, with a licence and its evidence, and is used by a row",
      all(manifest_.get(r_, {}).get("kind") == "tool" and manifest_[r_].get("licence")
          for r_ in PACKAGE_RECORDS)
      and all(any(p_.get("record") == r_ for p_ in progs_) for r_ in PACKAGE_RECORDS)
      and all(re.search(rf"(?ms)^\[{re.escape(r_)}\]\n(?:(?!^\[).)*^licence-evidence: ", open(
          os.path.join(ROOT, "tests", "MANIFEST"), encoding="utf-8").read()) for r_ in PACKAGE_RECORDS))
# A symbol named as a string literal's label ('.str.N') is names, as is
# every other symbol the slice does not take (the message lean-cc gives,
# Names.lean): a literal's address in a static initialiser, Monocypher's
# chacha20_constant initialiser (Codex #653 round 2), is in the slice.
SYM_ = ("the symbol '{}' is not an identifier the slice takes (ASCII letters, digits and '_', not starting with a "
        "digit; not '_GLOBAL_OFFSET_TABLE_' or '__vcc_…', reserved, C17 7.1.3; or a block-scope static's "
        "'name.N', not named 'str')")
check("classify: a symbol named as a literal's label, or any other the slice does not take, is names",
      gen.classify("names.symbol", SYM_.format(".str.0"), rules) == "names"
      and gen.classify("names.symbol", SYM_.format(".str.12"), rules) == "names"
      and gen.classify("names.symbol", SYM_.format("f.counter"), rules) == "names"
      and gen.classify("names.symbol", SYM_.format(".str.x"), rules) == "names")
# Codex #653 round 4: a refused identity pointer cast (tiny-regex's
# '(re_t) re_compiled', after the decay; the message lean-cc gave before
# #808 admitted them) is a pointer conversion no typed rule claims, so
# unclassified since void-ptr was retired.
check("classify: a pointer conversion no typed rule claims is unclassified",
      gen.classify("slice.conv", "a cast of 'pointer to a structure or union type' to its own type (an identity pointer cast) "
                   "is outside the slice", rules) == "unclassified")
# A conversion between pointer types with a float or double pointee
# counts under floats, not also the pointer fallback's unclassified (the
# messages lean-cc gave for Lua, glibc-libm and sqlite3-shell before #869
# and #870 admitted those pointers: historical inputs), and an
# initialiser of a subobject of a type refused for its own reason under
# that type's unblocker, not also the catch-all's aggregates (linux-lib's
# lib/sort.c:296). Each single-feature type gets its own unblocker alone;
# a volatile double pointee is volatile's alone (#1034); a pointer
# conversion with no typed cause is still the pointer fallback's,
# unclassified since void-ptr was retired (linux-lib's identity cast,
# before #808), and a structure subobject still aggregates.
PCONV_ = ("a conversion between different pointer types from '{}' to '{}' is outside the slice (only between "
          "pointer types of the slice, 'void *' included)")
SUBINIT_ = "an initialiser of a subobject of type '{}' is outside the slice"
check("classify_all: a float or double pointee conversion is floats only; a typed subobject initialiser is its type's",
      ca_("slice.conv", PCONV_.format("pointer to double", "pointer to void")) == ["floats"]
      and ca_("slice.conv", PCONV_.format("pointer to double", "pointer to const void")) == ["floats"]
      and ca_("slice.conv", PCONV_.format("pointer to float", "pointer to char")) == ["floats"]
      and ca_("slice.conv", PCONV_.format("pointer to double", "pointer to char")) == ["floats"]
      and ca_("slice.conv", PCONV_.format("pointer to volatile double", "pointer to void")) == ["volatile"]
      and ca_("slice.conv", PCONV_.format("pointer to long double", "pointer to void")) == ["unsupported"]
      and ca_("slice.conv", PCONV_.format("pointer to double _Complex", "pointer to void")) == ["complex"]
      and ca_("slice.conv", "a cast of 'pointer to char' to its own type (an identity pointer cast) is outside "
              "the slice") == ["unclassified"]
      and ca_("slice.conv", "a cast of 'pointer to a function type' to its own type (an identity cast of a pointer "
              "to a function) is outside the slice (#808 admits the identity casts of object pointers only) until a later stage of fn-ptr F3b (#712)") == ["fn-ptr"]
      and ca_("slice.init", SUBINIT_.format("pointer to a function type")) == ["fn-ptr"]
      and ca_("slice.init", SUBINIT_.format("double")) == ["floats"]
      and ca_("slice.init", SUBINIT_.format("long double")) == ["unsupported"]
      and ca_("slice.init", SUBINIT_.format("unsigned __int128")) == ["unsupported"]
      and ca_("slice.init", SUBINIT_.format("long double _Complex")) == ["unsupported"]
      and ca_("slice.init", SUBINIT_.format("volatile double")) == ["volatile"]
      and ca_("slice.init", SUBINIT_.format("float _Complex")) == ["complex"]
      and ca_("slice.init", SUBINIT_.format("an enumerated type")) == ["enums-abi"]
      # docs/design/ENUMS.md E3-i: the intake spells an enumerated type by
      # its tag, or as anonymous; tagged, anonymous and nested forms.
      and ca_("slice.init", SUBINIT_.format("enum light")) == ["enums-abi"]
      and ca_("slice.init", SUBINIT_.format("array of an anonymous enumerated type")) == ["enums-abi"]
      and ca_("slice.type", "'x' in 'main' has type 'volatile enum light', outside the slice") == ["volatile", "enums-abi"]
      and ca_("slice.type", "'x' in 'main' has type 'array of array of enum light', outside the slice") == ["enums-abi", "aggregates"]
      and ca_("slice.type", "'x' in 'main' has type 'pointer to an anonymous enumerated type', outside the slice") == ["enums-abi"]
      and ca_("slice.conv", "a integer promotion from 'enum light' to 'int' is outside the slice") == ["enums-abi"]
      and ca_("slice.expr", "a comparison of 'enum light' values outside the supported integer and pointer comparisons") == ["enums-abi"]
      and ca_("slice.init", SUBINIT_.format("volatile int")) == ["volatile"]
      and ca_("slice.init", SUBINIT_.format("_Atomic int")) == ["atomics"]
      and ca_("slice.init", SUBINIT_.format("a structure or union type")) == ["aggregates"])
# docs/design/ENUMS.md E3-i, Codex round 1, and E3-ii: the enum-specific
# refusals (lean-cc's messages, from source, IntakeTests `ei_*`) are
# enums-abi's. An argument of enumerated type of a call without a
# prototype, not promoted (`Slice.enumVaReject`), while the refusal of a call
# without a prototype through a pointer stays fn-ptr's; the implicit
# conversion between pointers differing through an enumerated type
# (`Slice.enumPtrCompat`); a string initialiser of a structure holding an
# enum array (`Slice.checkGlobalEnumStr`); and tags the frontend accepts
# beyond ASCII letters (`enum É`, from a universal character name too, C17
# 6.4.2.1, 6.4.3) and `$` (GNU).
ENUM_VA_ = ("an argument of 'f', called without a prototype, has type '{}', outside the slice: a trailing argument "
            "of a variadic call or an argument of a call without a prototype is passed after the default argument "
            "promotions (C17 6.5.2.2p6, p7), which give an enumerated value its compatible integer type or int, and "
            "an enumerated type has no variadic class")
check("classify_all: E3-i's enum-specific refusals are enums-abi's, for any tag the frontend accepts",
      ca_("slice.type", ENUM_VA_.format("enum e")) == ["enums-abi"]
      and gen.classify("slice.type", ENUM_VA_.format("enum e"), rules) == "enums-abi"
      and gen.classify("slice.call", "a call without a prototype through a pointer to a function type is in the slice "
                       "only with at most 22 arguments, each a pointer to an object type or to void: an integer or "
                       "floating argument is outside the slice (C17 6.5.2.2p6 defines an 'int' argument for an "
                       "'unsigned int' parameter of an old-style definition, and the reverse, when the value is "
                       "representable in both types, which the lowering does not yet follow), and so is a pointer to "
                       "a function (fn-ptr F3e)", rules) == "fn-ptr"
      and ca_("slice.conv", "an implicit conversion from 'pointer to enum E' to 'pointer to unsigned int', pointers to "
              "compatible types that differ through an enumerated type, is outside the slice: C17 keeps the "
              "pointer's value there (6.7.2.2p4, 6.3p2, 6.5.9p2, 6.5.16.1p2), and the semantics takes it as a "
              "conversion between different pointer types, with its alignment requirement; use one pointer type (a "
              "cast is in the slice, but is C17 6.3.2.3p7's conversion, with that alignment requirement)")
      == ["enums-abi"]
      and ca_("slice.type", ENUM_VA_.format("enum \u00c9")) == ["enums-abi"]
      and ca_("slice.type", ENUM_VA_.format("enum \u00c9t\u00e9")) == ["enums-abi"]
      and ca_("slice.type", ENUM_VA_.format("enum $t")) == ["enums-abi"]
      and ca_("slice.type", ENUM_VA_.format("enum _$9")) == ["enums-abi"]
      and ca_("slice.type", "'x' in 'main' has type 'enum \u00c9', outside the slice") == ["enums-abi"]
      and ca_("slice.expr", "a comparison of 'enum $t' values outside the supported integer and pointer comparisons")
      == ["enums-abi"]
      and ca_("slice.init", SUBINIT_.format("enum \u00c9")) == ["enums-abi"]
      and ca_("slice.init", "a string initialiser of the global 's', of type 'a structure or union type', which "
              "holds an array of an enumerated type ('array of enum E'), is outside the slice (only arrays of a "
              "known length of a non-enumerated integer type)") == ["enums-abi"])
# #1034 (Codex #1016 round 4): floats is credited for a refused floating
# type, not for a float or double beside a volatile pointee, an array
# shape, or the words listing what the slice takes. Some messages are
# lean-cc's at this revision, from source (marked "source"); the others
# are classifier inputs in the intake's templates, synthetic or from the
# floats-off path (the variadic double). A pointer with a volatile pointee
# converted to _Bool or an integer, one with an atomic pointee converted
# to _Bool or another pointer, and a subobject initialiser of a pointer to
# a volatile type, are volatile's (atomics') alone; a bit-field's integer
# converted to double, or computed in, is aggregates'; an incomplete or
# zero-length array of float or double, or of pointers to them, is
# aggregates' (one of positive fixed length in every dimension, of slice
# elements, is in); a refused
# operation names the type it is computed in, so one in long double is
# unsupported's, one in a complex type complex's and one in double
# floats'; the variadic double stays floats'; and the static fold whose
# result is not unique (#1036) is floats'. The new wording is that of the
# four arithmetic refusals of checkNode (unary, arithmetic, compound
# assignment, '++'/'--'; a _Bool compound assignment has its own); the
# 'double' arithmetic and 'float' '++' strings are synthetic controls.
CONV_ = "a {} from '{}' to '{}' is outside the slice (only conversions between integer and floating types, not to _Bool)"
TOBOOL_ = ("a conversion to _Bool from '{}' to '_Bool' is outside the slice (only from an integer, floating or pointer "
           "type of the slice to _Bool)")
OP_ = "{} computed in type '{}', outside integer arithmetic and floating + - * /"
check("classify_all: #1034, floats only for a refused floating type",
      # source: _Bool g(const volatile double *p) { return p; }
      ca_("slice.conv", TOBOOL_.format("pointer to const volatile double")) == ["volatile"]
      and ca_("slice.conv", CONV_.format("cast", "pointer to const volatile double",
                                         "pointer to const volatile double")) == ["volatile"]
      # source: unsigned long f(const volatile double *p) { return (unsigned long)p; }
      and ca_("slice.conv", "a pointer-to-integer conversion from 'pointer to const volatile double' to 'unsigned long' "
              "is outside the slice (only from a pointer to an object type of the slice to an integer type of the slice "
              "other than _Bool)") == ["volatile"]
      and ca_("slice.conv", CONV_.format("cast", "a structure or union type", "int")) == ["aggregates"]
      and ca_("slice.conv", CONV_.format("conversion as if by assignment", "long double", "double")) == ["unsupported"]
      and ca_("slice.init", SUBINIT_.format("pointer to const volatile double")) == ["volatile"]
      and ca_("slice.init", SUBINIT_.format("_Atomic double")) == ["atomics"]
      # source: static const double x = 0.0 / 0.0;
      and ca_("slice.init", "the initialiser of the global 'x' folds a floating-point operation whose result is "
              "not unique, outside the slice") == ["floats"]
      # source: extern double *a[]; double **f(void) { return a; }
      and ca_("slice.type", ty_.format("array of pointer to double")) == ["aggregates"]
      and ca_("slice.type", ty_.format("array of const pointer to float")) == ["aggregates"]
      and ca_("slice.type", ty_.format("pointer to array of pointer to pointer to double")) == ["aggregates"]
      and ca_("slice.type", ty_.format("array of pointer to volatile double")) == ["volatile"]
      and ca_("slice.type", ty_.format("array of pointer to a function type")) == ["fn-ptr"]
      # source: int f(void) { struct S { double (*p)[]; } s = {0}; return s.p == 0; }
      and ca_("slice.init", SUBINIT_.format("pointer to array of double")) == ["aggregates"]
      and ca_("slice.init", SUBINIT_.format("pointer to array of pointer to float")) == ["aggregates"]
      # source: double *f(void (*p)(void)) { return (double *)p; }
      and ca_("slice.conv", PCONV_.format("pointer to a function type", "pointer to double")) == ["fn-ptr"]
      # source: int f(void) { struct S { int v; } floating; return 0; } (a name, not a floating type)
      and ca_("slice.init", "'floating' in 'f' is a structure (or an array of them) without an initialiser whose "
              "address the function never takes, that it never assigns to and that has no alignment specifier (the "
              "intake classes it register-like, C17 6.3.2.1p2); such an object needs an initialiser in this step")
      == ["aggregates"]
      and ca_("slice.conv", TOBOOL_.format("pointer to _Atomic double")) == ["atomics"]
      # source: double f(double x) { struct S { unsigned long b:40; } s = {1}; return s.b + x; } (and x * s.b, signed)
      and ca_("slice.conv", CONV_.format("usual arithmetic conversion", "unsigned 40-bit integer (of a bit-field)",
                                         "double")) == ["aggregates"]
      and ca_("slice.conv", CONV_.format("usual arithmetic conversion", "40-bit integer (of a bit-field)",
                                         "double")) == ["aggregates"]
      # source: struct S { unsigned long b:40; } s = {1}; s.b += 1; s.b++;
      and ca_("slice.expr", OP_.format("a compound assignment", "unsigned 40-bit integer (of a bit-field)")) == ["aggregates"]
      and ca_("slice.expr", "'++' or '--' computed in type 'unsigned 40-bit integer (of a bit-field)', outside integer "
              "and floating arithmetic") == ["aggregates"]
      and ca_("slice.conv", PCONV_.format("pointer to _Atomic double", "pointer to double")) == ["atomics"]
      # source: int f(void) { double _Complex z = 1.0; int x = 1; return x += z; }
      and ca_("slice.expr", OP_.format("a compound assignment", "double _Complex")) == ["complex"]
      and ca_("slice.type", ty_.format("array of const double")) == ["aggregates"]
      and ca_("slice.type", ty_.format("array of float")) == ["aggregates"]
      and ca_("slice.type", ty_.format("array of array of const double")) == ["aggregates"]
      and ca_("slice.type", ty_.format("array of volatile double")) == ["volatile"]
      # abbreviated (the floats-off variadic message)
      and ca_("slice.type", "a variadic argument of 'printf' has type 'double', outside the slice (only the integer "
              "types other than __int128, and pointers to slice types)") == ["floats"]
      and ca_("slice.expr", OP_.format("a compound assignment", "long double")) == ["unsupported"]
      and ca_("slice.expr", OP_.format("an arithmetic operator", "long double")) == ["unsupported"]
      and ca_("slice.expr", OP_.format("an arithmetic operator", "double _Complex")) == ["complex"]
      and ca_("slice.expr", OP_.format("an arithmetic operator", "double")) == ["floats"]
      and ca_("slice.expr", "a unary operator computed in type 'long double', outside integer arithmetic and "
              "floating negation") == ["unsupported"]
      and ca_("slice.expr", "'++' or '--' computed in type 'long double', outside integer and floating "
              "arithmetic") == ["unsupported"]
      and ca_("slice.expr", "'++' or '--' computed in type 'float', outside integer and floating "
              "arithmetic") == ["floats"])
# The real programs and their backlog (docs/TRACKER.md, Packages, *Real
# programs*): each record with its licence and evidence, used by a row (or
# by a library workload a row is the build of) and named in the docs; the
# library rows that lean-cc compiles are the builds of the library
# workloads (bench/run.py LIBRARIES), linked and run; the others are
# compiled only, from tool records.
REAL_RECORDS = ["b-con-crypto", "wjcryptlib", "siphash", "blake2", "monocypher", "tiny-aes", "tiny-regex",
                "heatshrink", "jsmn", "branchless-utf8", "sha-2"]
LIB_RECORDS = {"b-con-crypto", "wjcryptlib", "tiny-aes", "branchless-utf8", "sha-2", "zlib"}
with open(os.path.join(ROOT, "tests", "MANIFEST"), encoding="utf-8") as f:
    mtext_ = f.read()
prow0_ = {p_["name"]: p_ for p_ in progs_}
libw_ = {w_["name"]: w_ for w_ in br.WORKLOADS if w_["suite"] == "Libraries"}
real_rows_ = [p_ for p_ in progs_ if p_.get("record") in REAL_RECORDS or p_["name"] in libw_]
with open(os.path.join(ROOT, "docs", "TRACKER.md"), encoding="utf-8") as f:
    rdoc_ = f.read()
check("real programs: each record has a licence and its evidence, is used by a row or a library workload, is named "
      "in the docs, and is a bench record if and only if a library workload uses it",
      all(manifest_.get(r_, {}).get("kind") == ("bench" if r_ in LIB_RECORDS else "tool")
          and manifest_[r_].get("licence")
          and re.search(rf"(?ms)^\[{re.escape(r_)}\]\n(?:(?!^\[).)*^licence-evidence:[ \t]*\S", mtext_)
          and (any(p_.get("record") == r_ for p_ in progs_) or any(w_["record"] == r_ for w_ in libw_.values()))
          and f"`[{r_}]`" in rdoc_ for r_ in REAL_RECORDS)
      and {w_["record"] for w_ in libw_.values()} == LIB_RECORDS)
# Each library workload's translation units from its record, by name.
LIB_TUS_ = {
    "bcon-md5": ["md5.c"], "bcon-sha1": ["sha1.c"], "bcon-sha256": ["sha256.c"], "bcon-md2": ["md2.c"],
    "bcon-arcfour": ["arcfour.c"], "bcon-base64": ["base64.c"], "bcon-rot13": ["rot-13.c"], "bcon-aes": ["aes.c"],
    "bcon-blowfish": ["blowfish.c"], "wjcrypt-aes": ["WjCryptLib_Aes.c"],
    "wjcrypt-aes-modes": ["WjCryptLib_Aes.c", "WjCryptLib_AesCbc.c", "WjCryptLib_AesCtr.c", "WjCryptLib_AesOfb.c"],
    "wjcrypt-md5": ["WjCryptLib_Md5.c"], "wjcrypt-rc4": ["WjCryptLib_Rc4.c"], "wjcrypt-sha256": ["WjCryptLib_Sha256.c"],
    "wjcrypt-sha512": ["WjCryptLib_Sha512.c"], "tiny-aes": ["aes.c"], "amosnier-sha256": ["sha-256.c"],
    "branchless-utf8": [],  # header-only: the driver includes utf8.h
    "zlib-adler32": ["adler32.c"],
}
check("real programs: the nineteen library rows are each the build of the library workload of its name (its "
      "record's sources, as listed here, and the driver bench/libs/<name>.c), linked and run; every other real row "
      "is compiled only",
      len(libw_) == 19 and set(libw_) == set(LIB_TUS_)
      and all(n_ in prow0_ and prow0_[n_].get("bench") == [n_] and prow0_[n_].get("run") is True
              and not {"record", "root", "srcs", "repo_srcs", "driver_calls"} & set(prow0_[n_])
              and libw_[n_]["targets"] is False
              and libw_[n_]["srcs"][-1] == ("repo", f"bench/libs/{n_}.c")
              and all(s_[0] == "cache" and s_[1].startswith(libw_[n_]["record"] + "/") for s_ in libw_[n_]["srcs"][:-1])
              and [os.path.basename(s_[1]) for s_ in libw_[n_]["srcs"][:-1]] == LIB_TUS_[n_]
              and os.path.isfile(os.path.join(ROOT, "bench", "libs", f"{n_}.c"))
              for n_ in libw_)
      and all(not p_.get("link") and not p_.get("run") and not p_.get("bench")
              for p_ in real_rows_ if p_["name"] not in libw_)
      and len([p_ for p_ in real_rows_ if p_["name"] not in libw_]) == 10)
# Each package row as docs/TRACKER.md, *Packages*, describes it.
prow_ = {p_["name"]: p_ for p_ in progs_}
LEAN_ROWS = {"lean-binarytrees": "binarytrees", "lean-deriv": "deriv", "lean-rbmap": "rbmap"}
check("programs.toml: each package row has the sources, flags, inputs and run settings its description gives",
      prow_["nauty-geng"]["args"] == ["-cq", "9"] and prow_["nauty-geng"]["defs"] == ["-DMAXN=WORDSIZE", "-DWORDSIZE=32"]
      and prow_["nauty-geng"]["run"] is True
      and prow_["quake"]["defs"] == ["-fcommon"] and prow_["quake"]["link"] is True
      and not prow_["quake"].get("run", False)
      and prow_["glibc-libm"]["srcs"] == ["s_floor.c", "s_ceil.c", "s_trunc.c", "s_round.c", "s_rint.c", "s_fabs.c",
                                          "s_copysign.c"]
      and prow_["glibc-libm"]["run"] is True
      and prow_["sqlite3-shell"]["srcs"] == ["shell.c", "sqlite3.c"]
      and prow_["sqlite3-shell"]["defs"] == ["-DSQLITE_THREADSAFE=0", "-DSQLITE_OMIT_LOAD_EXTENSION"]
      and prow_["sqlite3-shell"]["stdin"] == "scripts/tracker/packages/sqlite3-shell.sql"
      and prow_["linux-lib"]["repo_srcs"] == ["scripts/tracker/packages/linux/driver.c"]
      and prow_["linux-lib"]["gen"] == ["scripts/tracker/packages/linux/gen-crc32table.sh"]
      and "-fno-strict-aliasing" in prow_["linux-lib"]["defs"] and prow_["linux-lib"]["run"] is True
      and all(prow_[n_]["gen"] == ["scripts/tracker/packages/lean/emit.sh", s_]
              and prow_[n_]["gen_srcs"] == [s_ + ".c"] and prow_[n_]["run"] is True
              for n_, s_ in LEAN_ROWS.items()))
# nauty's sparse graph isomorphism (docs/TRACKER.md, Packages): the
# release's dreadnaut, all its units with the release's (no) defines, run
# on the committed script, which is its generator's output.
dre_ = os.path.join(ROOT, "scripts", "tracker", "packages", "nauty", "dreadnaut-sparse.dre")
dre_gen_ = subprocess.run([sys.executable, "-I", os.path.join(os.path.dirname(dre_), "dreadnaut-sparse.py")],
                          capture_output=True)
with open(dre_, "rb") as f:
    dre_text_ = f.read()
# The script's commands, its graphs (each in parentheses) and comments
# taken out: in each mode the torus is saved and the relabelled and the
# twisted torus compared with it, each x's statistics sent to /dev/null.
dre_cmds_ = [l_ for l_ in re.sub(r"\([^)]*\)", "", dre_text_.decode()).split("\n") if l_ and not l_.startswith("!")]
def DRE_MODE_(m_):
    return [f'"{m_}, the torus:\\n"', "> /dev/null x ->", "o z @",
            f'"{m_}, the torus, relabelled:\\n"', "> /dev/null x ->", "o z #",
            f'"{m_}, the twisted torus:\\n"', "> /dev/null x ->", "o z #"]
check("programs.toml: nauty-dreadnaut is the release's dreadnaut (the eleven units its link command names, no defines), linked and run on"
      " the committed script, which its generator writes, testing sparse isomorphism in sparse mode (As) and with"
      " Traces (At)",
      prow_["nauty-dreadnaut"]["record"] == "nauty" and prow_["nauty-dreadnaut"]["root"] == prow_["nauty-geng"]["root"]
      and prow_["nauty-dreadnaut"]["srcs"] == ["dreadnaut.c", "nauty.c", "nautil.c", "nausparse.c", "naugraph.c",
                                               "schreier.c", "naurng.c", "nautinv.c", "gtools.c",
                                               "naututil.c", "traces.c"]
      and prow_["nauty-dreadnaut"]["defs"] == [] and prow_["nauty-dreadnaut"]["link"] is True
      and prow_["nauty-dreadnaut"]["run"] is True and "args" not in prow_["nauty-dreadnaut"]
      and prow_["nauty-dreadnaut"]["stdin"] == "scripts/tracker/packages/nauty/dreadnaut-sparse.dre"
      and dre_gen_.returncode == 0 and dre_gen_.stdout == dre_text_
      and re.search(rb"(?m)^As ", dre_text_) and re.search(rb"(?m)^At ", dre_text_)
      and dre_cmds_ == ["As c -a -m V=0 M=200"] + DRE_MODE_("sparse nauty") + ["At c -a -m V=0 M=200"]
      + DRE_MODE_("Traces") + ["q"]
      and "| `nauty-dreadnaut` | `[nauty]` |" in rdoc_)
# nauty's dense graph isomorphism: the same build, run on its own committed
# script, which is its generator's output: in dense mode (An), each family's
# first graph saved and its relabelled copy and its other graph (same
# parameters, not isomorphic) compared with it.
dred_ = os.path.join(ROOT, "scripts", "tracker", "packages", "nauty", "dreadnaut-dense.dre")
dred_gen_ = subprocess.run([sys.executable, "-I", os.path.join(os.path.dirname(dred_), "dreadnaut-dense.py")],
                           capture_output=True)
with open(dred_, "rb") as f:
    dred_text_ = f.read()
# (Each graph starts a line; the titles' "(121)" stays.)
dred_cmds_ = [l_ for l_ in re.sub(r"(?m)^\([^)]*\)", "", dred_text_.decode()).split("\n") if l_ and not l_.startswith("!")]
DRED_GRAPHS_ = [("the Paley graph on GF(121)", "@"), ("the Paley graph, relabelled", "#"),
                ("the Peisert graph on GF(121)", "#"), ("the 4 x 4 rook's graph", "@"),
                ("the 4 x 4 rook's graph, relabelled", "#"), ("the Shrikhande graph", "#")]
check("programs.toml: nauty-dreadnaut-dense is nauty-dreadnaut's build, linked and run on its own committed script,"
      " which its generator writes, testing dense isomorphism in dense mode (An) only",
      {k_: v_ for k_, v_ in prow_["nauty-dreadnaut-dense"].items() if k_ not in ("name", "title", "stdin")}
      == {k_: v_ for k_, v_ in prow_["nauty-dreadnaut"].items() if k_ not in ("name", "title", "stdin")}
      and prow_["nauty-dreadnaut-dense"]["stdin"] == "scripts/tracker/packages/nauty/dreadnaut-dense.dre"
      and dred_gen_.returncode == 0 and dred_gen_.stdout == dred_text_
      and dred_cmds_ == ["An c -a -m M=400"] + [l_ for t_, w_ in DRED_GRAPHS_
                                                for l_ in (f'"dense nauty, {t_}:\\n"', "> /dev/null x ->", f"o z {w_}")]
      + ["q"]
      and "| `nauty-dreadnaut-dense` | `[nauty]` |" in rdoc_)
# The same build and script at WORDSIZE 64, MAXN 0 (no MAXN): its 121-vertex
# graphs are two setwords a row (m = 2), so nauty refines them with refine,
# not refine1 (m = 1). The orders are read from the script's graph6 headers
# (formats.txt's N(n)), so the row cannot lose its multiword graphs unseen.
def G6_ORDER_(s_):
    if s_[0] != "~":
        return ord(s_[0]) - 63
    if s_[1] != "~":
        return ((ord(s_[1]) - 63) << 12) | ((ord(s_[2]) - 63) << 6) | (ord(s_[3]) - 63)
    return None
dred_orders_ = [G6_ORDER_(re.sub(r"\s", "", g_)) for g_ in re.findall(r"(?m)^\(([^)]*)\)", dred_text_.decode())]
check("programs.toml: nauty-dreadnaut-dense-w64's script has three 121-vertex graphs, two setwords a row at WORDSIZE 64, then three"
      " of 16 vertices, one setword",
      dred_orders_ == [121, 121, 121, 16, 16, 16]
      and [((n_ - 1) >> 6) + 1 for n_ in dred_orders_] == [2, 2, 2, 1, 1, 1])
check("programs.toml: nauty-dreadnaut-dense-w64 is nauty-dreadnaut-dense with WORDSIZE 64 and no MAXN, on the same script",
      {k_: v_ for k_, v_ in prow_["nauty-dreadnaut-dense-w64"].items() if k_ not in ("name", "title", "defs")}
      == {k_: v_ for k_, v_ in prow_["nauty-dreadnaut-dense"].items() if k_ not in ("name", "title", "defs")}
      and prow_["nauty-dreadnaut-dense-w64"]["defs"] == ["-DWORDSIZE=64", "-DHAVE_HWLZCNT=0", "-DHAVE_HWPOPCNT=0"]
      and not any(d_.startswith("-DMAXN") for d_ in prow_["nauty-dreadnaut-dense-w64"]["defs"])
      and "| `nauty-dreadnaut-dense-w64` | `[nauty]` |" in rdoc_)
# nauty's canonical-labelling driver's graphs: canon16.h is what
# canon16.py writes from dreadnaut-dense.dre (it checks the graphs too).
c16_ = os.path.join(ROOT, "scripts", "tracker", "packages", "nauty", "canon16.py")
c16_gen_ = subprocess.run([sys.executable, "-I", c16_, "--check"], capture_output=True, text=True)
check("packages: canon16.h is, byte for byte, what canon16.py writes from dreadnaut-dense.dre", c16_gen_.returncode == 0)
# ... and the generator refuses what it should, on copies of its inputs.
# Under $TMPDIR when it is set (/var/tmp otherwise: /tmp is RAM on the shared host).
c16_dir_ = tempfile.mkdtemp(prefix="vcc-tracker-canon16-", dir=os.environ.get("TMPDIR") or "/var/tmp")
def c16_run_(dre, hdr, arg="--check"):
    for f_, t_ in (("canon16.py", None), ("dreadnaut-dense.dre", dre), ("canon16.h", hdr)):
        with open(os.path.join(os.path.dirname(c16_), f_), "rb") as f:
            b_ = f.read()
        with open(os.path.join(c16_dir_, f_), "wb") as f:
            f.write(t_(b_) if t_ else b_)
    return subprocess.run([sys.executable, "-I", os.path.join(c16_dir_, "canon16.py")] + ([arg] if arg else []),
                          capture_output=True, text=True)
c16_rook_ = re.search(rb"rook's graph:\\n\"\n\(([^)]*)\)", open(os.path.join(os.path.dirname(c16_), "dreadnaut-dense.dre"), "rb").read())
c16_shr_ = re.search(rb"Shrikhande graph:\\n\"\n\(([^)]*)\)", open(os.path.join(os.path.dirname(c16_), "dreadnaut-dense.dre"), "rb").read())
c16_cases_ = [
    ("its own inputs pass", None, None, 0),
    ("a header with CRLF line ends fails", None, lambda b: b.replace(b"\n", b"\r\n"), 1),
    ("a changed header fails", None, lambda b: b.replace(b"0x7888", b"0x7889", 1), 1),
    # The two graphs swapped: the rook's graph then has no 4-clique.
    ("the two graphs swapped fail", lambda b: b.replace(c16_rook_.group(1), b"\0").replace(c16_shr_.group(1), c16_rook_.group(1))
     .replace(b"\0", c16_shr_.group(1)), None, 1),
    # One edge of the rook's graph toggled (the low bit of its second adjacency
    # character, still in graph6's alphabet): no longer srg(16, 6, 2, 2).
    ("a graph that is not srg(16, 6, 2, 2) fails", lambda b: b.replace(c16_rook_.group(1), c16_rook_.group(1)[:2]
     + bytes([c16_rook_.group(1)[2] ^ 1]) + c16_rook_.group(1)[3:]), None, 1),
    # graph6's alphabet and length: a character 64 below its own, and one extra character.
    ("a character outside graph6's alphabet fails", lambda b: b.replace(c16_rook_.group(1), c16_rook_.group(1)[:1]
     + bytes([c16_rook_.group(1)[1] - 64]) + c16_rook_.group(1)[2:]), None, 1),
    ("an overlong graph6 string fails", lambda b: b.replace(c16_rook_.group(1), c16_rook_.group(1) + b"?"), None, 1)]
check("packages: dreadnaut-dense.dre has the rook's and the Shrikhande graphs' titled graph6 strings",
      c16_rook_ is not None and c16_shr_ is not None)
for d_, dre_, hdr_, want_ in c16_cases_ if c16_rook_ is not None and c16_shr_ is not None else ():
    r_ = c16_run_(dre_, hdr_)
    check(f"packages: canon16.py --check: {d_}", r_.returncode == want_)
# The graph checks themselves, run without --check (which also fails on the
# header being stale): each refusal is the generator's own diagnostic.
for d_, dre_, why_ in ((c16_cases_[3][0], c16_cases_[3][1], "rook: 0 4-cliques, not 8"),
                       (c16_cases_[4][0], c16_cases_[4][1], "rook: not srg(16, 6, 2, 2)")) \
        if c16_rook_ is not None and c16_shr_ is not None else ():
    r_ = c16_run_(dre_, None, arg=None)
    check(f"packages: canon16.py: {d_}, with its diagnostic", r_.returncode == 1 and r_.stdout == "" and why_ in r_.stderr)
shutil.rmtree(c16_dir_)
# The theorem rows' random numbers: nauty-canon16 and nauty-canonio link our
# rngstub.c in place of nauty's naurng.c (its licence is unverified,
# tests/MANIFEST, so the repository does not commit it; the release's copy,
# in the verified record, is compiled for these comparison builds as for the
# rows that link it, never committed). rngstub.c's ran_nextran
# aborts, so no run of the rows may reach it: both drivers,
# built with gcc as the rows build them (-std=gnu17 -O1, the rows' defs)
# from the nauty record (verified: bench/fetch.sh --verify-only) with
# naurng.c and with rngstub.c, both run on each comparison input, succeed and give
# byte for byte the same output: canon16 "different\n", and canonio on
# its run's input (canonio-rook.in, checked to be canon16.h's rook's
# graph) and on 14 graphs of 1 to 320 vertices (one to five setwords a
# row; at 320 nauty frees its work arrays as it goes), symmetric ones and
# each also relabelled. canonio's output is decoded and checked: a
# permutation `lab` of the vertices, then the input relabelled by it (row
# i is lab[i]'s, column j lab[j]'s), the same canonical graph for a graph
# and its relabelling. canonio refuses, status 1 and nothing written, an
# order of 0 or 2^23 + 1, a header of 3 bytes and an input one byte short.
# The cache is VCC_TRACKER_RECORD_CACHE if set and not empty (tests/run.sh
# sets it to the cache its theorems area provisioned the record into,
# where that fetch passed, #1599), else $BENCH_CACHE if not empty, else
# .cache/bench (theorem-ast.py's rule). The check is made only where that
# cache has a nauty directory and gcc is on PATH, and then builds only
# from a record bench/fetch.sh --verify-only accepts (a FAIL otherwise).
rng_cache_ = os.path.realpath(os.environ.get("VCC_TRACKER_RECORD_CACHE") or os.environ.get("BENCH_CACHE")
                              or os.path.join(ROOT, ".cache", "bench"))
rng_pkg_ = os.path.join(ROOT, "scripts", "tracker", "packages", "nauty")
# The run's input is canon16.h's rook's graph (no gcc or record needed).
rng_rook_in_ = open(os.path.join(rng_pkg_, "canonio-rook.in"), "rb").read()
rng_rook_h_ = re.search(r"static graph rook\[16\] = \{([^}]*)\}", open(os.path.join(rng_pkg_, "canon16.h")).read())
check("packages: canonio-rook.in is canon16.h's rook's graph (n = 16, then its rows)",
      rng_rook_h_ is not None and rng_rook_in_ == (16).to_bytes(4, "little") + b"".join(
          int(w_, 16).to_bytes(8, "little") for w_ in re.findall(r"0x([0-9a-f]+)ul", rng_rook_h_.group(1))))
rng_root_ = os.path.join(rng_cache_, "nauty", "unpacked", "nauty2_9_3")
# A cache handed over by tests/run.sh's theorems area has the record's
# directory; without it there, the drivers' check below is not made. Only
# that check's bench/fetch.sh --verify-only establishes the record itself.
rng_has_dir_ = os.path.isdir(os.path.join(rng_cache_, "nauty"))
if os.environ.get("VCC_TRACKER_RECORD_CACHE"):
    check("packages: VCC_TRACKER_RECORD_CACHE, the theorems area's cache, has a nauty directory",
          rng_has_dir_)
if rng_has_dir_ and shutil.which("gcc"):
    rng_bad_ = []
    with tempfile.TemporaryDirectory(prefix="vcc-tracker-nautyrng-", dir=os.environ.get("TMPDIR") or "/var/tmp") as rng_dir_:
        rng_ver_ok_, rng_ver_out_ = childenv.verify_records(["nauty"], cache=rng_cache_, tmpdir=rng_dir_)
        if not rng_ver_ok_:
            rng_bad_.append("bench/fetch.sh --verify-only refuses the nauty record")
        # Each row's registered include directories, in its order
        # (programs.toml: repo_incs, then incs).
        rng_incs_ = {"canon16": ["-I", rng_pkg_, "-I", rng_root_], "canonio": ["-I", rng_root_]}
        for drv_ in ("canon16", "canonio") if rng_ver_ok_ else ():
            for rng_ in ("naurng", "rngstub"):
                cmd_ = (["gcc", "-std=gnu17", "-O1", "-DWORDSIZE=64", "-DHAVE_HWLZCNT=0", "-DHAVE_HWPOPCNT=0"]
                        + rng_incs_[drv_] + ["-o", os.path.join(rng_dir_, f"{drv_}-{rng_}")]
                        + [os.path.join(rng_root_, u_) for u_ in ("nauty.c", "nautil.c", "naugraph.c", "schreier.c")]
                        + [os.path.join(rng_root_ if rng_ == "naurng" else rng_pkg_, rng_ + ".c"),
                           os.path.join(rng_pkg_, drv_ + ".c")])
                try:
                    r_ = procgroup.run_group(cmd_, 600, tmpdir=rng_dir_)
                    if r_.returncode != 0:
                        rng_bad_.append(f"gcc of {drv_} with {rng_}.c (status {r_.returncode}): "
                                        + r_.stderr.decode(errors="replace")[-400:])
                except subprocess.TimeoutExpired:
                    rng_bad_.append(f"gcc of {drv_} with {rng_}.c timed out")

        def rng_input_(n_, edges_):
            m_ = (n_ + 63) // 64
            rows_ = [[0] * m_ for _ in range(n_)]
            for a_, b_ in edges_:
                if a_ != b_:
                    rows_[a_][b_ // 64] |= 1 << (63 - b_ % 64)
                    rows_[b_][a_ // 64] |= 1 << (63 - a_ % 64)
            return n_.to_bytes(4, "little") + b"".join(w_.to_bytes(8, "little") for r_ in rows_ for w_ in r_)

        def rng_adj_(n_, body_):
            """The adjacency sets of the packed graph BODY of N_ vertices."""
            m_ = (n_ + 63) // 64
            words_ = [int.from_bytes(body_[8 * k_:8 * k_ + 8], "little") for k_ in range(n_ * m_)]
            return [{j_ for j_ in range(n_) if words_[i_ * m_ + j_ // 64] >> (63 - j_ % 64) & 1} for i_ in range(n_)]

        def rng_decode_(inp_, out_):
            """canonio's output for the input INP_ checked: (lab, canonical
            graph bytes), or None if it is not a permutation and the input
            relabelled by it."""
            n_ = int.from_bytes(inp_[:4], "little")
            m_ = (n_ + 63) // 64
            if len(out_) != 4 * n_ + 8 * n_ * m_:
                return None
            lab_ = [int.from_bytes(out_[4 * i_:4 * i_ + 4], "little") for i_ in range(n_)]
            if sorted(lab_) != list(range(n_)):
                return None
            g_, c_ = rng_adj_(n_, inp_[4:]), out_[4 * n_:]
            inv_ = {v_: i_ for i_, v_ in enumerate(lab_)}
            # The input relabelled, repacked (padding bits 0), byte for byte.
            if c_ != rng_input_(n_, [(i_, inv_[w_]) for i_ in range(n_) for w_ in g_[lab_[i_]]])[4:]:
                return None
            return lab_, c_
        rng_rand_ = random.Random(1224)
        pet_ = [(i_, (i_ + 1) % 5) for i_ in range(5)] + [(5 + i_, 5 + (i_ + 2) % 5) for i_ in range(5)] \
            + [(i_, 5 + i_) for i_ in range(5)]
        rng_graphs_ = [
            (1, []), (70, []), (65, [(i_, j_) for i_ in range(65) for j_ in range(i_ + 1, 65)]),
            (100, [(i_, (i_ + 1) % 100) for i_ in range(100)]),
            (73, [(i_, 33 + j_) for i_ in range(33) for j_ in range(40)]),
            (128, [(i_, i_ ^ (1 << k_)) for i_ in range(128) for k_ in range(7)]),
            (130, [(a_ + 10 * k_, b_ + 10 * k_) for k_ in range(13) for a_, b_ in pet_]),
            (101, [(i_, j_) for i_ in range(101) for j_ in range(i_ + 1, 101) if pow((j_ - i_) % 101, 50, 101) == 1]),
            (320, [(i_, (i_ + 1) % 320) for i_ in range(320)] + [(i_, (i_ + 7) % 320) for i_ in range(0, 320, 5)])] + [
            (n_, [(i_, j_) for i_ in range(n_) for j_ in range(i_ + 1, n_) if rng_rand_.random() < 0.3])
            for n_ in (30, 64, 65, 129, 200)]
        rng_pairs_ = []
        for n_, e_ in rng_graphs_:
            p_ = list(range(n_))
            rng_rand_.shuffle(p_)
            rng_pairs_.append((f"n={n_}", rng_input_(n_, e_), rng_input_(n_, [(p_[a_], p_[b_]) for a_, b_ in e_])))
        rook_p_ = list(range(16))
        rng_rand_.shuffle(rook_p_)
        rook_e_ = [(i_, j_) for i_, row_ in enumerate(rng_adj_(16, rng_rook_in_[4:])) for j_ in row_ if i_ < j_]
        rng_pairs_.append(("rook", rng_rook_in_, rng_input_(16, [(rook_p_[a_], rook_p_[b_]) for a_, b_ in rook_e_])))

        def rng_out_(exe_, stdin_):
            try:
                r_ = procgroup.run_group([os.path.join(rng_dir_, exe_)], 120, input=stdin_, tmpdir=rng_dir_)
                return r_.returncode, r_.stdout
            except subprocess.TimeoutExpired:
                return "timeout", b""
        if not rng_bad_:
            a_, b_ = rng_out_("canon16-naurng", b""), rng_out_("canon16-rngstub", b"")
            if not (a_ == b_ == (0, b"different\n")):
                rng_bad_.append(f"canon16: naurng {a_!r}, rngstub {b_!r}")
            for d_, i1_, i2_ in rng_pairs_:
                canons_ = []
                for i_ in (i1_, i2_):
                    a_, b_ = rng_out_("canonio-naurng", i_), rng_out_("canonio-rngstub", i_)
                    dec_ = rng_decode_(i_, b_[1]) if a_ == b_ and a_[0] == 0 else None
                    if dec_ is None:
                        rng_bad_.append(f"canonio on {d_}: naurng status {a_[0]}, rngstub status {b_[0]}"
                                        + (", outputs differ" if a_[1] != b_[1] else ", not the input relabelled"))
                        break
                    canons_.append(dec_[1])
                else:
                    if canons_[0] != canons_[1]:
                        rng_bad_.append(f"canonio on {d_}: the relabelled graph's canonical graph differs")
            for d_, i_ in (("n = 0", (0).to_bytes(4, "little")),
                           ("n = 2^23 + 1", (2 ** 23 + 1).to_bytes(4, "little") + bytes(64)),
                           ("a 3-byte header", (16).to_bytes(4, "little")[:3]),
                           ("an input one byte short", rng_rook_in_[:-1])):
                for exe_ in ("canonio-naurng", "canonio-rngstub"):
                    r_ = rng_out_(exe_, i_)
                    if r_ != (1, b""):
                        rng_bad_.append(f"{exe_} on {d_}: {r_[0]}, {len(r_[1])} bytes written, not 1 and none")
            # The drivers' own branches, through stubs (-O0, so that glibc's
            # extern-inline putchar is not used): canonio.c and canon16.c
            # built with malloc, densenauty and putchar renamed to wrappers
            # (the driver alone: nauty's own calls are not renamed) that make
            # reaching allocation exit status 3 (LVCC_T_NOALLOC), return null
            # at the Nth allocation (LVCC_T_NULL_AT), set stats.errstatus at
            # the Nth densenauty call and exit 4 at a call after it
            # (LVCC_T_ERR_AT), or return EOF at the Nth putchar, writing
            # nothing (LVCC_T_EOF_AT) or its byte (LVCC_T_EOF_WRITTEN_AT; both
            # Libc.putcharS's EOF responses), and exit 5 at a putchar after it.
            # The parent's LVCC_T_* variables are not passed on.
            with open(os.path.join(rng_dir_, "stub.c"), "w") as f:
                f.write("#include <stdio.h>\n#include <stdlib.h>\n#include \"nauty.h\"\n"
                        "static long dn, pc, ma, erred;\n"
                        "void *lvcc_t_malloc(size_t n) {\n  const char *e = getenv(\"LVCC_T_NULL_AT\");\n"
                        "  if (getenv(\"LVCC_T_NOALLOC\")) exit(3);\n"
                        "  if (e && atol(e) == ++ma) return NULL;\n  return malloc(n);\n}\n"
                        "void lvcc_t_densenauty(graph *g, int *lab, int *ptn, int *orbits, optionblk *o, statsblk *st,"
                        " int m, int n, graph *h) {\n  const char *e = getenv(\"LVCC_T_ERR_AT\");\n"
                        "  if (erred) exit(4);\n"
                        "  densenauty(g, lab, ptn, orbits, o, st, m, n, h);\n"
                        "  if (e && atol(e) == ++dn) { st->errstatus = 1; erred = 1; }\n}\n"
                        "int lvcc_t_putchar(int c) {\n  const char *e = getenv(\"LVCC_T_EOF_AT\");\n"
                        "  const char *w = getenv(\"LVCC_T_EOF_WRITTEN_AT\");\n  ++pc;\n"
                        "  if (e && atol(e) == pc) return EOF;\n"
                        "  if (w && atol(w) == pc) { putchar(c); return EOF; }\n"
                        "  if ((e && atol(e) < pc) || (w && atol(w) < pc)) exit(5);\n"
                        "  return putchar(c);\n}\n")
            for drv_ in ("canon16", "canonio"):
                gcc_ = ["gcc", "-std=gnu17", "-O0", "-DWORDSIZE=64", "-DHAVE_HWLZCNT=0", "-DHAVE_HWPOPCNT=0"] \
                    + rng_incs_[drv_]
                # Only the driver is compiled with the renames.
                for what_, cmd_ in (("compile", gcc_ + ["-Dmalloc=lvcc_t_malloc", "-Ddensenauty=lvcc_t_densenauty",
                                                       "-Dputchar=lvcc_t_putchar", "-c", "-o",
                                                       os.path.join(rng_dir_, f"{drv_}-stub.o"),
                                                       os.path.join(rng_pkg_, drv_ + ".c")]),
                                    ("link", gcc_ + ["-o", os.path.join(rng_dir_, f"{drv_}-stub")]
                                     + [os.path.join(rng_root_, u_) for u_ in ("nauty.c", "nautil.c", "naugraph.c",
                                                                             "schreier.c")]
                                     + [os.path.join(rng_pkg_, "rngstub.c"), os.path.join(rng_dir_, "stub.c"),
                                        os.path.join(rng_dir_, f"{drv_}-stub.o")])):
                    try:
                        r_ = procgroup.run_group(cmd_, 600, tmpdir=rng_dir_)
                        if r_.returncode != 0:
                            rng_bad_.append(f"gcc of the {drv_} stub ({what_}, status {r_.returncode}): "
                                            + r_.stderr.decode(errors="replace")[-400:])
                            break
                    except subprocess.TimeoutExpired:
                        rng_bad_.append(f"gcc of the {drv_} stub ({what_}) timed out")
                        break

            def rng_stub_(exe_, stdin_, **env_):
                try:
                    base_ = {k_: v_ for k_, v_ in os.environ.items() if not k_.startswith("LVCC_T_")}
                    r_ = procgroup.run_group([os.path.join(rng_dir_, exe_)], 120, input=stdin_, tmpdir=rng_dir_,
                                             env=dict(base_, **env_))
                    return r_.returncode, r_.stdout
                except subprocess.TimeoutExpired:
                    return "timeout", b""
            full_ = rng_out_("canonio-rngstub", rng_rook_in_)[1]
            for d_, exe_, i_, env_, want_ in (
                    ("canon16, nauty's error at its first call", "canon16-stub", b"", {"LVCC_T_ERR_AT": "1"}, (1, b"")),
                    ("canon16, nauty's error at its second call", "canon16-stub", b"", {"LVCC_T_ERR_AT": "2"}, (1, b"")),
                    ("canon16, no error", "canon16-stub", b"", {}, (0, b"different\n")),
                    ("canonio, nauty's error", "canonio-stub", rng_rook_in_, {"LVCC_T_ERR_AT": "1"}, (1, b"")),
                    ("canonio, EOF at a label byte", "canonio-stub", rng_rook_in_, {"LVCC_T_EOF_AT": "2"},
                     (1, full_[:1])),
                    ("canonio, EOF at a graph byte", "canonio-stub", rng_rook_in_, {"LVCC_T_EOF_AT": "70"},
                     (1, full_[:69])),
                    ("canonio, EOF after writing a label byte", "canonio-stub", rng_rook_in_,
                     {"LVCC_T_EOF_WRITTEN_AT": "2"}, (1, full_[:2])),
                    ("canonio, EOF after writing a graph byte", "canonio-stub", rng_rook_in_,
                     {"LVCC_T_EOF_WRITTEN_AT": "70"}, (1, full_[:70])),
                    *((f"canonio, allocation {k_} of 5 null", "canonio-stub", rng_rook_in_, {"LVCC_T_NULL_AT": str(k_)},
                       (1, b"")) for k_ in range(1, 6)),
                    ("canonio, no error", "canonio-stub", rng_rook_in_, {}, (0, full_)),
                    ("canonio, n = 2^23 reaches allocation", "canonio-stub", (2 ** 23).to_bytes(4, "little"),
                     {"LVCC_T_NOALLOC": "1"}, (3, b"")),
                    ("canonio, n = 2^23 + 1 does not", "canonio-stub", (2 ** 23 + 1).to_bytes(4, "little"),
                     {"LVCC_T_NOALLOC": "1"}, (1, b"")),
                    ("canonio, n = 0 does not", "canonio-stub", (0).to_bytes(4, "little"),
                     {"LVCC_T_NOALLOC": "1"}, (1, b""))):
                if not rng_bad_ or not rng_bad_[-1].startswith("gcc of the"):
                    r_ = rng_stub_(exe_, i_, **env_)
                    if r_ != want_ or len(full_) != 4 * 16 + 8 * 16:
                        rng_bad_.append(f"{d_}: {r_[0]}, {len(r_[1])} bytes written")
            # rngstub.c's ran_nextran aborts (SIGABRT, before it returns),
            # called from a program of its own, which writes nothing and
            # first turns off its core dump (RLIMIT_CORE 0) and makes itself
            # not dumpable (PR_SET_DUMPABLE 0), so the abort leaves no core
            # file and starts no core-dump helper, which took seconds a call
            # and passed the 120 s limit under load (docs/TESTING.md,
            # *Deliberate crashes and the core-dump helper*). If prctl fails
            # it writes a byte, so the check fails rather than passing slowly.
            with open(os.path.join(rng_dir_, "callrng.c"), "w") as f:
                f.write("#include <sys/prctl.h>\n#include <sys/resource.h>\n#include <unistd.h>\n"
                        "unsigned long long ran_nextran(void);\n"
                        "int main(void) {\n  struct rlimit r = {0, 0};\n  setrlimit(RLIMIT_CORE, &r);\n"
                        "  if (prctl(PR_SET_DUMPABLE, 0UL, 0UL, 0UL, 0UL) != 0) (void)write(1, \"P\", 1);\n"
                        "  return (int)ran_nextran();\n}\n")
            try:
                # (naurng.h, which rngstub.c includes, needs nauty.h's
                # configuration: the rows' defines and the release's headers.)
                r_ = procgroup.run_group(["gcc", "-std=gnu17", "-O1", "-DWORDSIZE=64", "-DHAVE_HWLZCNT=0",
                                          "-DHAVE_HWPOPCNT=0", "-I", rng_root_, "-o", os.path.join(rng_dir_, "callrng"),
                                          os.path.join(rng_dir_, "callrng.c"), os.path.join(rng_pkg_, "rngstub.c")],
                                         600, tmpdir=rng_dir_)
                if r_.returncode != 0:
                    rng_bad_.append(f"gcc of rngstub.c's caller (status {r_.returncode})")
                elif (a_ := rng_out_("callrng", b"")) != (-signal.SIGABRT, b""):
                    rng_bad_.append(f"rngstub.c's ran_nextran, called: status {a_[0]} and {len(a_[1])} bytes written,"
                                    f" not status {-signal.SIGABRT} (SIGABRT) and none")
            except subprocess.TimeoutExpired:
                rng_bad_.append("gcc of rngstub.c's caller timed out")
    check(f"packages: nauty's theorem drivers, built with naurng.c and with rngstub.c, give the same verified output"
          f" (canon16 different; canonio on {len(rng_pairs_)} graphs, the rook's fixture among them, each also"
          f" relabelled, with the same canonical graph) and refuse 4 bad inputs; through stubs, their error,"
          f" EOF and order-bound branches; rngstub.c's ran_nextran aborts when called"
          + (f": {'; '.join(rng_bad_[:3])}" if rng_bad_ else ""), not rng_bad_)
QUAKE_SRCS = ["cd_null.c", "cl_demo.c", "cl_input.c", "cl_main.c", "cl_parse.c", "cl_tent.c", "cmd.c", "common.c",
              "console.c", "crc.c", "cvar.c", "d_edge.c", "d_fill.c", "d_init.c", "d_modech.c", "d_part.c",
              "d_polyse.c", "d_scan.c", "d_sky.c", "d_sprite.c", "d_surf.c", "d_vars.c", "d_zpoint.c", "draw.c",
              "host.c", "host_cmd.c", "in_null.c", "keys.c", "mathlib.c", "menu.c", "model.c", "net_loop.c",
              "net_main.c", "net_none.c", "nonintel.c", "pr_cmds.c", "pr_edict.c", "pr_exec.c", "r_aclip.c",
              "r_alias.c", "r_bsp.c", "r_draw.c", "r_edge.c", "r_efrag.c", "r_light.c", "r_main.c", "r_misc.c",
              "r_part.c", "r_sky.c", "r_sprite.c", "r_surf.c", "r_vars.c", "sbar.c", "screen.c", "snd_null.c",
              "sv_main.c", "sv_move.c", "sv_phys.c", "sv_user.c", "sys_null.c", "vid_null.c", "wad.c",
              "world.c", "zone.c", "net_vcr.c"]
# Each row reads the record docs/TRACKER.md's table gives it.
check("programs.toml: each package row uses the record docs/TRACKER.md gives it",
      {n_: prow_[n_].get("record") for n_ in ("nauty-geng", "quake", "glibc-libm", "sqlite3-shell", "linux-lib",
                                               *LEAN_ROWS)}
      == {"nauty-geng": "nauty", "quake": "quake", "glibc-libm": "glibc-libm", "sqlite3-shell": "sqlite",
          "linux-lib": "linux-lib", **{n_: "lean4-compile-bench" for n_ in LEAN_ROWS}}
      and manifest_.get("sqlite", {}).get("kind") == "bench")
# Every repository file a package row names exists (its own sources,
# include directories, generation script and input).
prepo_ = [(n_, f_) for n_ in ("nauty-geng", "nauty-dreadnaut", "nauty-dreadnaut-dense", "nauty-dreadnaut-dense-w64", "quake", "glibc-libm", "sqlite3-shell", "linux-lib",
                              *LEAN_ROWS)
          for f_ in (prow_[n_].get("repo_srcs", []) + prow_[n_].get("repo_incs", [])
                     + prow_[n_].get("gen", [])[:1] + ([prow_[n_]["stdin"]] if prow_[n_].get("stdin") else []))]
check("programs.toml: every repository input a package row names exists"
      + "".join(f"; missing {n_}: {f_}" for n_, f_ in prepo_ if not os.path.exists(os.path.join(ROOT, f_))),
      prepo_ and all(os.path.exists(os.path.join(ROOT, f_)) for _, f_ in prepo_))
check("programs.toml: each package row has all its units, its own files, and links",
      prow_["nauty-geng"]["srcs"] == ["geng.c", "gtools.c", "nauty.c", "nautil.c", "naugraph.c", "schreier.c", "naurng.c"]
      and prow_["quake"]["srcs"] == QUAKE_SRCS
      # Quake's sin and cos and the shell's math functions: both link libm.
      and prow_["quake"].get("libs") == ["-lm"] and prow_["sqlite3-shell"].get("libs") == ["-lm"]
      and prow_["quake"]["repo_srcs"] == ["scripts/tracker/packages/quake/chase-unit.c",
                                          "scripts/tracker/packages/quake/glue.c",
                                          "scripts/tracker/packages/quake/view-unit.c"]
      and prow_["glibc-libm"]["repo_srcs"] == ["scripts/tracker/packages/glibc-libm/driver.c"]
      and prow_["glibc-libm"]["repo_incs"] == ["scripts/tracker/packages/glibc-libm/include"]
      and prow_["linux-lib"]["srcs"] == ["lib/sort.c", "lib/list_sort.c", "lib/crc32.c", "lib/zlib_inflate/inflate.c",
                                         "lib/zlib_inflate/inftrees.c", "lib/zlib_inflate/inffast.c",
                                         "lib/zlib_inflate/infutil.c"]
      and prow_["linux-lib"]["repo_incs"] == ["scripts/tracker/packages/linux/include"]
      and "-DCONFIG_64BIT=1" in prow_["linux-lib"]["defs"]
      and all(prow_[n_]["link"] is True for n_ in ("nauty-geng", "glibc-libm", "sqlite3-shell", "linux-lib", *LEAN_ROWS))
      and prow_["sqlite3-shell"]["run"] is True)
# view-unit.c renames the three names of view.c's
# `extern int in_forward, in_forward2, in_back;`, two of which (in_forward
# and in_back) cl_input.c defines with an incompatible type (C17 6.2.7p2):
# preprocessed with a stand-in view.c holding that line (independent of
# the package fetch), none of the three names is left.
with tempfile.TemporaryDirectory(prefix="vcc-tracker-view-") as vstub_:
    with open(os.path.join(vstub_, "view.c"), "w", encoding="utf-8") as f:
        f.write("extern\tint\t\t\tin_forward, in_forward2, in_back;\n")
    vpp_ = subprocess.run(["gcc", "-E", "-P", "-I", vstub_, os.path.join(ROOT, "scripts/tracker/packages/quake/view-unit.c")],
                          capture_output=True, text=True)
vtoks_ = re.findall(r"[A-Za-z_][A-Za-z0-9_]*", vpp_.stdout)
check("programs.toml: view-unit.c renames view.c's in_forward, in_forward2 and in_back",
      vpp_.returncode == 0
      and all(n_ not in vtoks_ for n_ in ("in_forward", "in_forward2", "in_back"))
      and all(n_ in vtoks_ for n_ in ("tracker_view_in_forward", "tracker_view_in_forward2", "tracker_view_in_back")))
# The Lean-emitted rows' sources are at the toolchain lean-toolchain names.
with open(os.path.join(ROOT, "lean-toolchain"), encoding="utf-8") as f:
    ltag_ = f.read().strip().split(":", 1)[1]
lrev_ = manifest_.get("lean4-compile-bench", {}).get("revision", "")
lsha_ = re.match(r"git ([0-9a-f]{40}) \(tag ([^,)]+)", lrev_)
with open(os.path.join(ROOT, "tests", "MANIFEST"), encoding="utf-8") as f:
    lrec_ = re.search(r"(?ms)^\[lean4-compile-bench\]\n(.*?)(?:\n\n|\Z)", f.read()).group(1)
lfetch_ = re.findall(r"(?m)^fetch: \S+ \S+ (\S+)$", lrec_)
lurls_ = [(re.match(r"https://raw\.githubusercontent\.com/leanprover/lean4/([0-9a-f]{40})/\S+$", u_) or
           re.match(r"()", "")).group(1) for u_ in lfetch_]
check("packages: the Lean benchmark sources are pinned at lean-toolchain's tag, every fetch at that commit",
      lsha_ is not None and lsha_.group(2) == ltag_ and lurls_ and all(u_ == lsha_.group(1) for u_ in lurls_))
# Every fetch is the file it names, at that commit, and the set is the
# licence and the sources of the three Lean rows, no more, no fewer.
lmap_ = re.findall(r"(?m)^fetch: \S+ (\S+) (\S+)$", lrec_)
check("packages: the Lean record fetches LICENSE and each Lean row's source, each from its own path at the commit",
      lsha_ is not None
      and all(u_ == f"https://raw.githubusercontent.com/leanprover/lean4/{lsha_.group(1)}/{d_}" for d_, u_ in lmap_)
      and sorted(d_ for d_, _ in lmap_)
      == sorted(["LICENSE"] + [f"tests/compile_bench/{s_}.lean" for s_ in LEAN_ROWS.values()]))
# emit.sh runs lean through `elan run TOOLCHAIN lean` and stops, writing
# no C, when its githash is not the record's commit. A stand-in elan on
# PATH answers with another commit, then the right one (and then writes
# the C and names a stand-in prefix); a decoy `lean`, ahead of it on PATH,
# must never run.
lfake_ = tempfile.mkdtemp(prefix="vcc-tracker-lean-")
# A stand-in toolchain prefix: lean.h, and of the optional static
# libraries only libc++.a and libuv.a.
os.makedirs(os.path.join(lfake_, "prefix", "include", "lean"))
os.makedirs(os.path.join(lfake_, "prefix", "lib", "lean"))
for a_ in ("libc++.a", "libuv.a", "lean/libInit.a", "lean/libleanrt.a", "lean/libcadical.a"):
    open(os.path.join(lfake_, "prefix", "lib", a_), "w").close()
open(os.path.join(lfake_, "prefix", "include", "lean", "lean.h"), "w").close()
# The record's sources under ROOT, which the stand-in lean must be given.
os.makedirs(os.path.join(lfake_, "tests", "compile_bench"))
for s_ in LEAN_ROWS.values():
    open(os.path.join(lfake_, "tests", "compile_bench", s_ + ".lean"), "w").close()
with open(os.path.join(lfake_, "lean"), "w") as f:
    f.write('#!/bin/sh\necho decoy >> "' + lfake_ + '/calls"\nexit 7\n')
os.chmod(os.path.join(lfake_, "lean"), 0o755)
for lh_, ltag2_ in (("0" * 40, "wrong"), (lsha_.group(1) if lsha_ else "", "right")):
    with open(os.path.join(lfake_, "elan"), "w") as f:
        f.write('#!/bin/sh\necho "$*${LEAN_PATH+ LEAN_PATH=set}" >> "' + lfake_ + '/calls"\n'
                'case "$4" in --githash) echo ' + lh_ + ';;\n'
                ' --print-prefix) echo "' + lfake_ + '/prefix";;\n'
                # Exactly: --root=ROOT/tests/compile_bench -c OUT
                # ROOT/tests/compile_bench/NAME.lean, an existing file.
                ' --root=*) [ "$4" = "--root=' + lfake_ + '/tests/compile_bench" ] && [ "$5" = -c ] && [ "$#" = 7 ]'
                ' && [ "$7" = "' + lfake_ + '/tests/compile_bench/$(basename "$7")" ] && [ -f "$7" ]'
                ' && echo "/* emitted from $7 */" > "$6" || exit 8;;\n'
                ' *) exit 9;; esac\n')
    os.chmod(os.path.join(lfake_, "elan"), 0o755)
    lgen_ = tempfile.mkdtemp(dir=lfake_)
    lp_ = subprocess.run(["bash", os.path.join(ROOT, "scripts", "tracker", "packages", "lean", "emit.sh"),
                          lfake_, lgen_, "binarytrees"], cwd=ROOT, capture_output=True, text=True,
                         env=dict(os.environ, PATH=lfake_ + os.pathsep + os.environ.get("PATH", ""),
                                  LEAN_PATH=os.path.join(lfake_, "shadow")))
    lcalls_ = open(os.path.join(lfake_, "calls")).read().splitlines()
    os.remove(os.path.join(lfake_, "calls"))
    lrun_ = "run leanprover/lean4:" + ltag_ + " lean "
    if ltag2_ == "wrong":
        check("packages: emit.sh refuses a lean whose githash is not the record's commit, writing no C",
              lp_.returncode == 2 and "not the [lean4-compile-bench] record's" in lp_.stderr
              and os.listdir(lgen_) == [] and lcalls_ == [lrun_ + "--githash"])
    else:
        check("packages: emit.sh runs lean-toolchain's lean through elan run, with no LEAN_PATH, never PATH's lean",
              lp_.returncode == 0 and len(lcalls_) == 3
              and all(c_.startswith(lrun_) for c_ in lcalls_)
              and not any("LEAN_PATH=set" in c_ or c_ == "decoy" for c_ in lcalls_))
        llib_ = os.path.join(lfake_, "prefix", "lib")
        lla_ = open(os.path.join(lgen_, "link-args")).read().splitlines() if os.path.isfile(
            os.path.join(lgen_, "link-args")) else None
        check("packages: emit.sh writes the C, the lean.h include path and the runtime's link arguments",
              lp_.returncode == 0
              and open(os.path.join(lgen_, "binarytrees.c")).read().startswith("/* emitted from ")
              and "compile_bench/binarytrees.lean" in open(os.path.join(lgen_, "binarytrees.c")).read()
              and os.path.realpath(os.path.join(lgen_, "lean")) == os.path.realpath(os.path.join(lfake_, "prefix", "include", "lean"))
              and lla_ == [llib_ + "/lean/" + a_ for a_ in ("libInit.a", "libleanrt.a", "libInit.a", "libleanrt.a",
                                                             "libcadical.a")]
                         + [llib_ + "/libc++.a", llib_ + "/libuv.a", "-lpthread", "-ldl", "-lm"])
        def emit_(name_):
            g_ = tempfile.mkdtemp(dir=lfake_)
            return g_, subprocess.run(["bash", os.path.join(ROOT, "scripts", "tracker", "packages", "lean", "emit.sh"),
                                       lfake_, g_, name_], cwd=ROOT, capture_output=True, text=True,
                                      env=dict(os.environ, PATH=lfake_ + os.pathsep + os.environ.get("PATH", "")))
        # Each Lean row's source, and every optional archive when all are
        # shipped, in order.
        for a_ in ("libc++abi.a", "libgmp.a"):
            open(os.path.join(llib_, a_), "w").close()
        lall_ = {n_: emit_(s_) for n_, s_ in LEAN_ROWS.items()}
        # Each row's whole link-args, in order: the runtime's archives, then
        # every optional one shipped, then the system libraries.
        lwant_ = ([llib_ + "/lean/" + a_ for a_ in ("libInit.a", "libleanrt.a", "libInit.a", "libleanrt.a",
                                                     "libcadical.a")]
                  + [llib_ + "/" + a_ for a_ in ("libc++.a", "libc++abi.a", "libgmp.a", "libuv.a")]
                  + ["-lpthread", "-ldl", "-lm"])
        check("packages: emit.sh emits each Lean row's source, linking every optional archive shipped, in order",
              all(p_.returncode == 0 and open(os.path.join(g_, s_ + ".c")).read()
                  == f"/* emitted from {lfake_}/tests/compile_bench/{s_}.lean */\n"
                  and os.path.isfile(os.path.join(g_, "link-args"))
                  and open(os.path.join(g_, "link-args")).read().splitlines() == lwant_
                  for (g_, p_), s_ in zip(lall_.values(), LEAN_ROWS.values())))
        # Without any one of the runtime's archives emit.sh stops, rather
        # than leave the linker to find a library elsewhere.
        lmiss_ = {}
        for a_ in ("libInit.a", "libleanrt.a", "libcadical.a"):
            os.rename(os.path.join(llib_, "lean", a_), os.path.join(llib_, "lean", a_ + ".away"))
            lmiss_[a_] = emit_("binarytrees")
            os.rename(os.path.join(llib_, "lean", a_ + ".away"), os.path.join(llib_, "lean", a_))
        # Nor does it go on without the toolchain's own lean.h.
        os.remove(os.path.join(lfake_, "prefix", "include", "lean", "lean.h"))
        lgen4_ = tempfile.mkdtemp(dir=lfake_)
        lp4_ = subprocess.run(["bash", os.path.join(ROOT, "scripts", "tracker", "packages", "lean", "emit.sh"),
                               lfake_, lgen4_, "binarytrees"], cwd=ROOT, capture_output=True, text=True,
                              env=dict(os.environ, PATH=lfake_ + os.pathsep + os.environ.get("PATH", "")))
        check("packages: emit.sh stops when the toolchain lacks any one of the runtime's archives, writing no link-args",
              all(p_.returncode == 2 and f"has no {a_}" in p_.stderr
                  and not os.path.exists(os.path.join(g_, "link-args")) for a_, (g_, p_) in lmiss_.items()))
        check("packages: emit.sh stops when the toolchain has no lean.h of its own, linking no header in",
              lp4_.returncode == 2 and "has no include/lean/lean.h" in lp4_.stderr
              and not os.path.lexists(os.path.join(lgen4_, "lean"))
              and not os.path.exists(os.path.join(lgen4_, "link-args")))
        # Lean reports an elaboration error on stdout: emit.sh lets it
        # through, so the collector's log of the failed step has the cause.
        with open(os.path.join(lfake_, "elan"), "w") as f:
            f.write('#!/bin/sh\ncase "$4" in --githash) echo ' + lh_ + ';;\n'
                    ' --root=*) echo "binarytrees.lean:3:4: error: unknown identifier \'nope\'"; exit 1;;\n'
                    ' *) exit 9;; esac\n')
        lp3_ = subprocess.run(["bash", os.path.join(ROOT, "scripts", "tracker", "packages", "lean", "emit.sh"),
                               lfake_, tempfile.mkdtemp(dir=lfake_), "binarytrees"], cwd=ROOT, capture_output=True,
                              text=True, env=dict(os.environ, PATH=lfake_ + os.pathsep + os.environ.get("PATH", "")))
        check("packages: emit.sh passes lean's error on stdout through when the emission fails",
              lp3_.returncode == 1 and "unknown identifier 'nope'" in lp3_.stdout)
shutil.rmtree(lfake_, ignore_errors=True)
# (4) the five new tool records are fetched only by the tracker workflow:
# not by the gate, CI, the nightly job or tests/run.sh, with one exception.
# tests/run.sh's theorems area fetches nauty (bench/fetch.sh --kind=tool --
# nauty, with BENCH_MANIFEST set to the checkout's tests/MANIFEST in the
# command, so an inherited BENCH_MANIFEST is not what it reads, #1610),
# because nauty-canon16 and nauty-canonio are the first theorem rows on a
# fetched record, and their parse trees' replay (theorem-ast.py --check)
# must stay byte for byte under the gate (ledger 217 c). The check is
# textual. The exception is one line, exactly THEOREM_FETCH_LINE (the `if`
# whose condition is that fetch of that one record, and its redirection),
# once in run.sh, between the `if area theorems; then` line and the
# `fi # theorems` line; and between those lines the phrases "theorem rows'
# record nauty" and "the record nauty". Nothing else in run.sh or in a
# workflow (.yml or .yaml, all but .github/workflows/tracker.yml itself)
# names a record.
def scanned_workflows_(rels):
    """The workflow paths (relative to ROOT) of RELS that check (4) scans."""
    return [r_ for r_ in rels if r_.endswith((".yml", ".yaml"))
            and r_ != os.path.join(".github", "workflows", "tracker.yml")]
others_ = {}
wf_rels_ = sorted(os.path.relpath(x, ROOT) for x in glob.glob(os.path.join(ROOT, ".github", "workflows", "*.yml"))
                  + glob.glob(os.path.join(ROOT, ".github", "workflows", "*.yaml")))
for rel_ in ["tests/run.sh"] + scanned_workflows_(wf_rels_):
    with open(os.path.join(ROOT, rel_), encoding="utf-8") as f:
        others_[rel_] = f.read()
wf_probe_ = [os.path.join(".github", "workflows", n_) for n_ in ("tracker.yml", "other-tracker.yml", "x.yaml", "y.yml")]
check("packages: check (4) scans every .yml and .yaml workflow but .github/workflows/tracker.yml (other-tracker.yml"
      " and x.yaml included), and the checkout's workflows but tracker.yml",
      scanned_workflows_(wf_probe_) == wf_probe_[1:]
      and sorted(k_ for k_ in others_ if k_ != "tests/run.sh")
      == sorted(r_ for r_ in wf_rels_ if r_ != os.path.join(".github", "workflows", "tracker.yml")))
THEOREM_FETCH = 'BENCH_MANIFEST="$root/tests/MANIFEST" bash "$root/bench/fetch.sh" --kind=tool -- nauty'
THEOREM_FETCH_LINE = ('if BENCH_CACHE=$thm_cache TMPDIR=${TMPDIR:-/var/tmp} ' + THEOREM_FETCH
                      + ' > "$out/theorem-fetch.log" 2>&1; then')
THEOREM_FETCH_RE = re.compile(r"(?m)^" + re.escape(THEOREM_FETCH_LINE) + r"$")
THEOREM_PHRASES_RE = re.compile(r"theorem rows' record nauty|the record nauty")
def run_sh_fetch_(text):
    """(whether TEXT has the line THEOREM_FETCH_LINE exactly once, and that
    one between the first `if area theorems; then` line and the next
    `fi # theorems` line; TEXT with, between those lines, that line and
    the two phrases removed)."""
    m_ = re.search(r"(?ms)^if area theorems; then\n(.*?)^fi # theorems$", text)
    if m_ is None:
        return False, text
    a_, b_ = m_.span(1)
    once_ = len(THEOREM_FETCH_RE.findall(text)) == 1 and len(THEOREM_FETCH_RE.findall(text[a_:b_])) == 1
    return once_, text[:a_] + THEOREM_PHRASES_RE.sub("", THEOREM_FETCH_RE.sub("", text[a_:b_])) + text[b_:]
def record_names_(text):
    """The PACKAGE_RECORDS TEXT names."""
    return [r_ for r_ in PACKAGE_RECORDS if re.search(rf"(?<![\w-]){re.escape(r_)}(?![\w-])", text)]
def run_sh_records_ok_(text):
    once_, rest_ = run_sh_fetch_(text)
    return once_ and not record_names_(rest_)
fetch_once_, others_["tests/run.sh"] = run_sh_fetch_(others_["tests/run.sh"])
check("packages: the five new tool records are fetched by the tracker workflow only, never by the gate, CI, the nightly job"
      " or tests/run.sh, but nauty, once, in tests/run.sh's theorems area (the theorem rows' record, with the"
      " checkout's tests/MANIFEST as BENCH_MANIFEST)",
      packages_fetched_(fetch_) and fetch_once_
      and not [(rel_, r_) for rel_, t_ in others_.items() for r_ in record_names_(t_)])
# The run.sh half of that check, on texts: the accepted shape, then each
# way of leaving it, which it refuses; those named "(count)" are refused by
# the count itself, before the scan for record names.
rf_ok_ = ('if area theorems; then\n' + THEOREM_FETCH_LINE + '\n'
          '  pass "theorems: provides the theorem rows\' record nauty"\nelse\n  echo "SKIP the record nauty"\nfi\n'
          'fi # theorems\n')
rf_bad_ = {
    "the BENCH_MANIFEST assignment removed (count)": rf_ok_.replace('BENCH_MANIFEST="$root/tests/MANIFEST" ', ""),
    "a longer name ending in BENCH_MANIFEST (count)": rf_ok_.replace("BENCH_MANIFEST=", "VCC_BENCH_MANIFEST="),
    "another record whose name starts nauty (count)": rf_ok_.replace("-- nauty >", "-- nauty-canon16 >"),
    "a second record after nauty (count)": rf_ok_.replace("-- nauty >", "-- nauty cerberus >"),
    "the fetch echoed, not run (count)": rf_ok_.replace("if BENCH_CACHE=", "if echo BENCH_CACHE="),
    "the fetch line commented out (count)": rf_ok_.replace(THEOREM_FETCH_LINE, "# " + THEOREM_FETCH_LINE),
    "the fetch after the theorems block (count)": rf_ok_.replace(THEOREM_FETCH_LINE, "if true; then")
                                                 + THEOREM_FETCH_LINE + "\n",
    "a second fetch outside the block (count)": rf_ok_ + THEOREM_FETCH_LINE + "\n",
    "the block's closing marker missing (count)": rf_ok_.replace("fi # theorems\n", "fi\n"),
    "the fetch with no area guard (count)": rf_ok_.replace("if area theorems; then\n", "").replace("fi # theorems\n", ""),
    "a result phrase outside the block": rf_ok_ + 'echo "the record nauty"\n',
    "the other phrase outside the block": rf_ok_ + "# the theorem rows' record nauty\n",
}
check("packages: check (4)'s run.sh test accepts the theorems block's one fetch and refuses each of: "
      + "; ".join(rf_bad_),
      run_sh_records_ok_(rf_ok_)
      and not [k_ for k_, t_ in rf_bad_.items() if run_sh_records_ok_(t_)]
      and not [k_ for k_, t_ in rf_bad_.items() if k_.endswith("(count)") and run_sh_fetch_(t_)[0]])
# (1) our stand-ins, drivers and steps say they copy nothing. Binary data
# files, which cannot carry a header, are listed here one by one, each with
# the check that pins its content: nauty-canonio's stdin is canon16.h's
# rook's graph ("canonio-rook.in is canon16.h's rook's graph", above).
PACKAGE_BINARY_DATA = ["scripts/tracker/packages/nauty/canonio-rook.in"]
pk_ = sorted(x for x in glob.glob(os.path.join(ROOT, "scripts", "tracker", "packages", "**", "*"), recursive=True)
             if os.path.isfile(x) and os.path.relpath(x, ROOT) not in PACKAGE_BINARY_DATA)
def head_(x):
    """X's first lines, with comment line breaks (`\\n *`, `\\n#`) as spaces."""
    with open(x, encoding="utf-8") as f:
        return re.sub(r"\s*\n\s*(?:\*(?!/)|#)?\s*", " ", f.read(3000))
check("packages: every file of ours is Apache-2.0; every stand-in header, driver and step says it copies nothing",
      pk_ and all("SPDX-License-Identifier: Apache-2.0" in head_(x) for x in pk_)
      and all(re.search(r"no code was copied|nothing was copied|nothing copied", head_(x))
              for x in pk_ if x.endswith((".c", ".sh")) or (x.endswith(".h") and "inflate-data" not in x)))
# (2) and (3) in the docs; (3) also in the workflow: the Pages artefact is
# the generated site, and only results.json is copied into it.
with open(os.path.join(ROOT, "docs", "TRACKER.md"), encoding="utf-8") as f:
    tdoc_ = f.read()
pkdoc_ = tdoc_.split("## Packages", 1)[1].split("\n## ", 1)[0] if "## Packages" in tdoc_ else ""
check("docs/TRACKER.md: the packages are compile inputs only, not reference material, under the clean-room rule",
      "compile inputs only" in pkdoc_ and "not reference material" in pkdoc_ and "clean-room" in pkdoc_
      and all(f"`[{r_}]`" in pkdoc_ for r_ in PACKAGE_RECORDS))
gen_step_ = re.search(r"(?ms)- name: Generate the pages\n(.*?)\n\n", wf).group(1)
check("tracker.yml: the witness check warns, and never fails the build (only another exit status does)",
      "--check-witnesses || rc=$?" in gen_step_ and 'if [ "$rc" = 3 ]; then\n            echo "::warning::' in gen_step_
      and [ln_.strip() for ln_ in gen_step_.splitlines() if "::warning::" in ln_]
      == ['echo "::warning::some unblockers that block programs are the only blocker of none, or some only-blocker demos '
          'are off target (flagged on the page)"']
      and 'elif [ "$rc" != 0 ]; then\n            exit "$rc"' in gen_step_)
# The step itself, with the generator replaced by a stub that checks the
# step's --results and --out, creates the --out directory, and exits 0, 1
# or 3: 3 (a flagged unblocker or an off-target demo) warns and still
# copies results.json for publishing; 1 fails the step. The same step with
# its --out changed fails (the stub refuses it), so the check depends on
# the step's real arguments.
wf_run_ = re.search(r"(?ms)^        run: \|\n(.*)", gen_step_).group(1)
wf_run_ = "\n".join(ln_[10:] for ln_ in wf_run_.splitlines())
# The real parser first (generate.main with its loaders and generation
# stubbed out): an argument it refuses fails the stub as it would the step.
WF_PARSE_ = ("import sys; sys.path.insert(0, sys.argv[1]); import generate as g\n"
             "g.load_results = g.load_bench = lambda *a: {}\n"
             "g.load_unblockers = lambda *a: ({}, [])\n"
             "g.generate = lambda *a, **k: None\n"
             "g.analyse = lambda *a: ({}, {}, {})\n"
             "g.off_target = lambda *a: []\n"
             "sys.exit(g.main(sys.argv[2:]))\n")
WF_STUB_ = (f'stubgen() {{ python3 -I -c {shlex.quote(WF_PARSE_)} {shlex.quote(os.path.join(ROOT, "scripts", "tracker"))} '
            '"$@" >/dev/null 2>&1 || return 2; '
            'res= out= cw=; while [ $# -gt 0 ]; do case $1 in --) break;; '
            '--results) res=$2; shift;; --out) out=$2; shift;; --check-witnesses) cw=1;; esac; shift; done; '
            '[ "$res" = "$RUNNER_TEMP/tracker/results.json" ] && [ "$out" = "$RUNNER_TEMP/site" ] '
            '&& [ "$cw" = 1 ] || return 2; '
            'mkdir -p "$out"; return "$STUB_RC"; }\n')


def wf_stub_(run):
    return WF_STUB_ + run.replace("python3 -I scripts/tracker/generate.py ", "stubgen ", 1)


def wf_step_(script, rc):
    rt = tempfile.mkdtemp(prefix="vcc-tracker-wf-")
    try:
        os.makedirs(os.path.join(rt, "tracker"))
        with open(os.path.join(rt, "tracker", "results.json"), "w") as f:
            f.write("{}")
        # -e, as GitHub Actions runs a Linux step (bash -e {0}).
        r = subprocess.run(["bash", "-e", "-c", script], capture_output=True, text=True,
                           env=dict(os.environ, RUNNER_TEMP=rt, STUB_RC=rc), timeout=60)
        return (r.returncode, "::warning::" in r.stdout, os.path.isfile(os.path.join(rt, "site", "results.json")))
    finally:
        shutil.rmtree(rt, ignore_errors=True)


wf_stubbed_ = wf_stub_(wf_run_)
wf_res_ = {rc_: wf_step_(wf_stubbed_, rc_) for rc_ in ("0", "1", "3")}
wf_wrong_ = wf_run_.replace('--out "$RUNNER_TEMP/site"', '--out "$RUNNER_TEMP/wrong"')
wf_dashdash_ = wf_run_.replace(" --check-witnesses ", " -- --check-witnesses ")
wf_benches_ = wf_run_.replace(" --bench ", " --benches ")
check("tracker.yml: the generation step, run with a stub generator checking its arguments: 0 and 3 publish "
      "results.json (3 with a warning), 1 fails, and a wrong --out, --check-witnesses after -- or an option "
      "the generator's parser refuses fails",
      "stubgen " in wf_stubbed_ and "generate.py" not in wf_stubbed_ and wf_wrong_ != wf_run_
      and wf_dashdash_ != wf_run_ and wf_step_(wf_stub_(wf_dashdash_), "0")[0] == 2
      and wf_benches_ != wf_run_ and wf_step_(wf_stub_(wf_benches_), "0")[0] == 2
      and wf_res_ == {"0": (0, False, True), "1": (1, False, False), "3": (0, True, True)}
      and wf_step_(wf_stub_(wf_wrong_), "0")[0] == 2)
check("tracker.yml: only the generated site and results.json are published (no package binary or object)",
      re.findall(r"\bcp\b[^\n]*", gen_step_) == ['cp "$RUNNER_TEMP/tracker/results.json" "$RUNNER_TEMP/site/results.json"']
      and re.search(r"(?m)^          path: \$\{\{ runner\.temp \}\}/site$", wf))

# scripts/tracker/stale_prs.py: every listed PR's state read once; each
# entry whose PR is not open (merged, closed, or unreadable) flagged, in
# the file's order.
import stale_prs  # noqa: E402
sp_ubs_ = {"a": {"prs": [1, 2]}, "b": {"prs": [2, 3, 4, 5, 6]}, "c": {}}
sp_calls_ = []
sp_states_ = {1: "OPEN", 2: "MERGED", 3: None, 4: "CLOSED", 5: "", 6: "UNKNOWN"}
sp_got_ = list(stale_prs.stale(sp_ubs_, lambda n: sp_calls_.append(n) or sp_states_[n]))
check("stale_prs: merged, closed and unreadable PRs in `prs` are flagged, per entry, each PR read once; "
      "any other state is unread",
      sp_got_ == [("a", 2, "MERGED"), ("b", 2, "MERGED"), ("b", 3, None), ("b", 4, "CLOSED"), ("b", 5, None),
                  ("b", 6, None)]
      and sorted(sp_calls_) == [1, 2, 3, 4, 5, 6]
      and list(stale_prs.stale(sp_ubs_, lambda n: "OPEN")) == [])
# gh_state itself, with subprocess.run stubbed: the gh command it runs,
# and how it reads gh's status and answer.
sp_runs_ = []


def sp_fake_run_(rc, out):
    def run_(argv, **kw):
        sp_runs_.append(argv)
        return types.SimpleNamespace(returncode=rc, stdout=out, stderr="")
    return run_


def sp_gh_(rc, out):
    real_ = stale_prs.subprocess.run
    stale_prs.subprocess.run = sp_fake_run_(rc, out)
    try:
        return stale_prs.gh_state("own/repo", 42)
    finally:
        stale_prs.subprocess.run = real_


sp_gh_res_ = [sp_gh_(0, b'{"state": "MERGED"}'), sp_gh_(0, b'{"state": "OPEN"}'), sp_gh_(1, b'{"state": "OPEN"}'),
              sp_gh_(0, b"not json"), sp_gh_(0, b'{"state": "DRAFT"}'), sp_gh_(0, b'["OPEN"]'),
              sp_gh_(0, b'{"state": "OPEN"}\xff')]
check("stale_prs.gh_state: `gh pr view N -R REPO --json state`; a failed gh, a malformed answer or an unknown state "
      "is None",
      sp_runs_ and all(r_ == ["gh", "pr", "view", "42", "-R", "own/repo", "--json", "state"] for r_ in sp_runs_)
      and sp_gh_res_ == ["MERGED", "OPEN", None, None, None, None, None])
# A fixed unblockers file, listing PRs 5, 6 and 7 (6 twice), for the CLI's
# tests: not the shipped file, whose PRs change as they merge.
SP_TOML_ = ('[[unblocker]]\nid = "unclassified"\norder = 0\n\n'
            '[[unblocker]]\nid = "x"\norder = 1\nprs = [5, 6]\n\n'
            '[[unblocker]]\nid = "y"\norder = 2\nprs = [6, 7]\n')
sp_fix_dir_ = tempfile.mkdtemp(prefix="vcc-stale-prs-")
sp_fix_ = os.path.join(sp_fix_dir_, "ub.toml")
with open(sp_fix_, "w", encoding="utf-8") as f:
    f.write(SP_TOML_)
# The CLI's own route to gh, with --repo: subprocess.run stubbed below
# gh_state, so the repository the CLI is given is the one gh is asked.
sp_runs_.clear()
sp_real_run_ = stale_prs.subprocess.run
stale_prs.subprocess.run = sp_fake_run_(0, b'{"state": "OPEN"}')
try:
    with contextlib.redirect_stdout(io.StringIO()):
        sp_cli_rc_ = stale_prs.main(["--repo", "other/fork", "--unblockers", sp_fix_])
finally:
    stale_prs.subprocess.run = sp_real_run_
# gh missing or timing out: that PR is unread, and the later ones are
# still checked.
sp_raise_seq_ = []


def sp_raising_run_(argv, **kw):
    sp_raise_seq_.append(argv[3])
    if len(sp_raise_seq_) == 1:
        raise FileNotFoundError("gh")
    if len(sp_raise_seq_) == 2:
        raise subprocess.TimeoutExpired(argv, 120)
    return types.SimpleNamespace(returncode=0, stdout=b'{"state": "OPEN"}', stderr=b"")


stale_prs.subprocess.run = sp_raising_run_
try:
    sp_raise_out_ = io.StringIO()
    with contextlib.redirect_stdout(sp_raise_out_):
        sp_raise_rc_ = stale_prs.main(["--unblockers", sp_fix_])
finally:
    stale_prs.subprocess.run = sp_real_run_
check("stale_prs: gh missing or timing out leaves that PR unread, and the CLI goes on to the others",
      # (PR 5 unread, and PR 6, listed twice; PR 7 read.)
      sp_raise_rc_ == 1 and sp_raise_out_.getvalue().count("could not be read (gh pr view failed)") == 3
      and "PR #7" not in sp_raise_out_.getvalue()
      and sorted(sp_raise_seq_) == ["5", "6", "7"])
check("stale_prs: the CLI asks gh about --repo's PRs",
      sp_cli_rc_ == 0 and sorted(r_[3] for r_ in sp_runs_) == ["5", "6", "7"] and all(r_[:3] == ["gh", "pr", "view"] and r_[4:6] == ["-R", "other/fork"]
                                         for r_ in sp_runs_))


def sp_main_(toml, states):
    """stale_prs.main on the unblockers file TOML (a string), PR states
    from STATES: (exit status, stdout lines, PRs queried)."""
    d_ = tempfile.mkdtemp(prefix="vcc-stale-prs-")
    try:
        path_ = os.path.join(d_, "ub.toml")
        with open(path_, "w", encoding="utf-8") as f:
            f.write(toml)
        asked_, buf_ = [], io.StringIO()
        with contextlib.redirect_stdout(buf_), contextlib.redirect_stderr(io.StringIO()):
            rc_ = stale_prs.main(["--unblockers", path_], lambda n: asked_.append(n) or states.get(n))
        return rc_, [ln.replace(os.path.relpath(path_), "UB") for ln in buf_.getvalue().splitlines()], asked_
    finally:
        shutil.rmtree(d_, ignore_errors=True)


sp_rc_, sp_out_, sp_asked_ = sp_main_(SP_TOML_, {5: "OPEN", 6: "MERGED"})
check("stale_prs: the CLI reads the file it is given, queries each PR once, warns per entry naming that file, "
      "and exits 1",
      sp_rc_ == 1 and sorted(sp_asked_) == [5, 6, 7]
      and sp_out_ == ["::warning::UB: unblocker x lists PR #6, which is merged; `prs` lists open PRs only",
                      "::warning::UB: unblocker y lists PR #6, which is merged; `prs` lists open PRs only",
                      "::warning::UB: unblocker y lists PR #7, which could not be read (gh pr view failed); "
                      "`prs` lists open PRs only",
                      "stale_prs: of 4 `prs` entries, 2 name a PR that is not open and 1 one whose state "
                      "could not be read"])
check("stale_prs: every PR open exits 0, with no warning",
      sp_main_(SP_TOML_, {5: "OPEN", 6: "OPEN", 7: "OPEN"})[:2]
      == (0, ["stale_prs: of 4 `prs` entries, 0 name a PR that is not open and 0 one whose state could not be read"]))
SP_BAD_ = {}
for k_ in ("prs", "issues", "frontend_issues"):
    for what_, v_ in (("a number", "7"), ("a string", '""'), ("a boolean in it", "[5, true]"), ("zero in it", "[0]")):
        SP_BAD_[f"{k_} {what_}"] = SP_TOML_.replace("prs = [5, 6]", f"{k_} = {v_}")
SP_RULE_ = '\n[[rule]]\ncode = "x.y"\nunblocker = "x"\n'
for k_ in ("match", "quoted", "type"):
    for what_, v_ in (("unbalanced", '"("'), ("an overflowing repetition", '"a{999999999999}"'), ("false", "false"),
                      ("0", "0"), ("[]", "[]")):
        SP_BAD_[f"{k_} {what_}"] = SP_TOML_ + SP_RULE_ + f"{k_} = {v_}\n"
SP_BAD_["plan a number"] = SP_TOML_.replace('id = "x"\n', 'id = "x"\nplan = 1\n')
SP_BAD_["unblocker a list"] = SP_TOML_ + SP_RULE_.replace('unblocker = "x"', "unblocker = []")
sp_bad_ = {k_: sp_main_(v_, {})[0] for k_, v_ in SP_BAD_.items()}
check("stale_prs: a malformed `prs`, `issues` or `frontend_issues` field, rule pattern, plan or rule unblocker "
      "is a data error (exit 2)",
      sp_bad_ == {k_: 2 for k_ in SP_BAD_})
# An empty `quoted` or `type` pattern is a pattern: it still requires a
# quoted part or a type, unlike an absent one.
sp_ok_ = {k_: sp_main_(SP_TOML_ + SP_RULE_ + f'{k_} = ""\n', {5: "OPEN", 6: "OPEN", 7: "OPEN"})[0]
          for k_ in ("match", "quoted", "type")}
sp_rules_ = {}
for k_ in ("quoted", "type"):
    d_ = tempfile.mkdtemp(prefix="vcc-stale-prs-")
    try:
        with open(os.path.join(d_, "ub.toml"), "w", encoding="utf-8") as f:
            f.write(SP_TOML_ + SP_RULE_ + f'{k_} = ""\n')
        sp_rules_[k_] = gen.load_unblockers(os.path.join(d_, "ub.toml"))[1][0]
    finally:
        shutil.rmtree(d_, ignore_errors=True)
check("generate: an empty quoted or type pattern is compiled, and requires a quoted part or a type",
      sp_ok_ == {"match": 0, "quoted": 0, "type": 0}
      and all(sp_rules_[k_][k_] is not None and not gen.fits(sp_rules_[k_], "x.y", "no quotes here")
              for k_ in ("quoted", "type")))
sp_ubs_real_, _ = gen.load_unblockers(os.path.join(ROOT, "scripts", "tracker", "unblockers.toml"))
sp_real_ = []
check("stale_prs: the CLI's default file is unblockers.toml, every `prs` entry of it queried",
      stale_prs.main([], lambda n: sp_real_.append(n) or "OPEN") == 0
      and sorted(sp_real_) == sorted({n_ for u_ in sp_ubs_real_.values() for n_ in u_.get("prs", [])}))
# The workflow step itself, run with the script replaced by a stub that
# exits 0, 1 or 2: the step never fails, and warns when the script does.
sp_job_ = job_text.get("stale-prs", "")
sp_step_ = re.search(r"(?ms)^      - name: Check that the unblockers' PRs are open\n(.*?)(?=^      - |\Z)", sp_job_)
sp_run_ = re.search(r"(?m)^        run: (.*)$", sp_step_.group(1)).group(1) if sp_step_ else ""
sp_stubbed_ = sp_run_.replace("python3 -I scripts/tracker/stale_prs.py", "sp_stub", 1)
# (Run only once the replacement is seen to have removed the real
# script, which would otherwise ask the live gh.)
sp_stub_ok_ = sp_stubbed_.startswith("sp_stub || ") and "python3" not in sp_stubbed_
sp_res_ = {}
for rc_ in ("0", "1", "2") if sp_stub_ok_ else ():
    r_ = subprocess.run(["bash", "-e", "-c", f"sp_stub() {{ return {rc_}; }}\n" + sp_stubbed_],
                        capture_output=True, text=True, timeout=60)
    sp_res_[rc_] = (r_.returncode, r_.stdout.strip())
check("tracker.yml: the stale-prs job runs the check with the workflow's token, and its step never fails "
      "(a nonzero exit is a warning)",
      sp_step_ is not None and sp_stub_ok_
      and "        env:\n          GH_TOKEN: ${{ github.token }}\n" in sp_step_.group(1)
      and sp_res_ == {"0": (0, ""), "1": (0, "::warning::scripts/tracker/stale_prs.py exited 1"),
                      "2": (0, "::warning::scripts/tracker/stale_prs.py exited 2")})
check("tracker.yml: no job needs stale-prs, which cannot fail the run",
      # (needs: as a flow value or as a block list.)
      not re.search(r"(?m)^    needs:(.*stale-prs|[ \t]*\n(      - .*\n)*      - [\"']?stale-prs)", wf)
      and "    continue-on-error: true\n" in sp_job_
      and "    needs: current\n    if: needs.current.outputs.publish == 'true'\n" in sp_job_)

shutil.rmtree(sp_fix_dir_, ignore_errors=True)

# Where each results file comes from, and whether it is protocol-grade.
og_b_ = {"date": "2026-12-21T03:30:00Z", "host": {"loadavg_start": [0.5] * 3, "loadavg_end": [1.0] * 3},
         "source": {"commit": "a" * 40, "clean": True, "run": "https://github.com/o/r/actions/runs/9"}}
og_ = gen.origin_html(og_b_, "https://github.com/o/r")
og_busy_ = gen.origin_html(dict(og_b_, host={"loadavg_start": [1.2] * 3, "loadavg_end": [1.0] * 3}), "R")
og_none_ = gen.origin_html({"date": "d"}, "R")
og_dev_ = gen.origin_html(dict(og_b_, host=dict(og_b_["host"], note="the dev host")), "R")
og_devbusy_ = gen.grade_problem(dict(og_b_, host={"loadavg_start": [9.0] * 3, "loadavg_end": [9.0] * 3, "note": "X"}))
check("generate: a file whose host records a note (bench/run-all.sh: the shared development host) is not "
      "protocol-grade, the note shown, beside a busy host's load averages; a note that is not text says so",
      "not protocol-grade" in og_dev_ and "measured on the dev host" in og_dev_
      and og_devbusy_.startswith("measured on X; load average up to 9.00 at the start")
      and gen.grade_problem(dict(og_b_, host=dict(og_b_["host"], note=7))) == "a host note that is not text")
og_evil_ = gen.origin_html(dict(og_b_, source={"commit": "x", "run": "javascript:alert(1)"}), "R")
check("generate: a results file's origin is its date, its commit and workflow run (linked), and whether its host "
      "was quiet; an unrecorded source or host says so, and a run that is not a GitHub run URL is not linked",
      "2026-12-21T03:30:00Z" in og_ and 'href="https://github.com/o/r/commit/' + "a" * 40 + '"' in og_
      and 'href="https://github.com/o/r/actions/runs/9"' in og_ and "protocol-grade as to the idle rule" in og_
      and "not protocol-grade" in og_busy_ and "1.20 at the start" in og_busy_
      and "a commit not recorded" in og_none_ and "not protocol-grade" in og_none_ and "host not recorded" in og_none_
      and "javascript" not in og_evil_ and "a commit not recorded" in og_evil_)
check("generate: a workload is compared on the repository inputs it reads (its sources, arguments and headers)",
      gen.workload_repo_inputs("fib") == ["scripts/tracker/classics/fib.c"]
      and gen.workload_repo_inputs("bcon-aes") == ["bench/libs/bcon-aes.c", "bench/libs/bench_lib.h"]
      and gen.workload_repo_inputs("embench-md5sum") == ["bench/embench/harness.c", "bench/embench/support.h"]
      # tables.lua may load its siblings (LUA_INIT, require): all of them.
      and gen.workload_repo_inputs("lua-tables") == ["bench/lua/objects.lua", "bench/lua/tables.lua"]
      and gen.workload_repo_inputs("no-such-workload") == list(br.REPO_INPUTS))
# The index: the files its runtime columns read, and † on a ratio from a
# file that is not protocol-grade.
og_res_ = json.load(open(os.path.join(ROOT, "bench", "results", "lean-cc-O1.json")))
og_work_ = tempfile.mkdtemp(prefix="og-", dir=os.environ.get("TMPDIR") or "/var/tmp")
og_dir_ = os.path.join(og_work_, "og-bench")
os.makedirs(og_dir_, exist_ok=True)
for n_ in ("gcc-O1", "clang-O1"):
    shutil.copy(os.path.join(ROOT, "bench", "results", n_ + ".json"), os.path.join(og_dir_, n_ + ".json"))
og_busy_res_ = dict(og_res_, host=dict(og_res_["host"], loadavg_start=[3.0, 2.0, 1.0]),
                    source={"commit": "b" * 40, "clean": True, "run": None})
with open(os.path.join(og_dir_, "lean-cc-O1.json"), "w") as f:
    json.dump(og_busy_res_, f)
og_bench_ = gen.load_bench([os.path.join(og_dir_, n_ + ".json") for n_ in ("gcc-O1", "clang-O1", "lean-cc-O1")])
og_fib_ = {"name": "fib", "bench": ["fib"]}
og_files_ = gen.index_bench_files_html([og_fib_], og_bench_, "https://github.com/o/r")
check("generate: the index lists each file its runtime columns read, with its origin",
      og_files_.count("<li>") == 3 and 'id="runtime-files"' in og_files_ and "not protocol-grade" in og_files_
      and "/commit/" + "b" * 40 in og_files_)
# Two files of one name from different directories: each named by its path.
og_d1_, og_d2_ = os.path.join(og_work_, "first"), os.path.join(og_work_, "second")
for d_ in (og_d1_, og_d2_):
    os.makedirs(d_)
    shutil.copy(os.path.join(ROOT, "bench", "results", "gcc-O1.json"), os.path.join(d_, "gcc-O1.json"))
og_two_ = gen.load_bench([os.path.join(og_d1_, "gcc-O1.json"), os.path.join(og_d2_, "gcc-O1.json"),
                          os.path.join(ROOT, "bench", "results", "clang-O1.json")])
check("generate: results files of one name from different directories are named by their paths; others by name",
      [b_["_file"] for b_ in og_two_[("gcc", "-O1")]["size"]] == [os.path.join(og_d1_, "gcc-O1.json"),
                                                                  os.path.join(og_d2_, "gcc-O1.json")]
      and [b_["_file"] for b_ in og_two_[("clang", "-O1")]["size"]] == ["clang-O1.json"])
shutil.rmtree(og_work_, ignore_errors=True)

print(f"tracker: {nresults} results")
sys.exit(1 if fails else 0)
