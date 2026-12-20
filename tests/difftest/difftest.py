# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Differential testing of the compiler under test against gcc -O0
(PLAN.md, *Testing* item 1), on programs from gen_slice.py and on
corpora (the frontend corpus, c-testsuite), filtered by the first-slice
check.

For each program: check it is in the first slice (lean-cc -fsyntax-only
when available, else the lexical check_slice.py); build it with the
reference (gcc -O0) and, when available, with sanitizers (the program is
invalid unless every sanitizer build runs without a sanitizer report and
with a permitted observation); build it with the compiler under test, both
as `-c` linked by gcc and through the compiler's own link (the delivery
path, which carries lean-cc's linked-image check); run them; compare
standard output and exit status. When an interpreter is given (--interp,
the hook for the frontend's reference interpreter), its validated verdict
decides which observations are permitted: see docs/TESTING.md,
*Interpreter hook*.

Subcommands:
  run     --seeds A:B [options]   test a seed range of generated programs
  corpus  [--dir D] [--frontend] [--c-testsuite] [options]
                                  test the in-slice programs of corpora,
                                  each with its own runtime (none)
  slice   --seeds A:B             check every generated program with the
                                  real slice check (exit 2 if unavailable)
  check   --meta CASE/meta.json FILE
                                  exit 0 iff FILE is still "interesting"
                                  (shows the same failure as the case, and
                                  stays a valid in-slice program); the
                                  interestingness test for reducers
  reduce  CASE_DIR                minimise CASE_DIR/prog.c into reduced.c
  probe                           exit 0 if the compiler under test
                                  compiles C, 3 if it is lean-cc before the
                                  frontend, 4 if it is lean-cc with the
                                  frontend and slice check but no code
                                  generation, 1 otherwise
  sanitizers                      print the sanitizer builds that work here

The compiler under test is --cc, else $CC_UNDER_TEST, else lean-cc
(.lake/build/bin/lean-cc). It is invoked as `CC -c prog.c -o prog.o` and,
for the delivery path, as `CC prog.c RUNTIME.o -o prog`.
"""

import argparse
import glob
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_slice  # noqa: E402
import gen_slice  # noqa: E402
import harness  # noqa: E402
import reduce as reducer  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
RT_C = os.path.join(HERE, "rt.c")

# Outcome classes. FAILURES make the run fail; INCONCLUSIVE are reported;
# PASSES count as passes.
FAILURES = ("disagree", "cut-compile-fail", "cut-link-fail", "cut-deliver-fail", "invalid",
            "out-of-slice", "slice-check-error", "interp-disagree", "interp-error", "launch-fail")
INCONCLUSIVE = ("interp-inconclusive", "reference-rejects", "uninit-dependent")
PASSES = ("agree", "compile-only")

# Interpreter verdicts (docs/TESTING.md, *Interpreter hook*).
CONCLUSIVE = ("unique", "set")
VERDICTS = CONCLUSIVE + ("ub", "unsupported", "out-of-fuel")


class Config:
    def __init__(self, cut, features, size, timeout, sanitizers, interp, scratch,
                 slice_argv=None, runtime="gen", deliver=True, init_guard=None):
        self.cut = cut
        self.features = features
        self.size = size
        self.timeout = timeout
        self.sanitizers = sanitizers
        self.interp = interp
        self.scratch = scratch
        # The real slice check (argv of lean-cc), or None for the lexical one.
        self.slice_argv = slice_argv
        # "gen": the generated programs' environment rt.c; "none": a corpus
        # program, which is complete on its own.
        self.runtime = runtime
        self.deliver = deliver
        # A compiler with -ftrivial-auto-var-init (corpora only), or None.
        self.init_guard = init_guard
        self.rt_objs = {}

    def to_json(self):
        return {"cut": self.cut, "features": gen_slice.feature_string(self.features),
                "size": self.size, "timeout": self.timeout,
                "sanitizers": self.sanitizers, "interp": self.interp,
                "slice_check": self.slice_argv, "runtime": self.runtime,
                "deliver": self.deliver, "init_guard": self.init_guard, "reference": harness.REFERENCE,
                "code_model": harness.CODE_MODEL}

    @staticmethod
    def from_json(d, scratch):
        return Config(d["cut"], gen_slice.parse_features(d["features"]), d["size"],
                      d["timeout"], [tuple(s) for s in d["sanitizers"]], d["interp"], scratch,
                      d.get("slice_check"), d.get("runtime", "gen"), d.get("deliver", True), d.get("init_guard"))

    def runtime_srcs(self):
        return [RT_C] if self.runtime == "gen" else []

    def runtime_objs(self):
        """rt.c compiled once by gcc -O0 (it is never compiled by the
        compiler under test)."""
        if self.runtime != "gen":
            return []
        o = self.rt_objs.get("rt")
        if o is None:
            o = os.path.join(self.scratch, "rt.o")
            st, _, err = harness.run(harness.REFERENCE + ["-c", RT_C, "-o", o], timeout=120)
            if st != 0:
                raise RuntimeError("cannot compile rt.c: " + harness.decode(err))
            self.rt_objs["rt"] = o
        return [o]

    def lexical_allow(self):
        """The lexical fallback checks the first slice, as the real check
        does: an opt-in future-slice feature (fnptr) is generated but never
        allowed into it; the integer types (ints), the byte swaps and
        bit counts (bits), __builtin_memcpy (memcpy), the qualifiers
        const and restrict (const), void * (voidptr) and char and
        unsigned char arrays initialised from string literals, with
        sizeof of a literal (strinit), are in it."""
        return tuple(f for f in ("ints", "bits", "memcpy", "const", "voidptr", "strinit") if f in self.features)

    def lexical_unreducible(self):
        """Why a case of this run cannot be reduced under the lexical
        check, or None. Under voidptr the lexical check admits a cast to
        `int *` or `void *` of any operand but a standalone nonzero integer
        literal:
        it does not know the operand's type, so it passes casts the
        intake refuses, such as `*(int *)(void *)(k ? &x : p)` with `int
        *p`, whose arms the intake classifies differently (`slice.expr`),
        and a reducer could keep a cut-compile-fail for the wrong reason:
        a +voidptr case is reduced under the real slice check only. So is
        a +strinit case: the strinit allowance admits its forms in
        contexts the intake refuses (see `check_slice.strinit_ok`; a
        `sizeof LIT` call in an array bound, a declaration jumped over)."""
        for f in ("voidptr", "strinit"):
            if self.slice_argv is None and f in self.features:
                return f"a +{f} case is reduced only under the real slice check (lean-cc -fsyntax-only)"
        return None


def observe(exe, timeout, env=None, merge=False):
    """An observation: exit status and standard output (with merge, the
    standard output and error in one stream, as c-testsuite's runner
    takes them)."""
    st, out, err = harness.run([exe], timeout=timeout, env=env, merge=merge, stack=True)
    return {"status": st, "stdout": out, "stderr": err}


def text(b):
    """Bytes as the interpreter protocol's text: UTF-8, with every byte
    that is not part of valid UTF-8 as a lone surrogate U+DC80..U+DCFF
    (Python's surrogateescape). The map is injective, so comparing texts
    compares exact bytes."""
    return b.decode("utf-8", "surrogateescape")


def defines_main(obj):
    """(whether the object file defines `main`, None), or (None, why) if
    nm fails, why with its status and diagnostic. (nm, not the linker's
    messages: a link can mention main for an unresolved call inside it.)
    A message from a linker plugin is a failure too, whatever nm's
    status: nm loads every plugin in bfd-plugins, and LLVMgold 18's
    (which Ubuntu's clang brings, there) claims a file it cannot parse, a
    truncated ELF object say, with its error as a `bfd plugin: ` line on
    nm's standard output (bfd/plugin.c's message, for any severity), and
    nm then exits 0 with no symbols. (A plugin's other messages, which
    the reference's object, gcc's without LTO, gives no cause for, are
    failures as well; so would be a symbol named `bfd plugin:...`, which
    `nm -P` prints so too and which no reference defines.)"""
    st, out, err = harness.run(["nm", "-P", "--defined-only", obj], timeout=60, env=dict(os.environ, LC_ALL="C"))
    lines = out.decode(errors="replace").splitlines()
    plugin = [ln for ln in lines if ln.startswith("bfd plugin: ")]
    # (Its status only, and a plugin's claim: nm also writes "no symbols"
    # for an object that defines none; a corrupt symbol table is then
    # readelf's to report.)
    if st != 0 or plugin:
        return None, f"nm failed (status {st}): " + (plugin[0][:300] + "; " if plugin else "") + harness.decode(err, 600)
    return any(ln.split()[:1] == ["main"] for ln in lines), None


# A row of `readelf -S -W`'s section headers: name (empty, or with spaces,
# as an object may give it), type (the token before the 16-digit address
# of an ELF64 object), address, offset, size, entry size, flags (none,
# or letters), link, info, alignment.
SECTION_ROW = re.compile(r"^\s*\[\s*\d+\]\s(.*?)\s*(\S+)\s+[0-9a-f]{16}\s+[0-9a-f]+\s+([0-9a-f]+)\s+([0-9a-f]+)\s"
                         r"(?:\s*[A-Za-z]+)?\s+\d+\s+(\d+)\s+\d+\s*$")


# The words for a symbol's type, binding and visibility, each one column
# of readelf's listing (binutils 2.41 and 2.42), that this harness
# accepts (readelf also prints RELC and SRELC, which gcc's C objects do
# not have).
SYM_TYPES = ("NOTYPE", "OBJECT", "FUNC", "SECTION", "FILE", "COMMON", "TLS", "IFUNC")
SYM_BINDS = ("LOCAL", "GLOBAL", "WEAK", "UNIQUE")
SYM_VIS = ("DEFAULT", "INTERNAL", "HIDDEN", "PROTECTED")


def global_defs(obj):
    """(defs, None), defs the external symbols an object defines: name ->
    (kind, binding, size), from readelf's section headers and symbol
    table, read in the C locale. kind is FUNC, OBJECT, ... ; the size is
    kept for data objects only (a function's byte size, and any symbol's
    section, are the compiler's choice). An object with no symbol table
    (SYMTAB or DYNSYM) and no section named .symtab has no symbols at all (as GNU as writes
    a unit that only declares, say): it defines nothing. Or (None, why),
    why with readelf's status and diagnostic, if readelf fails: a nonzero
    status, or an error or a warning it reports while still exiting 0
    (GNU readelf does, for a symbol table that extends past the end of
    the file, or a local symbol past the table's sh_info); or if the
    table is damaged in a way readelf passes over silently: a section
    named .symtab that is not a symbol table, a symbol table (in the
    section headers or readelf's listings) other than one .symtab (the
    pinned toolchain's relocatable objects have no .dynsym, and the
    harness expects that layout), a table whose size is not a
    whole number of 24-byte entries, or one with no entries (not even the
    null entry every one has), whose entry 0 is not the null symbol, or
    whose sh_info (its first non-local symbol) does not divide its locals
    from the rest; a symbol whose name readelf could not read
    (`<corrupt>`, for a name past the string table), a defined external
    symbol with no name, or one whose section index is neither a section
    of the object nor UND, ABS, COM or LARGE_COM (by the index readelf
    prints, not its words for a bad one, which differ between releases:
    `bad section index[1024]` in 2.41, `BAD[0x400]` in 2.42; 2.42 also
    prints there the name of a section whose shown name starts with `<`,
    an escaped first byte say, which is then a failure too: the pinned
    gcc names none so), or one
    whose type, binding or visibility readelf prints otherwise than as
    one of SYM_TYPES, SYM_BINDS and SYM_VIS.
    (The reference's object, the pinned gcc's, is trusted not to be
    damaged on purpose; these checks are for the compiler under test's.)"""
    st, out, err = harness.run(["readelf", "-S", "-s", "-W", obj], timeout=60, env=dict(os.environ, LC_ALL="C"))
    bad = re.search(rb"(?m)^readelf: (Error|Warning): .*", err)
    if st != 0 or bad:
        # (The error itself first: other lines before it may fill the excerpt.)
        return None, f"readelf failed (status {st}): " + (harness.decode(bad.group(0), 300) + "; " if bad else "") \
            + harness.decode(err, 600)
    text = out.decode(errors="replace")
    secs = [m.groups() for m in map(SECTION_ROW.match, text.splitlines()) if m]
    tabs = [x for x in secs if x[1] in ("SYMTAB", "DYNSYM")]
    named = [x for x in secs if x[0] == ".symtab" and x[1] != "SYMTAB"]
    # (Every table readelf lists, whatever the section headers' rows say.)
    listed = re.findall(r"(?m)^Symbol table '(.*)' contains \d+ entr(?:y|ies)", text)
    if named:
        return None, f"readelf found a .symtab section that is not a symbol table (of type {named[0][1]})"
    if not tabs and not listed:
        return {}, None
    if len(tabs) != 1 or tabs[0][0] != ".symtab" or tabs[0][1] != "SYMTAB" or listed != [".symtab"]:
        return None, ("readelf found other symbol tables than one .symtab: "
                      + ", ".join(f"'{x[0]}' ({x[1]})" for x in tabs) + "; listed: "
                      + ", ".join(f"'{x}'" for x in listed))
    size, es = int(tabs[0][2], 16), int(tabs[0][3], 16)
    if es != 24:
        return None, f"the .symtab's entry size is {es} bytes, not 24"
    if size % es:
        return None, f"the .symtab's size ({size} bytes) is not a whole number of 24-byte entries"
    tab = re.search(r"(?m)^Symbol table '\.symtab' contains (\d+) entr(?:y|ies)", text)
    info = int(tabs[0][4])
    if tab.group(1) == "0":
        return None, f"readelf found an empty symbol table, which has no null entry: {tab.group(0)}"
    if not 1 <= info <= int(tab.group(1)):
        return None, f"the .symtab's sh_info ({info}, its first non-local symbol) is outside its {tab.group(1)} entries"
    # (The section headers' rows, [N] first, as SECTION_ROW's.)
    nsec = len(re.findall(r"(?m)^\s*\[\s*\d+\]", text))
    defs = {}
    # (The rows of .symtab's listing only, up to the next heading.)
    for ln in text[tab.start():].split("\n")[1:]:
        if ln.startswith(("Symbol table ", "There are ", "Section ")):
            break
        f = ln.split()
        if not (len(f) >= 7 and f[0].endswith(":") and f[0][:-1].isdigit()):
            continue
        num = int(f[0][:-1])
        # (A type, binding or visibility readelf prints in more than one
        # word, `<OS specific>: 11` say, or with extra st_other bits in
        # brackets, would shift the columns read below: a failure.)
        if f[3] not in SYM_TYPES or f[4] not in SYM_BINDS or f[5] not in SYM_VIS:
            return None, f"readelf listed a symbol whose type, binding or visibility this check cannot read: {ln.strip()}"
        # (Entry 0 is the null symbol; the locals are those below sh_info.)
        if num == 0 and f[1:] != ["0" * 16, "0", "NOTYPE", "LOCAL", "DEFAULT", "UND"]:
            return None, f"readelf found a symbol table whose entry 0 is not the null symbol: {ln.strip()}"
        if (num < info) != (f[4] == "LOCAL"):
            return None, f"readelf found a symbol on the wrong side of the .symtab's sh_info ({info}): {ln.strip()}"
        if not (f[6] in ("UND", "ABS", "COM", "LARGE_COM") or f[6].isdigit() and 0 < int(f[6]) < nsec):
            return None, f"readelf found a symbol in a bad section: {ln.strip()}"
        if len(f) >= 8 and f[7] == "<corrupt>":
            return None, f"readelf could not read a symbol's name: {ln.strip()}"
        # Num: Value Size Type Bind Vis Ndx Name
        if f[4] not in ("GLOBAL", "WEAK") or f[6] == "UND":
            continue
        if len(f) < 8:
            return None, f"readelf found a defined external symbol with no name: {ln.strip()}"
        kind = f[3]
        size = int(f[2], 0) if kind == "OBJECT" else None
        defs[f[7]] = (kind, f[4], size)
    return defs, None


# A crash or a tool's failure, however it exits (after
# tests/build-systems/lib.sh's crash_marker and bug_line, the pinned
# frontend's isHostCrashLine, and scripts/tracker/collect.py's PANIC),
# matched in the tools' own formats, per line, so that a file name or
# quoted source text holding such words is not one: Lean's panics and
# uncaught exceptions (which may also let lean-cc exit 0); a compiler's
# crash notice (internal compiler error, or gcc's "confused by earlier
# errors, bailing out") after a location, a driver's name or nothing,
# its driver's report of a pass that died (by a signal, gcc's and
# clang's), clang's request for a bug report, and GNU as's fatal error
# (`FILE: Fatal error: `, capitalised, an output it cannot write, say);
# a shell's report of a
# process killed by a signal (bash's padded job report, or the signal's
# name alone on its line); lean-cc's report of a failed host tool; and
# the frontend's failure codes, ending its unlocated diagnostic
# (`lean-cfront: error: `), or its located limits, by their whole
# message (LOCATED_LIMIT). A driver's name has no colon, and a location is a
# line's first (LOC), so that the text of a located diagnostic is never
# taken for a location or a driver's. (Matched by crash_line, line by
# line, on the text without its terminal styling and its source
# excerpts, and never on a located source diagnostic, SOURCE_DIAG, unless
# it is one of the frontend's located limits.)
# (The names bash prints, as tests/build-systems/lib.sh's make_signal.)
SIGNAL_NAMES = (r"(Segmentation fault|Bus error|Killed|Aborted|Illegal instruction|Terminated"
                r"|Floating point exception|Trace/breakpoint trap|Hangup|Alarm clock|User defined signal [12]|Quit"
                r"|CPU time limit exceeded|File size limit exceeded|Profiling timer expired|Virtual timer expired"
                r"|Bad system call|I/O possible|Power failure|Stack fault|Real-time signal \d+)")
# A location: a file name, whatever it holds (colons and `:N: ` too: a
# presumed name, C17 6.10.4), then the line's first `:LINE: ` or
# `:LINE:COL: ` that a diagnostic's kind follows (so that a warning's
# text quoting a located error is still the warning's). This reads text:
# a presumed name that itself holds a location and a kind
# (`#line 1 "build.log:42: warning: x.c"`) is read at that first one.
KINDS = r"(?:error: |fatal error: |warning: |note: |internal compiler error|confused by earlier errors)"
LOC = r"(?:(?!:\d+(?::\d+)?: " + KINDS + r").)*?:\d+(?::\d+)?: (?=" + KINDS + r")"
# The frontend's located failures, as scripts/tracker/collect.py's
# BUG_CODE counts them: its internal errors (`[internal....]`, the
# elaborator's, whatever their message), its parser's nesting limit, and
# its preprocessor's limits (C17 5.2.4.1), these by their whole messages
# (LeanCFrontend's Parser and Preprocess). (Its other failure codes it
# gives unlocated, `lean-cfront: error: `.) So that another tool's
# diagnostic that only ends in a preprocessor code (clang's #error, which
# gives the directive's tokens alone) is not one; this reads text: an
# #error ending in an internal code, or quoting a limit's message whole,
# is.
LOCATED_LIMIT = (r"(.*\[internal\.[a-z0-9.-]+\]|.*too deeply nested \(the limit is \d+ levels\) "
                 r"\[parse\.too-deeply-nested\]|macro expansion would exceed the limit of \d+ bytes of preprocessed text \(more than \d+ "
                 r"tokens of replacement\) \[cpp\.output-limit\]|the preprocessed text exceeds \d+ bytes "
                 r"\[cpp\.output-limit\]|macro expansion produced more than \d+ tokens \[cpp\.expansion-limit\]"
                 r"|macro arguments nested more than \d+ deep \[cpp\.expansion-depth\]|#include nested depth \d+ "
                 r"exceeds maximum of \d+ \[cpp\.include-depth\]|#if expression nested too deeply \[cpp\.if-depth\])$")
CRASH_LINE = re.compile(
    r"^((INTERNAL )?PANIC at (\S+ )?\S+:\d+:\d+: |uncaught exception: |INTERNAL PANIC: |PANIC: "
    r"|Error: index out of bounds$|Error: invalid `String\.Pos` at `String\.get!`$)"
    r"|^([^\s:]+: |" + LOC + r")?(internal compiler error(: |$)|confused by earlier errors, bailing out$)"
    r"|^[^\s:]+: (?!" + LOC + r")(fatal error: |error: )?.*\b(signal terminated program \S+$|got fatal signal"
    r"|frontend command failed)"
    r"|^[^\s:]+: fatal error: ld terminated with signal \d+"
    r"|^PLEASE submit a bug report"
    r"|^(?:[^:\n]+: |[^:\n]+:\d+: )?Fatal error: "
    r"|^(?:(?!: line \d+:).)+: line \d+:[ \t]+(\d+[ \t]+)?" + SIGNAL_NAMES + r"[ \t]*(\(core dumped\))?([ \t].*)?$"
    r"|^(\d+[ \t]+)?" + SIGNAL_NAMES + r"[ \t]*(\(core dumped\))?[ \t]*$"
    r"|^lean-cc: '[^']+' failed with exit status \d+$"
    r"|^lean-cc: (\S.*?: )?(the frontend's preprocessor probe failed: |the host gcc failed to answer )"
    r"|^lean-cfront: (error|fatal error): .*\[(cpp\.(failed|probe|target"
    r"|compiler|dialect|diagnostic-limit|output-limit|expansion-limit|expansion-depth|include-depth|if-depth)"
    r"|internal\.[a-z0-9.-]+)\]$"
    r"|^" + LOC + r"(error|fatal error): " + LOCATED_LIMIT,
    re.M)
# The first location of a line (LOC), and a located source diagnostic:
# its severity right after it.
FIRST_LOC = LOC
# (A tool's own header first is never a source diagnostic, whatever
# location its message quotes: the frontend's unlocated diagnostic, a
# Lean panic or uncaught exception.)
TOOL_HEADER = r"(?!lean-cfront: |uncaught exception: |(INTERNAL )?PANIC at |INTERNAL PANIC: )"
SOURCE_DIAG = re.compile(r"^" + TOOL_HEADER + FIRST_LOC + r"(error|fatal error|warning|note): ")
# Terminal styling (SGR and erase-line sequences, as gcc's and clang's
# -fdiagnostics-color print them), and a source excerpt's lines, which
# quote the source, not a tool: gcc's (`  12 | text`, `     |   ^~~`) and
# clang's (the line as it is, then a caret line).
STYLING = re.compile(r"\x1b\[[0-9;]*[mK]")
EXCERPT = re.compile(r"^ +\d* *\|")
CARET = re.compile(r"^[ \t~]*\^[~^ \t]*$")


def plain(text):
    """TEXT without its terminal styling."""
    return STYLING.sub("", text)


def tool_lines(text):
    """TEXT's lines without its styling and its source excerpts."""
    lines, out, i = plain(text).split("\n"), [], 0
    while i < len(lines):
        if i + 1 < len(lines) and CARET.match(lines[i + 1]) and not EXCERPT.match(lines[i]):
            i += 2  # clang's excerpt and its caret line
        elif EXCERPT.match(lines[i]) or CARET.match(lines[i]):
            i += 1
        else:
            out.append(lines[i])
            i += 1
    return out


LEAN_PANIC = re.compile(r"^((INTERNAL )?PANIC at (\S+ )?\S+:\d+:\d+: |INTERNAL PANIC: )")
FRONTEND_LIMIT = re.compile(r"^" + LOC + r"(error|fatal error): " + LOCATED_LIMIT)


def crash_line(text):
    """The first line of TEXT (a tool's standard error) that is a
    CRASH_LINE, or None: its styling and source excerpts set aside, and a
    located source diagnostic (SOURCE_DIAG, whatever its file name holds:
    `#line 1 "PANIC: x.c"` may name one so) taken for one unless it ends
    is one of the frontend's located failures (FRONTEND_LIMIT). This reads text: a presumed file name made
    to look like a Lean panic (`#line 1 "INTERNAL PANIC: x.c"`) is taken
    for one, and a panic whose message starts like a located diagnostic
    after a bare `PANIC: ` for the diagnostic."""
    for l in tool_lines(text):
        # (Lean's own panic first: its message may read like a diagnostic.)
        if SOURCE_DIAG.match(l) and not LEAN_PANIC.match(l) and not FRONTEND_LIMIT.match(l):
            continue
        if CRASH_LINE.match(l):
            return l[:4000]
    return None


def crash_in(text):
    return crash_line(text) is not None


# A compiler's rejection of a source file: at the line's first location,
# `error: ` or `fatal error: ` (a missing header, say), with or without
# the column (gcc's -fno-show-column, which --cc may pass); never a
# warning's text, nor a source excerpt (tool_lines).
CUT_DIAG = re.compile(r"^" + TOOL_HEADER + FIRST_LOC + r"(fatal )?error: ")
# lean-cc's refusal, as `-c` only prints it, of a hidden library name
# (Driver/CUnit.lean's hiddenLibraryRefusal, for the input PATH and the
# name N): `lean-cc: PATH: N` HIDDEN_LIB_BEFORE `outside the verified
# subset` HIDDEN_LIB_AFTER ` [driver.hidden-library]` (harness_test.py
# checks the texts against the driver's).
HIDDEN_LIB_BEFORE = " would be hidden (by -fvisibility=hidden or a visibility attribute), which is "
HIDDEN_LIB_AFTER = (
    ": it is a name of the C library (C17 Annex B or Annex K, a POSIX or glibc function, or a name GCC's builtins "
    "call) or one C17 7.1.3 reserves for every use (a leading __, or _ and an uppercase letter), a conservative set "
    "that contains the names GCC may emit calls of on its own (memset, say), whose undefined symbol GCC 11 makes "
    "default, so the linked visibility would depend on GCC's code (issue #245, docs/COMPLETENESS.md); rename it, "
    "or make its effective visibility default: replace an explicit visibility(\"hidden\") with "
    "visibility(\"default\"), and under -fvisibility=hidden give a definition without an attribute "
    "visibility(\"default\")")


# The frontend's refusal (Driver/Frontend.lean, hiddenCallTarget) of an
# explicit visibility("hidden") on such a name: `lean-cc: PATH: `
# FE_HIDDEN_BEFORE `N is outside the verified subset` FE_HIDDEN_AFTER
# ` [driver.hidden-library]`.
FE_HIDDEN_BEFORE = 'the visibility("hidden") of '
FE_HIDDEN_AFTER = (
    ": it is a name of the C library (C17 Annex B or Annex K, a POSIX or glibc function, or a name GCC's builtins "
    "call) or one C17 7.1.3 reserves for every use (a leading __, or _ and an uppercase letter), a conservative set "
    "that contains the names GCC may emit calls of on its own (it can lower a loop to a call of memset or memcpy and "
    "discard a call the source writes, and it calls libgcc's helpers), and GCC 11 gives the undefined symbol of such "
    "a call default visibility whatever the declaration's attribute, so the object's visibility of such a name could "
    "depend on GCC's optimisation (issue #245, docs/COMPLETENESS.md); remove the attribute or replace it with "
    "visibility(\"default\") (under -fvisibility=hidden, a definition without an attribute is hidden too: give it "
    "visibility(\"default\"))")


def hidden_lib_refusal(line, src):
    """Is LINE, in full, lean-cc's hidden-library refusal of SRC (the
    object's, CUnit's, or the frontend's of an explicit attribute)?"""
    head = f"lean-cc: {src}: "
    ident = r"[A-Za-z_][A-Za-z0-9_]*"
    tail = HIDDEN_LIB_BEFORE + "outside the verified subset" + HIDDEN_LIB_AFTER + " [driver.hidden-library]"
    fe_tail = " is outside the verified subset" + FE_HIDDEN_AFTER + " [driver.hidden-library]"
    if not (src and line.startswith(head)):
        return False
    if line.endswith(tail) and re.fullmatch(ident, line[len(head):-len(tail)]):
        return True
    return (line.startswith(head + FE_HIDDEN_BEFORE) and line.endswith(fe_tail)
            and re.fullmatch(ident, line[len(head) + len(FE_HIDDEN_BEFORE):-len(fe_tail)]) is not None)


def compile_refusal(st, text, src):
    """lean-cc's subset refusal of SRC as `-c` prints it: exit 1, the
    frontend's warnings and notes, then one subset refusal line
    (harness.subset_reason), with or without the summary that
    `-fsyntax-only` adds (`lean-cc: 1 of 1 C inputs rejected`)."""
    lines = [l for l in text.split("\n") if l.strip()]
    if lines and harness.DRIVER_REFUSED.match(lines[-1]):
        lines = lines[:-1]
    if len(lines) >= 4 and VERBOSE_BANNER.match(lines[0]) and lines[1:3] == VERBOSE_NEXT:
        # (-v's banner, with the host's version line, and its steps.)
        lines = [l for l in lines[4:] if not VERBOSE_STEP.match(l)]
    return (st == 1 and bool(lines) and nonfatal_only(lines[:-1])
            and (bool(harness.subset_reason(lines[-1], src)) or hidden_lib_refusal(lines[-1], src)))


# lean-cc -v's preamble (Driver/Build.lean's verboseBanner) and its
# steps (showStep, a space and the command).
VERBOSE_BANNER = re.compile(r"^lean-cc version \S+ \(lean-verified-c-compiler\)$")
VERBOSE_NEXT = ["Target: x86_64-pc-linux-gnu", "Host toolchain (preprocessing, assembly and linking):"]
VERBOSE_STEP = re.compile(r"^ \S")
UNLOCATED_NONFATAL = re.compile(r"^lean-cfront: (warning|note): ")
ID_END = re.compile(r" \[[a-z0-9.-]+\]$")


def nonfatal_only(lines):
    """Are LINES the frontend's warnings and notes only: located ones
    (harness.NONFATAL), or unlocated ones (`lean-cfront: warning: `,
    LeanCFrontend's Diagnostic.render), whose message may run over several
    lines (the external preprocessor's unrecognised output, kept whole as
    a `[cpp.output]` warning) up to the line that ends in its `[ID]`; a
    diagnostic's unlocated notes follow it as `note: ` lines?"""
    i = 0
    while i < len(lines):
        if harness.NONFATAL.match(lines[i]) or (i > 0 and lines[i].startswith("note: ")):
            i += 1
        elif UNLOCATED_NONFATAL.match(lines[i]):
            while not ID_END.search(lines[i]):
                i += 1
                if i == len(lines):
                    return False
            i += 1
        else:
            return False
    return True


def cut_refused(st, err, src):
    """Did the compiler under test refuse SRC on purpose (status ST and
    its whole standard error ERR: exit 1 with a located `error:` or
    `fatal error:` rejection (CUT_DIAG) or one of lean-cc's subset refusals
    (compile_refusal), and no driver failure
    or crash or tool failure line, CRASH_LINE), rather than fail? Anything
    else (a crash, a timeout, a launch failure, a crash reported with exit
    1) is a failure."""
    # (Read without its terminal styling: --cc may pass
    # -fdiagnostics-color=always.)
    text = plain(err.decode(errors="replace") if isinstance(err, bytes) else err)
    return (st == harness.REFUSAL_EXIT and not harness.driver_failed(text, src) and not crash_in(text)
            and (any(CUT_DIAG.match(l) for l in tool_lines(text)) or compile_refusal(st, text, src)))


def header_problem(obj):
    """Why obj is not, by its ELF header, an x86-64 relocatable object, or
    None: the output's own defect, whatever the reference's object."""
    try:
        with open(obj, "rb") as f:
            h = f.read(20)
    except OSError as e:
        return f"cannot read the object: {e}"
    if len(h) < 20 or h[:4] != b"\x7fELF" or h[4] != 2 or h[5] != 1:
        return "the output is not a 64-bit little-endian ELF file"
    if int.from_bytes(h[16:18], "little") != 1 or int.from_bytes(h[18:20], "little") != 62:
        return "the output is not an x86-64 relocatable object"
    return None


def own_problem(obj):
    """Why obj is not, by itself, a usable x86-64 relocatable object (its
    ELF header, or its symbol table: global_defs's checks), or None;
    readelf's failure to start, its timeout or its death by a signal is
    the harness's, not the object's."""
    bad = header_problem(obj)
    if bad:
        return bad
    got, why = global_defs(obj)
    if got is None and not re.match(r"readelf failed \(status (" + harness.LAUNCH_ERROR + r"|timeout|-\d+)\)", why):
        return "cannot read the output's symbols: " + why
    return None


def object_problem(obj, want):
    """Why obj is not a usable x86-64 relocatable object defining the
    external symbols WANT (global_defs of the reference's object, read
    once by the caller, never None), or None."""
    bad = header_problem(obj)
    if bad:
        return bad
    got, why = global_defs(obj)
    if got is None:
        return "cannot read the output's symbols: " + why
    if got != want:
        diff = sorted(n for n in set(got) | set(want) if got.get(n) != want.get(n))[:10]
        return ("the object's external definitions differ from the reference's (name: tested, reference): "
                + ", ".join(f"{n}: {got.get(n)}, {want.get(n)}" for n in diff))
    return None


def oracle_ok(o, oracle):
    """Does an observation meet a corpus suite's own oracle?"""
    if not oracle:
        return True
    if not runs_normally(o):
        return False
    if oracle.get("exit0") and o["status"] != 0:
        return False
    return oracle.get("expected") is None or o["stdout"] == oracle["expected"]


def same(a, b):
    return a["status"] == b["status"] and a["stdout"] == b["stdout"]


def runs_normally(o):
    """An observation of a program that ran: an exit status, not a
    timeout, a death by signal or a launch failure."""
    return isinstance(o["status"], int) and o["status"] >= 0


def membership(src, cfg):
    """(verdict, why) under the real slice check if configured, else the
    lexical one: verdict "in", "out", or "error" (the checker failed)."""
    if cfg.slice_argv:
        v, diag = harness.slice_check(cfg.slice_argv, src)
        return v, "" if v == "in" else "slice check (lean-cc -fsyntax-only): " + diag
    # newline="": the byte allowlist sees the file's own line endings.
    with open(src, errors="replace", newline="") as f:
        errs = check_slice.check(f.read(), cfg.lexical_allow())
    return ("out" if errs else "in"), "; ".join(f"line {ln}: {m}" for ln, m in errs[:5])


def validate_verdict(v):
    """The interpreter's reply, checked field by field; a malformed reply
    is an interpreter error, never a verdict about the program."""
    if not isinstance(v, dict):
        return "the reply is not a JSON object"
    s = v.get("status")
    if s not in VERDICTS:
        return f"unknown status {s!r}"

    # An exit is a normal process exit status, 0..255: a negative number
    # is how subprocess reports a death by signal, which is never a
    # permitted observation.
    def outcome_ok(o):
        e = o.get("exit") if isinstance(o, dict) else None
        return isinstance(e, int) and not isinstance(e, bool) and 0 <= e <= 255 and isinstance(o.get("stdout"), str)
    if s == "unique" and not outcome_ok(v):
        return "a unique verdict needs an exit status in 0..255 and a string stdout"
    if s == "set":
        outs = v.get("outcomes")
        if not isinstance(outs, list) or not outs or not all(outcome_ok(o) for o in outs):
            return "a set verdict needs a non-empty list of outcomes, each with an exit status in 0..255 and a string stdout"
    return None


def interp_verdict(interp, srcs, work, timeout):
    """Run the interpreter hook: `INTERP prog.c [rt.c]` must exit 0 and
    print one JSON object (docs/TESTING.md, *Interpreter hook*). Returns
    the verdict, or {"status": "error", "why": ...}."""
    st, out, err = harness.run(harness.shlex.split(interp) + srcs, timeout=timeout * 10, cwd=work)
    if st != 0:
        return {"status": "error", "why": f"interpreter exited with status {st}: " + harness.decode(err, 500)}
    try:
        v = json.loads(out.decode())
    except (ValueError, UnicodeDecodeError) as e:
        return {"status": "error", "why": f"interpreter output is not JSON: {e}"}
    bad = validate_verdict(v)
    if bad:
        return {"status": "error", "why": "malformed interpreter reply: " + bad, "reply": harness.decode(out, 500)}
    return v


def permitted_fn(iv, ref):
    """The observations the program may have: those of a conclusive
    interpreter verdict, else (generated programs have a unique observation
    by construction, and the corpora are deterministic) exactly the
    reference's."""
    if iv and iv["status"] == "unique":
        return lambda o: runs_normally(o) and (o["status"], text(o["stdout"])) == (iv["exit"], iv["stdout"])
    if iv and iv["status"] == "set":
        allowed = {(x["exit"], x["stdout"]) for x in iv["outcomes"]}
        return lambda o: runs_normally(o) and (o["status"], text(o["stdout"])) in allowed
    return lambda o: same(o, ref)


def classify(src, cfg, work, want=None, oracle=None):
    """Build and run src (a path) with the reference, the sanitizers, the
    compiler under test and the interpreter; return a dict with "class"
    and details. If `want` is a class, stop as soon as the result cannot
    be that class (for reducers). `oracle` is a corpus suite's own oracle
    for the file, if it has one: {"expected": bytes, "merge": bool,
    "exit0": bool} (c-testsuite: exit status 0, and stdout and stderr in
    one stream equal to CASE.c.expected)."""
    os.makedirs(work, exist_ok=True)
    merge = bool(oracle and oracle.get("merge"))
    rt_objs = cfg.runtime_objs()
    res = {}
    # The compiler under test first: when reducing a disagreement, most
    # candidates either break it or compile, and these steps are cheap.
    cut_o = os.path.join(work, "cut.o")
    # (In the C locale, as nm and readelf: its diagnostics are parsed.)
    st, _, err = harness.run(cfg.cut + harness.CODE_MODEL_CC + ["-c", src, "-o", cut_o], timeout=max(120, cfg.timeout),
                             env=dict(os.environ, LC_ALL="C"))
    # (Whole, for cut_refused: the record keeps it truncated.)
    cut_st, cut_err = st, err
    cut_compiled = st == 0 and os.path.exists(cut_o)
    if not cut_compiled:
        res["cut_compile"] = {"status": st, "stderr": harness.decode(err)}
        if want not in (None, "cut-compile-fail"):
            return {"class": "uninteresting"}
    elif want == "cut-compile-fail" and not crash_in(harness.decode(err, 10 ** 9)) and (
            cfg.runtime != "none" or not own_problem(cut_o)):
        # (A compile that left an object but reported a crash, or, in a
        # corpus, one not usable by itself, may still be one:
        # ref_unreadable, below, which only a corpus file reaches.)
        return {"class": "uninteresting"}
    # Slice membership, independently of code generation: a compiler that
    # rejects an out-of-slice program is right, and a reduction must not
    # drift out of the slice.
    v, why = membership(src, cfg)
    if v == "error":
        return {"class": "slice-check-error", "why": why, **res}
    if v != "in":
        return {"class": "out-of-slice", "why": why, **res}
    # The reference, with the warnings that reject a broken program.
    ref_o, ref_exe = os.path.join(work, "ref.o"), os.path.join(work, "ref")
    st, _, err = harness.run(harness.REFERENCE + harness.REF_WERROR + ["-c", src, "-o", ref_o], timeout=120)
    if st != 0:
        # No reference observation prevents a comparison, not the report
        # of a failure seen independently: a compiler under test that
        # crashed, timed out or could not be started fails regardless.
        cc = res.get("cut_compile")
        if cc and cc["status"] != harness.REFUSAL_EXIT:
            return {"class": "cut-compile-fail", "why": f"compiler under test: status {cc['status']}", **res}
        if cfg.runtime == "none" and harness.is_rejection(st, err) and b"internal compiler error" not in err:
            # A corpus file that the frontend accepts but the host gcc
            # rejects (a GNU extension newer than this gcc, say): there is
            # no reference observation, which is reported, not a pass.
            # Only a rejection (exit 1 with an error diagnostic) counts: a
            # crash, a timeout or a launch failure of gcc is a failure.
            return {"class": "reference-rejects", "why": "reference does not compile: " + harness.decode(err, 600)}
        return {"class": "invalid", "why": f"reference compiler failed (status {st}): " + harness.decode(err)}
    # The reference's symbols (nm for main, readelf for the definitions),
    # each read once, must be readable: otherwise there is nothing to
    # decide or compare with, a failure of the reference's (not the
    # compiler under test's), never a pass. As when the reference does not
    # compile (above), a refusal of the compiler under test is then not a
    # result, but its crash, timeout or launch failure still fails.
    cc = res.get("cut_compile")

    def ref_unreadable(why):
        # (A compile that left an object but reported a crash, a Lean
        # panic that let it exit 0 say, failed too. The reference tool's
        # diagnostic is kept either way, in `ref_symbols`, for --raw-out.)
        crashed = (cc and not cut_refused(cut_st, cut_err, src)) or (
            not cc and crash_in(harness.decode(cut_err, 10 ** 9)))
        if crashed:
            # (The line that shows the crash, if one does, kept apart from
            # the record's truncated stderr: it may come after the cut.)
            line = crash_line(harness.decode(cut_err, 10 ** 9))
            seen = {"cut_crash": line} if line else {}
            if not cc:
                # (Its output kept too, so that --raw-out shows the crash.)
                return {"class": "cut-compile-fail", "why": f"compiler under test: status {cut_st}, and its "
                        "output reports a crash", "ref_symbols": why, **seen,
                        "cut_compile": {"status": cut_st, "stderr": harness.decode(cut_err)}, **res}
            return {"class": "cut-compile-fail", "why": f"compiler under test: status {cc['status']}",
                    "ref_symbols": why, **seen, **res}
        # (An output that is not, by itself, a usable relocatable object
        # is the compiler's failure, whatever the reference's object.)
        bad = None if cc else own_problem(cut_o)
        if bad:
            return {"class": "cut-compile-fail", "why": "compiler under test: " + bad, "ref_symbols": why, **res}
        return {"class": "invalid", "why": "cannot read the reference's object's symbols, so the external "
                "definitions cannot be compared: " + why, "ref_symbols": why, **res}
    has_main = None
    if cfg.runtime == "none":
        has_main, main_why = defines_main(ref_o)
        if has_main is None:
            return ref_unreadable(main_why)
    if cfg.runtime == "none" and not has_main:
        # A corpus file that is not a whole program: only compiled. A file
        # with a run oracle (.expected) must be a whole program. (Its
        # definitions are read first: nm finds no main in an object whose
        # symbol table it cannot read either, which is the reference's
        # failure, or the crash of the compiler under test.)
        want_defs, ref_why = global_defs(ref_o)
        if want_defs is None:
            return ref_unreadable(ref_why)
        if oracle:
            return {"class": "invalid", "why": "the file has an expected run output but defines no main", **res}
        if cc:
            return {"class": "cut-compile-fail", **res}
        bad = object_problem(cut_o, want_defs)
        if bad:
            return {"class": "cut-compile-fail", "why": "compiler under test: " + bad, **res}
        return {"class": "compile-only", **res}
    st, _, err = harness.run(["gcc"] + harness.CODE_MODEL_LD + [ref_o] + rt_objs + ["-o", ref_exe], timeout=120)
    if st != 0:
        return {"class": "invalid", "why": "reference does not link: " + harness.decode(err)}
    ref = observe(ref_exe, cfg.timeout, merge=merge)
    res["ref"] = ref
    if ref["status"] == harness.LAUNCH_ERROR:
        return {"class": "launch-fail", "why": "reference could not be started: " + harness.decode(ref["stderr"]), **res}
    if not runs_normally(ref):
        return {"class": "invalid", "why": f"reference run: status {ref['status']}", **res}
    if oracle and oracle.get("exit0") and ref["status"] != 0:
        return {"class": "invalid", "why": f"the suite requires exit status 0; the reference exits {ref['status']}", **res}
    if oracle and oracle.get("expected") is not None and ref["stdout"] != oracle["expected"]:
        return {"class": "invalid", "why": "the reference's output differs from the suite's expected output", **res}
    cut = cut_del = None
    if cut_compiled:
        cut_exe = os.path.join(work, "cut")
        st, _, err = harness.run(["gcc"] + harness.CODE_MODEL_LD + [cut_o] + rt_objs + ["-o", cut_exe], timeout=120)
        if st != 0:
            res["cut_link"] = {"status": st, "stderr": harness.decode(err)}
            if want not in (None, "cut-link-fail"):
                return {"class": "uninteresting"}
        else:
            if want == "cut-link-fail":
                return {"class": "uninteresting"}
            cut = observe(cut_exe, cfg.timeout, merge=merge)
            res["cut"] = cut
        # The delivery path: the compiler links the program itself (with
        # the gcc-built runtime object), so its linked-image check runs.
        if cfg.deliver:
            del_exe = os.path.join(work, "cut-delivered")
            st, _, err = harness.run(cfg.cut + harness.CODE_MODEL_CC + harness.CODE_MODEL_LD + [src] + rt_objs
                                     + ["-o", del_exe], timeout=max(120, cfg.timeout))
            if st != 0 or not os.path.exists(del_exe):
                res["cut_deliver"] = {"status": st, "stderr": harness.decode(err)}
            else:
                cut_del = observe(del_exe, cfg.timeout, merge=merge)
                res["cut_delivered"] = cut_del
        if want == "cut-deliver-fail" and "cut_deliver" not in res:
            return {"class": "uninteresting"}
    for o in (cut, cut_del):
        if o is not None and o["status"] == harness.LAUNCH_ERROR:
            return {"class": "launch-fail", "why": "compiled program could not be started: "
                    + harness.decode(o["stderr"]), **res}
    # The interpreter hook.
    iv = None
    if cfg.interp:
        # The hook runs in the scratch directory: absolute paths.
        iv = interp_verdict(cfg.interp, [os.path.abspath(src)] + cfg.runtime_srcs(), work, cfg.timeout)
        res["interp"] = iv
        if iv["status"] == "error":
            return {"class": "interp-error", "why": iv["why"], **res}
        if iv["status"] == "ub":
            return {"class": "invalid", "why": "interpreter reports undefined behaviour", **res}
    conclusive = iv is not None and iv["status"] in CONCLUSIVE
    permitted = permitted_fn(iv if conclusive else None, ref)
    # Exact equality with gcc is the oracle only where the observation is
    # known to be unique: by a conclusive verdict, by construction (the
    # generated programs), or, with no interpreter connected, by the
    # two-way convention (reported as pending). An inconclusive verdict on
    # a corpus program leaves its permitted set unknown: a difference from
    # gcc is then inconclusive, not a disagreement.
    strict = conclusive or cfg.runtime == "gen" or not cfg.interp
    # The uninitialised-read guard (corpora): a program whose behaviour
    # depends on the contents of uninitialised automatic storage has no
    # valid reference observation. Only a difference that is repeatable
    # (each build run twice, the same each time) and not permitted by a
    # conclusive verdict counts. It is evidence, not proof (two runs can
    # agree by chance), so it only replaces the comparisons with gcc (and
    # the sanitizer builds, whose observations are compared too): a
    # failure of the compiler under test, a crash or a timeout of either
    # path, or a miss of the suite's oracle still fails.
    uninit = None
    if cfg.init_guard and cfg.runtime == "none":
        obs, repeatable = [], True
        for init in ("pattern", "zero"):
            exe = os.path.join(work, "init-" + init)
            st, _, err = harness.run(cfg.init_guard + harness.CODE_MODEL_CC + harness.CODE_MODEL_LD
                                     + [f"-ftrivial-auto-var-init={init}", "-w", src, "-o", exe], timeout=120)
            if st != 0:
                return {"class": "invalid", "why": f"init guard ({init}) build fails: " + harness.decode(err), **res}
            pair = [observe(exe, cfg.timeout, merge=merge) for _ in range(2)]
            for o in pair:
                if o["status"] == harness.LAUNCH_ERROR:
                    return {"class": "launch-fail", "why": f"init guard ({init}) build could not be started: "
                            + harness.decode(o["stderr"]), **res}
            repeatable = repeatable and same(pair[0], pair[1])
            obs.append(pair[0])
        if repeatable and not same(obs[0], obs[1]) and not (conclusive and all(permitted(o) for o in obs)):
            uninit = ("behaviour differs between -ftrivial-auto-var-init=pattern and =zero (each repeatable), "
                      "so it reads uninitialised storage")
    if want == "disagree" and all(o is None or permitted(o) and runs_normally(o) and oracle_ok(o, oracle)
                                  for o in (cut, cut_del)):
        return {"class": "uninteresting"}
    # Sanitizer builds of the program and its runtime: each must run
    # without any sanitizer report (whatever it printed and however it
    # exited), and with a permitted observation.
    for name, argv in ([] if uninit else cfg.sanitizers):
        exe = os.path.join(work, "san-" + name)
        st, _, err = harness.run(argv + harness.CODE_MODEL_CC + harness.CODE_MODEL_LD + ["-w", src]
                                 + cfg.runtime_srcs() + ["-o", exe], timeout=180)
        if st != 0:
            return {"class": "invalid", "why": f"{name} build fails: " + harness.decode(err)}
        o = observe(exe, cfg.timeout * 4, env=harness.sanitizer_env(), merge=merge)
        if o["status"] == harness.LAUNCH_ERROR:
            return {"class": "launch-fail", "why": f"{name} build could not be started: " + harness.decode(o["stderr"])}
        # SANITIZER_EXIT is reserved only in generated programs; a corpus
        # program may exit with it, so there only the report text counts.
        if harness.sanitizer_report(o["status"], o["stderr"] + (o["stdout"] if merge else b""),
                                    reserved_exit=cfg.runtime == "gen"):
            return {"class": "invalid", "why": f"{name} reports an error (status {o['status']}): "
                    + harness.decode(o["stderr"] + (o["stdout"] if merge else b""), 2000)}
        if strict and not permitted(o) or not runs_normally(o) or not oracle_ok(o, oracle):
            return {"class": "invalid", "why": f"{name} run has an observation that is not permitted (status "
                    f"{o['status']}): " + harness.decode(o["stderr"], 2000)}
    if "cut_compile" in res:
        return {"class": "cut-compile-fail", **res}
    if "cut_link" in res:
        return {"class": "cut-link-fail", **res}
    if "cut_deliver" in res:
        return {"class": "cut-deliver-fail", **res}
    paths = [(w, o) for w, o in (("compiled", cut), ("delivered", cut_del)) if o is not None]
    # Every path first: a crash, a timeout or a miss of the suite's own
    # oracle on any path is a failure whatever the interpreter says, so an
    # inconclusive verdict on one path cannot hide it on another.
    for what, o in paths:
        if not runs_normally(o):
            return {"class": "disagree", "why": f"{what} program: status {o['status']}", **res}
        if not oracle_ok(o, oracle):
            return {"class": "disagree", "why": f"{what} program fails the suite's own oracle (exit status 0 and "
                    "the expected output)", **res}
    if uninit:
        return {"class": "uninit-dependent", "why": uninit, **res}
    for what, o in paths:
        if not permitted(o) and not strict:
            return {"class": "interp-inconclusive", "why": f"{what} program differs from gcc, and the "
                    "interpreter's verdict is inconclusive", **res}
        if o is not None and not permitted(o):
            if conclusive and same(o, ref):
                return {"class": "interp-disagree", "why": f"{what} program and reference agree, outside the "
                        "interpreter's verdict", **res}
            return {"class": "disagree", "why": f"{what} program", **res}
    if conclusive and not permitted(ref):
        return {"class": "interp-disagree", "why": "reference outside the interpreter's verdict", **res}
    if cfg.interp and not conclusive:
        return {"class": "interp-inconclusive", **res}
    return {"class": "agree", "three_way": conclusive, **res}


def jsonable(res):
    out = {}
    for k, v in res.items():
        if isinstance(v, dict):
            v = {kk: (harness.decode(vv) if isinstance(vv, bytes) else vv) for kk, vv in v.items()}
        out[k] = v
    return out


def run_seed(seed, cfg, out_dir, keep):
    src_text = gen_slice.generate(seed, cfg.features, cfg.size)
    work = os.path.join(cfg.scratch, f"seed-{seed}")
    os.makedirs(work, exist_ok=True)
    src = os.path.join(work, "prog.c")
    with open(src, "w") as f:
        f.write(src_text)
    t0 = time.time()
    try:
        res = classify(src, cfg, work)
    except Exception as e:  # a harness bug is a failure, never a pass
        res = {"class": "invalid", "why": f"harness error: {e!r}"}
    res["seconds"] = round(time.time() - t0, 2)
    case = None
    if res["class"] in FAILURES or res["class"] in INCONCLUSIVE or keep:
        case = os.path.join(out_dir, "cases", f"seed-{seed}")
        os.makedirs(case, exist_ok=True)
        shutil.copy(src, os.path.join(case, "prog.c"))
        meta = {"seed": seed, "generator": "gen_slice", "generator_version": gen_slice.GENERATOR_VERSION,
                "config": cfg.to_json(), "result": jsonable(res),
                "prog_sha256": hashlib.sha256(src_text.encode()).hexdigest()}
        with open(os.path.join(case, "meta.json"), "w") as f:
            json.dump(meta, f, indent=1)
    shutil.rmtree(work, ignore_errors=True)
    return seed, res, case


def resolve_slice(a, scratch):
    """The real slice check to use, per --slice auto|on|off: its argv, or
    None for the lexical check. Prints a notice; raises SystemExit(2) when
    --slice on and the check is unavailable or broken."""
    if a.slice == "off":
        print("difftest: slice check: lexical only (--slice off)")
        return None
    argv = harness.slice_argv(a.slice_check)
    st, why = harness.probe_slice(argv, scratch)
    if st == "ready":
        print(f"difftest: slice check: {' '.join(argv)} -fsyntax-only")
        return argv
    if a.slice == "on" or st == "broken" and (a.slice_check or os.environ.get("SLICE_CHECK")):
        print(f"difftest: --slice on, but the slice check is {st}: {why}", file=sys.stderr)
        raise SystemExit(2)
    print(f"difftest: slice check: lexical only (lean-cc -fsyntax-only is {st}: {why[:200]})")
    return None


def resolve_sanitizers(a):
    if a.sanitize == "off":
        return []
    sans = harness.detect_sanitizers()
    if a.sanitize == "on" and not sans:
        print("difftest: --sanitize on, but no sanitizer build works on this host", file=sys.stderr)
        raise SystemExit(2)
    return sans


def tally(results, label):
    """Count the classes of (name, res, case) results, print failures;
    return (counts, failures)."""
    counts, failures = {}, []
    three = 0
    for name, res, case in results:
        c = res["class"]
        counts[c] = counts.get(c, 0) + 1
        three += 1 if res.get("three_way") else 0
        if c in FAILURES or c in INCONCLUSIVE:
            why = res.get("why", "")
            print(f"{'FAIL' if c in FAILURES else 'NOTE'} {label} {name}: {c} {why[:300]}".rstrip())
            if c in FAILURES:
                failures.append((name, c, case))
    return counts, failures, three


NOT_REDUCIBLE = ("invalid", "out-of-slice", "interp-error", "launch-fail", "slice-check-error")


def interp_coverage(cfg, counts, three):
    """PLAN.md requires the interpreter's verdict; until it is connected,
    a two-way agreement is not a three-way pass, and the coverage is
    reported as pending."""
    if not cfg.interp:
        return "pending"
    return f"{three} three-way, {counts.get('interp-inconclusive', 0)} inconclusive"


def cmd_run(a):
    seeds = harness.parse_seeds(a.seeds)
    feats = gen_slice.parse_features(a.features)
    out_dir = os.path.abspath(a.out)
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="difftest-", dir=os.environ.get("TMPDIR"))
    try:
        sans = resolve_sanitizers(a)
        sl = resolve_slice(a, scratch)
        cfg = Config(harness.cut_argv(a.cc), feats, a.size, a.timeout, sans, a.interp, scratch,
                     slice_argv=sl, deliver=not a.no_deliver)
        print(f"difftest: compiler under test: {' '.join(cfg.cut)} (-c, and its own link: "
              f"{'on' if cfg.deliver else 'off'})")
        print(f"difftest: reference: {' '.join(harness.REFERENCE)}; sanitizers: "
              f"{', '.join(n for n, _ in sans) or 'none'}; interpreter: {a.interp or 'none (coverage pending)'}")
        print(f"difftest: generator gen_slice v{gen_slice.GENERATOR_VERSION}, size {a.size}, "
              f"features \"{gen_slice.feature_string(feats)}\", seeds {seeds.start}:{seeds.stop}")
        cfg.runtime_objs()
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            results = list(ex.map(lambda s: run_seed(s, cfg, out_dir, a.keep), seeds))
        counts, failures, three = tally(results, "seed")
        reduced = []
        if a.reduce and failures:
            for seed, c, case in failures[:a.reduce_max]:
                # Infrastructure failures are not properties of the
                # program: reducing them would only find another failure
                # of the tool (the case keeps the original diagnostic).
                if c in NOT_REDUCIBLE:
                    continue
                why = cfg.lexical_unreducible()
                if why:
                    print(f"difftest: seed {seed} not reduced: {why}")
                    continue
                r = reduce_with(case, a.reducer)
                reduced.append({"seed": seed, "class": c, "reproducer": r})
        n = len(seeds)
        nfail = sum(counts.get(c, 0) for c in FAILURES)
        summary = {
            "harness": "difftest", "generator": "gen_slice",
            "generator_version": gen_slice.GENERATOR_VERSION,
            "seeds": [seeds.start, seeds.stop], "programs": n,
            "counts": counts, "failures": nfail,
            "disagreements": counts.get("disagree", 0) + counts.get("interp-disagree", 0),
            "inconclusive": sum(counts.get(c, 0) for c in INCONCLUSIVE),
            "three_way": three, "interp_coverage": interp_coverage(cfg, counts, three),
            "slice_check": "frontend" if sl else "lexical",
            "config": cfg.to_json(), "seconds": round(time.time() - t0, 1),
            "failed_seeds": [s for s, _, _ in failures], "reduced": reduced,
        }
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        print(f"difftest: {n} seeds, {summary['disagreements']} disagreements, "
              f"{counts.get('cut-compile-fail', 0)} compile failures, {counts.get('cut-link-fail', 0)} link "
              f"failures, {counts.get('cut-deliver-fail', 0)} delivery failures, {counts.get('invalid', 0)} invalid "
              f"programs, {counts.get('out-of-slice', 0)} out of slice, {counts.get('interp-error', 0)} interpreter "
              f"errors, {counts.get('launch-fail', 0)} launch failures, {summary['inconclusive']} inconclusive "
              f"({counts.get('agree', 0)} agree; interpreter: {summary['interp_coverage']}) in {summary['seconds']}s")
        return 1 if nfail else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


# ---- corpora ----

# The Lake package of lean-c-frontend is `LeanCFrontend` (its checkout directory and
# its name in lake-manifest.json); the repository keeps its name.
FRONTEND = os.path.join(harness.REPO, ".lake", "packages", "LeanCFrontend")


def bench_cache():
    """The cache root bench/fetch.sh uses ($BENCH_CACHE, else
    <repo>/.cache/bench), as an absolute path: the corpus is read from the
    same tree that fetch.sh verifies."""
    return os.path.abspath(os.environ.get("BENCH_CACHE") or os.path.join(harness.REPO, ".cache", "bench"))


def corpus_die(msg):
    print("difftest: " + msg, file=sys.stderr)
    raise SystemExit(2)


def git_rev(revision_field):
    m = re.match(r"^git ([0-9a-f]{40})\b", revision_field)
    return m.group(1) if m else None


def c_testsuite_files():
    """The c-testsuite cases, from the pinned tree only: the record is
    verified first (bench/fetch.sh --verify-only --kind=tool, which also
    checks the cached tree is exactly the checksummed archive's), and the
    record's exclusions are applied. Returns ([paths], {path: reason})."""
    rec = harness.manifest_record("c-testsuite")
    if not rec or not git_rev(rec.get("revision", [""])[0]):
        corpus_die("--c-testsuite: tests/MANIFEST has no [c-testsuite] record with a git revision")
    cache = bench_cache()
    env = dict(os.environ, BENCH_CACHE=cache)
    st, out, err = harness.run([os.path.join(harness.REPO, "bench", "fetch.sh"), "--verify-only", "--kind=tool",
                                "c-testsuite"], timeout=600, env=env)
    if st != 0:
        corpus_die("--c-testsuite: the cached tree does not verify against tests/MANIFEST (run bench/fetch.sh "
                   "c-testsuite): " + harness.decode(out + err, 600))
    root = os.path.join(cache, "c-testsuite", "unpacked")
    d = os.path.join(root, f"c-testsuite-{git_rev(rec['revision'][0])}", "tests", "single-exec")
    excluded = {}
    for e in rec.get("exclude", []):
        rel, _, why = e.partition(" ")
        excluded[os.path.join(root, rel)] = why
    files = sorted(glob.glob(os.path.join(d, "*.c")))
    # A case's licence is given by its .otags (tests/LICENSE): a case
    # without one must be excluded in the record, with the reason.
    unlicensed = [p for p in files if p not in excluded and not os.path.exists(p + ".otags")]
    if unlicensed:
        corpus_die("--c-testsuite: cases without .otags (no stated licence) that tests/MANIFEST does not exclude: "
                   + ", ".join(os.path.basename(p) for p in unlicensed[:10]))
    return files, excluded


def frontend_files():
    """The frontend corpus files listed in tests/MANIFEST
    [lean-c-frontend-corpus], after checking that lake-manifest.json pins
    lean-c-frontend at the record's revision, that the checkout is at it,
    and that every file has its recorded checksum."""
    if not os.path.isdir(FRONTEND):
        corpus_die(f"--frontend: {FRONTEND} not found (lean-c-frontend is not a dependency of this checkout)")
    rec = harness.manifest_record("lean-c-frontend-corpus")
    rev = git_rev(rec.get("revision", [""])[0]) if rec else None
    if not rev:
        corpus_die("--frontend: tests/MANIFEST has no [lean-c-frontend-corpus] record with a git revision")
    with open(os.path.join(harness.REPO, "lake-manifest.json")) as f:
        pins = {p.get("name", "").strip("\u00ab\u00bb"): p.get("rev") for p in json.load(f).get("packages", [])}
    if pins.get("LeanCFrontend") != rev:
        corpus_die(f"--frontend: lake-manifest.json pins lean-c-frontend (package LeanCFrontend) at {pins.get('LeanCFrontend')}, "
                   f"tests/MANIFEST records {rev}; update the record first")
    st, out, _ = harness.run(["git", "-C", FRONTEND, "rev-parse", "HEAD"], timeout=60)
    if st != 0 or out.decode().strip() != rev:
        corpus_die(f"--frontend: the checkout {FRONTEND} is not at {rev}")
    files = []
    for e in rec.get("file", []):
        sha, _, rel = e.partition(" ")
        p = os.path.join(FRONTEND, rel)
        with open(p, "rb") as f:
            got = hashlib.sha256(f.read()).hexdigest()
        if got != sha:
            corpus_die(f"--frontend: {rel} has sha256 {got}, tests/MANIFEST records {sha} (refusing)")
        files.append(p)
    return files


def corpus_files(a):
    """(corpus name, path) of every candidate file, and the excluded ones
    with their reasons."""
    out, excluded = [], {}
    for d in a.dir or []:
        for p in sorted(glob.glob(os.path.join(d, "**", "*.c"), recursive=True)):
            out.append(("dir", os.path.abspath(p)))
    if a.frontend:
        out += [("frontend", p) for p in frontend_files()]
    if a.c_testsuite:
        ps, excluded = c_testsuite_files()
        out += [("c-testsuite", p) for p in ps if p not in excluded]
    return out, excluded


INIT_GUARD_CANDIDATES = (["gcc", "-O0"], ["clang", "-O0"],
                         # clang before 16 accepts =zero only with this flag.
                         ["clang", "-O0", "-enable-trivial-auto-var-init-zero-knowing-it-will-be-removed-from-clang"])


def detect_init_guard(scratch):
    """A compiler with -ftrivial-auto-var-init=pattern and =zero (gcc 12+,
    clang), for the corpora's uninitialised-read guard; None if none."""
    src = os.path.join(scratch, "init.c")
    with open(src, "w") as f:
        f.write("int main(void) { return 0; }\n")
    for argv in INIT_GUARD_CANDIDATES:
        if all(harness.run(argv + [f"-ftrivial-auto-var-init={i}", src, "-o", os.path.join(scratch, "init")],
                           timeout=120)[0] == 0 for i in ("pattern", "zero")):
            return argv
    return None


def origin(path):
    """A c-testsuite case's recorded origin (its .otags file), if any."""
    for ext in (".otags",):
        if os.path.exists(path + ext):
            with open(path + ext, errors="replace") as f:
                return " ".join(f.read().split())
    return None


def run_corpus_file(item, cfg, out_dir, raw_dir=None):
    corpus, path = item
    work = tempfile.mkdtemp(prefix="corpus-", dir=cfg.scratch)
    rec = {"corpus": corpus, "path": path}
    with open(path, "rb") as f:
        rec["sha256"] = hashlib.sha256(f.read()).hexdigest()
    o = origin(path)
    if o:
        rec["origin"] = o
    try:
        v, why = membership(path, cfg)
        if v != "in":
            # A checker error is not a rejection: the case cannot be
            # silently dropped. It is a failure, recorded like any other
            # (redacted: the checker's diagnostics quote the file).
            res = {"class": "slice-check-error", "why": why} if v == "error" else {"class": "not-in-slice"}
            return finish_corpus_file(path, corpus, {**rec, **res}, cfg, out_dir, raw_dir)
        oracle = None
        if corpus == "c-testsuite" or os.path.exists(path + ".expected"):
            # c-testsuite's runners/single-exec/posix: exit 0, `> out 2>&1`,
            # diff with CASE.c.expected (also the convention for --dir
            # corpora that have .expected files).
            with open(path + ".expected", "rb") as f:
                oracle = {"expected": f.read(), "merge": True, "exit0": True}
        try:
            res = classify(path, cfg, work, oracle=oracle)
        except Exception as e:
            res = {"class": "invalid", "why": f"harness error: {e!r}"}
        rec.update(jsonable(res))
    finally:
        shutil.rmtree(work, ignore_errors=True)
    return finish_corpus_file(path, corpus, rec, cfg, out_dir, raw_dir)


def finish_corpus_file(path, corpus, rec, cfg, out_dir, raw_dir):
    name = f"{corpus}-{hashlib.sha256(path.encode()).hexdigest()[:12]}"
    if raw_dir and (rec["class"] in FAILURES or rec["class"] in INCONCLUSIVE):
        # The raw result (diagnostics and observations, which can quote the
        # file) only in the local --raw-out directory.
        os.makedirs(raw_dir, exist_ok=True)
        with open(os.path.join(raw_dir, name + ".json"), "w") as f:
            json.dump({"config": cfg.to_json(), "result": rec}, f, indent=1)
    rec = redact(rec)
    case = None
    if rec["class"] in FAILURES:
        # The case records the file's path, checksum, class and the
        # statuses, never a copy of the file or an excerpt of it:
        # third-party corpus files are not redistributed (tests/MANIFEST).
        case = os.path.join(out_dir, "cases", name)
        os.makedirs(case, exist_ok=True)
        with open(os.path.join(case, "meta.json"), "w") as f:
            json.dump({"config": cfg.to_json(), "result": rec}, f, indent=1)
    return path, rec, case


STATUS_KEYS = ("ref", "cut", "cut_delivered", "cut_compile", "cut_link", "cut_deliver")


def redact(rec):
    """A corpus result as exported (summary, failing cases, log): the
    file's path, checksum, origin and class, the reason without the
    diagnostics or output it quoted (the text up to its first ": "), and
    the exit statuses. Compiler diagnostics quote source lines, and
    observations are the program's output: neither leaves the machine,
    except through --raw-out."""
    out = {k: rec[k] for k in ("corpus", "path", "sha256", "origin", "class", "three_way") if k in rec}
    if rec.get("why"):
        out["why"] = rec["why"].split(": ", 1)[0][:200]
    # Always present, {} when no step was reached, so that the summary and
    # a failing case's meta.json have one shape.
    out["statuses"] = {k: rec[k]["status"] for k in STATUS_KEYS if isinstance(rec.get(k), dict) and "status" in rec[k]}
    if isinstance(rec.get("interp"), dict):
        out["interp"] = rec["interp"].get("status")
    return out


def corpus_tally(results):
    """Two mappings of counts per corpus: the candidates and those in the
    slice (`{'dir': {'candidates': 1, 'in_slice': 0}}`), and the number
    the slice check excluded (`not-in-slice`, `{'dir': 1}`): the slice check's refusals,
    of programs outside the slice and, with the lexical fallback, of some
    inside it (for the verdicts see `membership`; docs/TESTING.md,
    *Slice restriction*)."""
    by_corpus, not_in = {}, {}
    for r in results:
        b = by_corpus.setdefault(r["corpus"], {"candidates": 0, "in_slice": 0})
        b["candidates"] += 1
        b["in_slice"] += r["class"] not in ("not-in-slice", "slice-check-error")
        not_in[r["corpus"]] = not_in.get(r["corpus"], 0) + (r["class"] == "not-in-slice")
    return by_corpus, not_in


def cmd_corpus(a):
    out_dir = os.path.abspath(a.out)
    raw_dir = os.path.abspath(a.raw_out) if a.raw_out else None
    os.makedirs(out_dir, exist_ok=True)
    scratch = tempfile.mkdtemp(prefix="difftest-corpus-", dir=os.environ.get("TMPDIR"))
    try:
        items, excluded = corpus_files(a)
        for p, why in sorted(excluded.items()):
            print(f"difftest: corpus: excluded by tests/MANIFEST: {os.path.relpath(p, harness.REPO)}: {why[:200]}")
        if not items:
            print("difftest: corpus: no candidate files", file=sys.stderr)
            return 2
        sans = resolve_sanitizers(a)
        sl = resolve_slice(a, scratch)
        guard = None if a.no_init_guard else detect_init_guard(scratch)
        if guard is None and not a.no_init_guard:
            print("difftest: corpus: no compiler with -ftrivial-auto-var-init here; the uninitialised-read guard is off")
        cfg = Config(harness.cut_argv(a.cc), frozenset(), "medium", a.timeout, sans, a.interp, scratch,
                     slice_argv=sl, runtime="none", deliver=not a.no_deliver, init_guard=guard)
        print(f"difftest: corpus: {len(items)} candidate files; compiler under test: {' '.join(cfg.cut)}; "
              f"sanitizers: {', '.join(n for n, _ in sans) or 'none'}; interpreter: {a.interp or 'none (coverage pending)'}")
        t0 = time.time()
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            results = list(ex.map(lambda it: run_corpus_file(it, cfg, out_dir, raw_dir), items))
        selected = [(p, r, c) for p, r, c in results if r["class"] != "not-in-slice"]
        counts, failures, three = tally([(os.path.relpath(p, harness.REPO), r, c) for p, r, c in selected], "file")
        nfail = sum(counts.get(c, 0) for c in FAILURES)
        by_corpus, not_in = corpus_tally([r for _, r, _ in results])
        summary = {"harness": "difftest-corpus", "corpora": by_corpus, "not_in_slice": not_in,
                   "counts": counts, "failures": nfail,
                   "three_way": three, "interp_coverage": interp_coverage(cfg, counts, three),
                   "slice_check": "frontend" if sl else "lexical", "config": cfg.to_json(),
                   "seconds": round(time.time() - t0, 1), "init_guard": guard,
                   "excluded": {os.path.relpath(p, harness.REPO): w for p, w in excluded.items()},
                   # Every selected file with its origin and its exit statuses
                   # (`redact`'s), as tests/MANIFEST requires.
                   "selected": [{**{k: r.get(k) for k in ("corpus", "path", "sha256", "origin", "class")},
                                 "statuses": r["statuses"]}
                                for _, r, _ in selected]}
        with open(os.path.join(out_dir, "summary.json"), "w") as f:
            json.dump(summary, f, indent=1)
        checker = "real" if sl else "lexical"
        per = ", ".join(f"{k}: {v['in_slice']} of {v['candidates']} in the slice ({not_in.get(k, 0)} excluded by "
                        f"the {checker} slice check)" for k, v in sorted(by_corpus.items()))
        print(f"difftest: corpus: {per}; {len(selected)} tested, {nfail} failing "
              f"({counts.get('agree', 0)} agree, {counts.get('compile-only', 0)} compile-only, "
              f"{counts.get('reference-rejects', 0)} rejected by the reference compiler, "
              f"{counts.get('uninit-dependent', 0)} reading uninitialised storage, {len(excluded)} excluded by tests/MANIFEST; "
              f"interpreter: {summary['interp_coverage']}) in {summary['seconds']}s")
        return 1 if nfail else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_slice(a):
    """Every generated program of a seed range under the real slice check."""
    seeds = harness.parse_seeds(a.seeds)
    feats = gen_slice.parse_features(a.features)
    scratch = tempfile.mkdtemp(prefix="difftest-slice-", dir=os.environ.get("TMPDIR"))
    try:
        argv = harness.slice_argv(a.slice_check)
        st, why = harness.probe_slice(argv, scratch)
        if st != "ready":
            print(f"difftest: slice check is {st}: {why}", file=sys.stderr)
            return 2

        def one(seed):
            p = os.path.join(scratch, f"s{seed}.c")
            with open(p, "w") as f:
                f.write(gen_slice.generate(seed, feats, a.size))
            return seed, harness.slice_check(argv, p)
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            res = list(ex.map(one, seeds))
        bad = [(s, d) for s, (v, d) in res if v == "out"]
        errs = [(s, d) for s, (v, d) in res if v == "error"]
        for s, d in bad[:10]:
            print(f"FAIL seed {s}: out of the slice: {d[:400]}")
        for s, d in errs[:10]:
            print(f"FAIL seed {s}: slice checker error: {d[:400]}")
        print(f"difftest: slice: {len(seeds)} programs (size {a.size}), {len(bad)} outside the slice, "
              f"{len(errs)} slice checker errors")
        # 1: some programs are rejected; 2: the checker itself failed.
        return 2 if errs else 1 if bad else 0
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


# ---- reduction ----

def make_checker(meta_path, scratch, timeout=None):
    """The interestingness test of a case, in process: a function from a
    path to True iff the file shows the case's failure class and is still
    in the first slice (checked with the case's slice check)."""
    with open(meta_path) as f:
        meta = json.load(f)
    cfg = Config.from_json(meta["config"], scratch)
    if timeout:
        cfg.timeout = timeout
    want = meta["result"]["class"]
    if want in NOT_REDUCIBLE:
        # Such a class does not establish slice membership (or anything
        # about the program), so no candidate could be judged by it.
        raise ValueError(f"a {want} case has no interestingness test")
    why = cfg.lexical_unreducible()
    if why:
        raise ValueError(why)
    count = [0]

    def check(path, verbose=False):
        count[0] += 1
        work = os.path.join(scratch, f"w{count[0]}")
        try:
            res = classify(os.path.abspath(path), cfg, work, want=want)
        finally:
            shutil.rmtree(work, ignore_errors=True)
        if verbose:
            print(json.dumps(jsonable(res), indent=1)[:4000])
        return res["class"] == want
    return check


def reduce_with(case, tool):
    scratch = tempfile.mkdtemp(prefix="difftest-reduce-", dir=os.environ.get("TMPDIR"))
    try:
        return reducer.reduce_case(case, tool=tool, log=print,
                                   checker=make_checker(os.path.join(case, "meta.json"), scratch))
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_check(a):
    """Interestingness test: exit 0 iff FILE shows the case's failure class
    while remaining a valid program."""
    scratch = tempfile.mkdtemp(prefix="difftest-check-", dir=os.environ.get("TMPDIR"))
    try:
        try:
            check = make_checker(a.meta, scratch, a.timeout)
        except ValueError as e:
            print(f"difftest: check: {e}", file=sys.stderr)
            return 2
        return 0 if check(a.file, a.verbose) else 1
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def cmd_reduce(a):
    with open(os.path.join(os.path.abspath(a.case), "meta.json")) as f:
        c = json.load(f)["result"]["class"]
    if c in NOT_REDUCIBLE:
        print(f"difftest: reduce: a {c} case is a failure of a tool, not of the program; not reduced",
              file=sys.stderr)
        return 2
    try:
        ok = reduce_with(os.path.abspath(a.case), a.reducer)
    except ValueError as e:
        # No interestingness test (see `make_checker`): not reduced.
        print(f"difftest: reduce: {e}; not reduced", file=sys.stderr)
        return 2
    return 0 if ok else 1


def cmd_probe(a):
    scratch = tempfile.mkdtemp(prefix="difftest-probe-", dir=os.environ.get("TMPDIR"))
    try:
        st, msg = harness.probe_cut(harness.cut_argv(a.cc), scratch)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    print(f"{st}{': ' + msg if msg else ''}")
    return {"ready": 0, "not-yet": 3, "intake-only": 4}.get(st, 1)


def cmd_sanitizers(a):
    for n, _ in harness.detect_sanitizers():
        print(n)
    return 0


def add_common(r):
    r.add_argument("--cc", help="compiler under test (default $CC_UNDER_TEST, else lean-cc)")
    r.add_argument("--timeout", type=float, default=10.0, help="seconds per program run")
    r.add_argument("--sanitize", default="auto", choices=["auto", "on", "off"])
    r.add_argument("--slice", default="auto", choices=["auto", "on", "off"],
                   help="the real slice check (lean-cc -fsyntax-only): auto uses it when available")
    r.add_argument("--slice-check", help="slice checker command (default $SLICE_CHECK, else lean-cc)")
    r.add_argument("--no-deliver", action="store_true",
                   help="skip the delivery path (the compiler under test linking the program itself)")
    r.add_argument("--interp", default=os.environ.get("INTERP_UNDER_TEST"),
                   help="interpreter hook command (default $INTERP_UNDER_TEST)")
    r.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--seeds", required=True, help="A:B, the half-open range [A, B)")
    r.add_argument("--features", default="", help="changes to the default feature set, e.g. -arrays")
    r.add_argument("--size", default="medium", choices=sorted(gen_slice.SIZES))
    add_common(r)
    r.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "difftest"))
    r.add_argument("--keep", action="store_true", help="keep every case, not only failures")
    r.add_argument("--reduce", action="store_true", help="minimise each failing case")
    r.add_argument("--reduce-max", type=int, default=3, help="minimise at most this many cases")
    r.add_argument("--reducer", default="auto", choices=["auto", "builtin", "cvise", "creduce"])
    k = sub.add_parser("corpus")
    k.add_argument("--dir", action="append", help="a directory of C files (recursively)")
    k.add_argument("--frontend", action="store_true", help="the lean-c-frontend corpus (its tests/, without fail/)")
    k.add_argument("--c-testsuite", action="store_true", help="c-testsuite single-exec (bench/fetch.sh c-testsuite)")
    k.add_argument("--no-init-guard", action="store_true",
                   help="skip the -ftrivial-auto-var-init=pattern/zero comparison")
    add_common(k)
    k.add_argument("--out", default=os.path.join(harness.REPO, "tests", "out", "difftest-corpus"))
    k.add_argument("--raw-out", help="a local directory for the raw results of failing and inconclusive files "
                   "(diagnostics and output, which can quote third-party files; never upload it)")
    s = sub.add_parser("slice")
    s.add_argument("--seeds", required=True)
    s.add_argument("--features", default="")
    s.add_argument("--size", default="medium", choices=sorted(gen_slice.SIZES))
    s.add_argument("--slice-check")
    s.add_argument("-j", "--jobs", type=int, default=min(8, os.cpu_count() or 1))
    c = sub.add_parser("check")
    c.add_argument("--meta", required=True)
    c.add_argument("--timeout", type=float)
    c.add_argument("-v", "--verbose", action="store_true")
    c.add_argument("file")
    d = sub.add_parser("reduce")
    d.add_argument("--reducer", default="auto", choices=["auto", "builtin", "cvise", "creduce"])
    d.add_argument("case")
    p = sub.add_parser("probe")
    p.add_argument("--cc")
    sub.add_parser("sanitizers")
    a = ap.parse_args(argv)
    try:
        return {"run": cmd_run, "corpus": cmd_corpus, "slice": cmd_slice, "check": cmd_check,
                "reduce": cmd_reduce, "probe": cmd_probe, "sanitizers": cmd_sanitizers}[a.cmd](a)
    except ValueError as e:
        print(f"difftest: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
