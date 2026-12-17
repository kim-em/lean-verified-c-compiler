# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Shared helpers of the differential (tests/difftest) and ABI (tests/abi)
harnesses: finding the compiler under test and the slice checker, running
commands with a timeout, seed ranges, and detecting the sanitizer builds
used to validate generated programs. See docs/TESTING.md."""

import os
import re
import resource
import shlex
import signal
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_CC = os.path.join(REPO, ".lake", "build", "bin", "lean-cc")

# The diagnostic lean-cc gives for C input before it has a C frontend
# (milestone 1, Driver/Main.lean).
NOT_YET_C = "compiling C requires lean-c-frontend, which is not yet available"
# The diagnostic lean-cc gives for an in-slice C input once the frontend
# and the slice check are there but code generation is not (milestone-3
# intake, Driver/Main.lean). Only these two exact refusals make the
# harnesses skip running lean-cc's code; any other failure to compile is a
# failure.
INTAKE_ONLY = "code generation for C is not implemented yet"
# The exit status of both refusals (lean-cc's error exit).
REFUSAL_EXIT = 1

# The status of a command that could not be started at all (OSError):
# never an exit status of the program, so it is never compared as one.
LAUNCH_ERROR = "launch-error"

# The code model of milestone 3 (docs/TESTING.md, *Code model*): non-PIC
# objects in non-PIE executables. Every compile of the harnesses passes
# CODE_MODEL_CC (the reference, the compiler under test, the runtime, the
# sanitizer and init-guard builds) and every link CODE_MODEL_LD (gcc's
# links and the compiler under test's own), whatever the host gcc's
# default: a PIE-default gcc would otherwise reject the valid non-PIE
# objects of the compiler under test (R_X86_64_32). PIE and PIC are later
# code-model slices (PLAN.md), which add their own mode here.
CODE_MODEL = "non-pie"
CODE_MODEL_CC = ["-fno-pie"]
CODE_MODEL_LD = ["-no-pie"]

# The reference compiler of PLAN.md, Testing item 1.
REFERENCE = ["gcc", "-O0"] + CODE_MODEL_CC

# Warnings that must not occur in a valid generated (or reduced) program;
# they catch, for instance, a reducer deleting a return statement.
REF_WERROR = ["-Werror=return-type", "-Werror=implicit-function-declaration",
              "-Werror=int-conversion", "-Werror=incompatible-pointer-types",
              "-Werror=implicit-int"]


def cut_argv(arg=None):
    """The compiler under test: --cc, else $CC_UNDER_TEST, else lean-cc.
    A string is split as a shell command line, so it may carry flags."""
    spec = arg or os.environ.get("CC_UNDER_TEST") or LEAN_CC
    return shlex.split(spec)


# The stack limit of a program under observation: 1 GiB (or the hard
# limit, if lower). The verified backend's frames are unoptimised, with a
# slot for every temporary (a generated function's frame can be 16 KiB),
# so a generated recursion 500 deep exhausts the default 8 MiB stack.
# Stack exhaustion is a permitted outcome (PLAN.md, "Finite stack"), but
# it compares nothing, so every program -- the reference, the
# sanitizer builds and the compiler under test alike -- runs with
# the same larger stack.
STACK_LIMIT = 1 << 30


def stack_limit():
    """Set RLIMIT_STACK to STACK_LIMIT (capped at the hard limit) in the
    child before exec, so the program's main thread may grow that far."""
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    want = STACK_LIMIT if hard == resource.RLIM_INFINITY else min(STACK_LIMIT, hard)
    if soft == resource.RLIM_INFINITY or soft < want:
        resource.setrlimit(resource.RLIMIT_STACK, (want, hard))


REAP = os.path.join(os.path.dirname(os.path.abspath(__file__)), "reap.py")


def run(argv, timeout=None, cwd=None, stdin=subprocess.DEVNULL, env=None, merge=False, stack=False):
    """Run argv; return (status, stdout, stderr). status is the exit code,
    -N for death by signal N, "timeout", or LAUNCH_ERROR if the command
    could not be started (stderr then holds the reason). Output is bytes.
    With merge, stderr goes into the same stream as stdout (as a shell's
    `> out 2>&1`), and the returned stderr is empty. With stack, the
    command runs with the stack limit STACK_LIMIT (stack_limit)."""
    return run_ns(argv, timeout, cwd, stdin, env, merge, stack)[:3]


def run_ns(argv, timeout=None, cwd=None, stdin=subprocess.DEVNULL, env=None, merge=False, stack=False):
    """`run`, and the command's own wall time in ns as reap.py measured it
    (without reap.py's start and cleanup), or None if it did not finish."""
    # Under reap.py, a child subreaper: when the command exits, the
    # descendants it leaves (lean-cc's host gcc -E, in a session of its
    # own, #252) are killed, so none holds the output pipes open; on a
    # timeout, reap.py is signalled and kills the whole tree, every
    # descendant of which is its child to find.
    rfd, wfd = os.pipe()
    try:
        try:
            p = subprocess.Popen([sys.executable, "-I", REAP, str(wfd)] + list(argv), cwd=cwd, stdin=stdin,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT if merge else subprocess.PIPE,
                                 env=env, preexec_fn=stack_limit if stack else None, pass_fds=(wfd,))
        except OSError as e:
            return LAUNCH_ERROR, b"", str(e).encode(), None
        finally:
            os.close(wfd)
        timed = False
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed = True
            out, err = stop(p)
        except BaseException:
            stop(p)
            raise
        with os.fdopen(rfd, "rb") as f:
            rfd = -1
            notes = f.read().decode(errors="replace").splitlines()
    finally:
        if rfd >= 0:
            os.close(rfd)
    ns = next((int(x[3:]) for x in notes if x.startswith("ns ")), None)
    if timed:
        return "timeout", out or b"", err or b"", None
    for x in notes:
        if x.startswith("error: "):
            return LAUNCH_ERROR, b"", x[len("error: "):].encode(), None
        if x.startswith("stuck: "):
            # A survivor of the cleanup: no outcome, a failure of this host.
            return "timeout", out or b"", (err or b"") + x.encode() + b"\n", None
    return p.returncode, out, err or b"", ns


def stop(p):
    """Stop reap.py P and its tree: SIGTERM, on which reap.py kills every
    descendant (each its child) and dies; if it has not within 30 s,
    `kill_tree`. The output read meanwhile, bounded."""
    try:
        p.send_signal(signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        return p.communicate(timeout=30)
    except subprocess.TimeoutExpired:
        kill_tree(p.pid)
    try:
        return p.communicate(timeout=10)
    except subprocess.TimeoutExpired:
        p.kill()
        return b"", b""


def kill_tree(root):
    """SIGKILL ROOT and every descendant. Each is stopped first (SIGSTOP),
    and the stopped tree is listed again (by the tasks' `children`
    files) until a listing finds no new process, so that none starts
    another unseen while it is being killed; each process is found while
    its parent, stopped and unreaped, still holds it, so no reused ID is
    signalled."""
    seen = []
    def children(q):
        out = []
        try:
            tasks = os.listdir(f"/proc/{q}/task")
        except OSError:
            return out
        for t in tasks:
            try:
                with open(f"/proc/{q}/task/{t}/children", "rb") as f:
                    out.extend(int(x) for x in f.read().split())
            except OSError:
                pass
        return out
    todo = [root]
    for _ in range(1000):
        while todo:
            q = todo.pop()
            if q in seen:
                continue
            try:
                os.kill(q, signal.SIGSTOP)
            except ProcessLookupError:
                continue
            seen.append(q)
            todo.extend(children(q))
        todo = [c for q in seen for c in children(q) if c not in seen]
        if not todo:
            break
    for q in reversed(seen):
        try:
            os.kill(q, signal.SIGKILL)
        except ProcessLookupError:
            pass


def parse_seeds(spec):
    """A:B, the half-open range [A, B), or A alone for [A, A+1). An empty
    or reversed range is an error, so a mistyped range cannot make a gate
    green without testing anything."""
    a, _, b = spec.partition(":")
    a = int(a)
    b = int(b) if b else a + 1
    if b <= a:
        raise ValueError(f"empty seed range {spec!r}")
    return range(a, b)


MANIFEST = os.environ.get("BENCH_MANIFEST") or os.path.join(REPO, "tests", "MANIFEST")


def manifest_record(name, path=None):
    """The fields of record [name] of tests/MANIFEST: key -> list of
    values, or None if there is no such record."""
    rec, cur = None, None
    with open(path or MANIFEST) as f:
        for line in f:
            line = line.rstrip("\n")
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            m = re.match(r"^\[([a-z0-9-]+)\]\s*$", line)
            if m:
                cur = m.group(1)
                if cur == name:
                    rec = {}
                continue
            if cur == name and ": " in line:
                k, v = line.split(": ", 1)
                rec.setdefault(k, []).append(v)
    return rec


PROBE_SRC = "int probe(int x) { return x + 1; }\n"


def probe_cut(cut, scratch):
    """Can the compiler under test compile C yet? Returns ("ready", ""),
    ("not-yet", message) for lean-cc's milestone-1 refusal of C input,
    ("intake-only", message) for its milestone-3 refusal (the frontend and
    slice check accept the program, code generation is missing), or
    ("broken", message) for anything else."""
    src = os.path.join(scratch, "probe.c")
    with open(src, "w") as f:
        f.write(PROBE_SRC)
    st, out, err = run(cut + CODE_MODEL_CC + ["-c", src, "-o", os.path.join(scratch, "probe.o")], timeout=120)
    if st == 0 and os.path.exists(os.path.join(scratch, "probe.o")):
        return "ready", ""
    msg = err.decode(errors="replace").strip()
    # A refusal is lean-cc's normal error exit (1) with its message: a
    # crash or a timeout after the message is broken, never a reason to
    # skip the compiler.
    if st == REFUSAL_EXIT and NOT_YET_C in msg:
        return "not-yet", msg
    if st == REFUSAL_EXIT and INTAKE_ONLY in msg:
        return "intake-only", msg
    return "broken", f"status {st}: {msg[:400]}"


# The slice checker: lean-cc's `-fsyntax-only`, which runs lean-c-frontend
# and the first-slice check (VerifiedCCSpec/Frontend/Slice.lean) and nothing
# else. It is the authority on slice membership; check_slice.py is only a
# lexical approximation, used when the real check is unavailable.
OUT_OF_SLICE_SRC = "double probe(double x) { return x + 1; }\n"


def slice_argv(arg=None):
    """The slice checker: --slice-check, else $SLICE_CHECK, else lean-cc."""
    spec = arg or os.environ.get("SLICE_CHECK") or LEAN_CC
    return shlex.split(spec)


def probe_slice(argv, scratch):
    """Is the real slice check available? It must accept an in-slice
    program and reject an out-of-slice one with a `[slice.*]`
    diagnostic. Returns ("ready", ""), ("unavailable", why) when the
    command does not offer the check (lean-cc before the frontend refuses
    -fsyntax-only, or is not built), or ("broken", why)."""
    good = os.path.join(scratch, "slice-good.c")
    bad = os.path.join(scratch, "slice-bad.c")
    with open(good, "w") as f:
        f.write(PROBE_SRC)
    with open(bad, "w") as f:
        f.write(OUT_OF_SLICE_SRC)
    st, _, err = run(argv + ["-fsyntax-only", good], timeout=120)
    msg = err.decode(errors="replace").strip()
    if st == LAUNCH_ERROR:
        return "unavailable", msg
    if st != 0:
        if "-fsyntax-only" in msg or NOT_YET_C in msg:
            return "unavailable", msg[:400]
        return "broken", f"in-slice probe rejected (status {st}): {msg[:400]}"
    # The same rejection rule as for every file (slice_check), plus a
    # slice diagnostic: a checker that crashes after printing one is broken.
    v, msg = slice_check(argv, bad)
    # The id of a diagnostic line, not any text: the path may hold "[slice.".
    if v != "out" or not any(i.startswith("slice.") for i in rejection_ids(msg)[0]):
        return "broken", f"out-of-slice probe not rejected with a slice diagnostic ({v}): {msg[:400]}"
    return "ready", ""


# A `file:line:col: error: ` diagnostic. The checker prints the path
# unquoted, so it may contain spaces (but the location suffix is fixed).
DIAG = re.compile(r"^.+?:\d+:\d+: error: ", re.M)


def is_rejection(st, err):
    """Exit 1 with at least one `file:line:col: error:` diagnostic: how
    the slice checker (and gcc) reject a source; anything else from a
    failing checker is a tool failure."""
    return st == 1 and bool(DIAG.search(err.decode(errors="replace") if isinstance(err, bytes) else err))


def rejection_ids(text):
    """The reason ids (`[id]` at the end of each `file:line:col: error:`
    diagnostic line) of a rejection, and whether every error line has one:
    (ids, all_tagged)."""
    ids, tagged = set(), True
    for line in text.splitlines():
        if DIAG.search(line):
            m = re.search(r"\[([a-z0-9]+\.[a-z0-9._-]+)\]\s*$", line)
            if m:
                ids.add(m.group(1))
            else:
                tagged = False
    return ids, tagged


# lean-cc's own refusals of a C input that lean-c-frontend accepted (a
# constant it folded that could hide undefined behaviour, a pointer
# converted to _Bool in a static initialiser, a folded '%'; Driver/
# Frontend.lean, frontendSlice) are `lean-cc: LOCATION: MESSAGE` lines,
# not `file:line:col: error:` diagnostics, and -fsyntax-only ends them
# with this summary line. Only these messages, in full, are subset
# refusals; the driver's other errors (a failed preprocessor probe, a
# checker that rejects the frontend's output, an internal error, and any
# other) stay checker errors. A #line name is printed raw, so it may hold
# any text, a newline included: the rules below are such that no name
# can make a checker error look like a refusal (each case is in
# harness_test.py).
# slice_check gives the driver one C input: its summary is "1 of 1".
DRIVER_REFUSED = re.compile(r"^lean-cc: 1 of 1 C inputs rejected$")
# The driver's failure messages for a C input (after `lean-cc: PATH: `),
# by their fixed start or end (Driver/Frontend.lean; harness_test.py
# checks the texts).
FAILURE_STARTS = ("internal compiler error in ", "the frontend's preprocessor probe failed: ")
FAILURE_ENDS = ("; this is a bug in lean-c-frontend", "; this is a bug in lean-cc's intake",
                " (a bug in lean-cc: this error branch is unreachable for units in the slice, "
                "docs/COMPLETENESS.md)")
# The messages, verbatim (harness_test.py checks that Driver/Frontend.lean
# prints them). Those located at the input's path, as given to lean-cc:
OVERFLOW_MSG = ("a constant expression overflows (C11 6.6p4); "
                "the frontend folded it, so it is outside the verified subset")
OVERFLOW_SYS = re.compile(
    r"a constant expression overflows \(C11 6\.6p4\)( at .*:\d+(:\d+)?)?; the frontend folded it, "
    r"so it is outside the verified subset \(checked in system headers too\)")
INCOMPLETE = re.compile(
    r"the check for overflowing constant expressions \(C11 6\.6p4\) could not be completed: "
    r"the program depends on the leniency the frontend gives system headers, and elaborated "
    r"without it, it is rejected \(.*\); outside the verified subset")
# Those located at a source position, FILE:L or FILE:L:C:
FOLDED_REM_MSG = (
    "a '%' (or '%=') that the program does not evaluate at run time is outside the verified "
    "subset: lean-cc conservatively refuses every one the frontend folds in a constant "
    "expression, rather than depend on how completely its fold checks for undefined behaviour "
    "(C17 6.5.5p6), and one in an operand that is never evaluated (as of sizeof), which is "
    "discarded")
BOOL_INIT_MSG = (
    "this token of the initialiser of an integer, structure or union object with static storage "
    "could convert a pointer to _Bool, which the frontend folds without checking its arithmetic "
    "(C17 6.5.6p8) or the overflow of its index, so it could hide undefined behaviour; outside "
    "the verified subset (a _Bool's static initialiser may have only integer and character "
    "constants and operators, another integer object's no identifier and no _Bool or typeof "
    "keyword (_Bool, C23 bool, typeof, typeof_unqual, GNU __typeof__ or __typeof) outside the "
    "operand of sizeof or an alignof, a structure or union's none of those keywords and no "
    "typedef name of _Bool)")
STRING_PRAGMA_MSG = (
    "a pragma whose text begins with a string literal is ignored by lean-c-frontend (the host "
    "gcc -E leaves one for a _Pragma operand with a u8, u or U prefix, which C17 6.10.9p1 "
    "deletes); outside the verified subset")
POSITION = re.compile(r".*:\d+(:\d+)?")
# The frontend's warnings and notes, which it prints before the driver's
# verdict on the unit.
# Located at a source position, or unlocated as the frontend relays the
# host preprocessor's (`lean-cfront: warning: <command-line>: ... [id]`);
# never an error.
NONFATAL = re.compile(r"^(.*?:\d+(:\d+)?: (warning|note): |lean-cfront: (warning|note): .*\[[a-z0-9.-]+\]$)")
# A crash of the host preprocessor (cpp := .external), which the frontend
# relays unlocated: GCC's "%s signal terminated program %s", "program %s
# got fatal signal %d", or an internal compiler error. The host failed,
# whatever source diagnostic came before it.
HOST_FAILURE = re.compile(
    r"^lean-cfront: error: [^ :]+: ([A-Za-z0-9 ]+ signal terminated program \S+|"
    r"program \S+ got fatal signal \d+|internal compiler error: .*) \[cpp\.error\]$", re.M)


def driver_failed(err, path=None):
    """Is one of lean-cc's `lean-cc: PATH: ` lines, other than a whole
    subset refusal, one of the driver's failure messages (FAILURE_STARTS,
    FAILURE_ENDS)? A diagnostic merely quoting such words is not. Then the
    run is a checker error, whatever diagnostics it quotes (a failed
    preprocessor probe's message may be a `file:line:col: error:` one)."""
    text = err.decode(errors="replace") if isinstance(err, bytes) else err
    for l in text.split("\n"):
        # The driver locates its failures at the input's path; a line
        # at any other location (a #line name may start "lean-cc: ") is
        # a diagnostic, and a whole subset refusal is no failure.
        if not l.startswith("lean-cc: ") or subset_reason(l, path):
            continue
        msg = l[len("lean-cc: "):]
        if path:
            if not msg.startswith(path + ": "):
                continue
            msg = msg[len(path) + 2:]
        if msg.startswith(FAILURE_STARTS) or msg.endswith(FAILURE_ENDS):
            return True
    return False


def subset_reason(line, path):
    """Is LINE, in full, one of lean-cc's subset refusals of the input
    PATH? `lean-cc: PATH: ` and one of the overflow messages, or
    `lean-cc: FILE:L[:C]: ` (FILE holding no ": ") and the folded-'%',
    _Bool-initialiser or string-first pragma message, to the end of the
    line."""
    if not line.startswith("lean-cc: "):
        return False
    rest = line[len("lean-cc: "):]
    if path and rest.startswith(path + ": "):
        msg = rest[len(path) + 2:]
        if (msg == OVERFLOW_MSG or OVERFLOW_SYS.fullmatch(msg)
                or INCOMPLETE.fullmatch(msg)):
            return True
    # FILE may be a #line name, but one holding ": " fails closed: every
    # other driver message starts `lean-cc: X: `, so its own text, with
    # a #line name it quotes, could otherwise pass for FILE.
    for m in (FOLDED_REM_MSG, BOOL_INIT_MSG, STRING_PRAGMA_MSG):
        loc = rest[:-len(m) - 2]
        if rest.endswith(": " + m) and ": " not in loc and POSITION.fullmatch(loc):
            return True
    return False


def is_driver_refusal(st, err, path=None):
    """Exit 1; the frontend's warnings and notes, if any; then one line, a
    subset refusal of PATH (`subset_reason`; the driver stops at a unit's
    first refusal); and last the driver's summary of rejected C inputs:
    lean-cc refused the input on purpose, not on a failure of its own or
    of a tool it runs.

    Fail closed on a #line name holding a newline: after the first
    `lean-cc: ` line only the summary may follow, so the rest of a split
    message (a checker error whose diagnostic quotes the name) is never
    taken for a warning. The lines before it are the frontend's own, and
    may quote any words."""
    text = err.decode(errors="replace") if isinstance(err, bytes) else err
    # Split on newlines only: a file name may hold \v, \f or U+2028,
    # which splitlines would treat as line breaks.
    lines = [l for l in text.split("\n") if l.strip()]
    if st != 1 or len(lines) < 2 or not DRIVER_REFUSED.match(lines[-1]):
        return False
    body = lines[:-1]
    first = next((i for i, l in enumerate(body) if l.startswith("lean-cc: ")), len(body))
    if not all(NONFATAL.match(l) for l in body[:first]):
        return False
    return first == len(body) - 1 and subset_reason(body[first], path)


def slice_check(argv, path, timeout=120, exempt=()):
    """(verdict, diagnostics) of one file under the real slice check.
    verdict is "in" (exit 0), "out" (exit 1 with at least one
    `file:line:col: error:` diagnostic: the frontend or the slice check
    rejects the source; or lean-cc's own refusal, `is_driver_refusal`),
    or "error" for anything else: a launch failure,
    a timeout, a death by signal, another status, or a failure without a
    diagnostic. A checker error is never a rejection, so it cannot
    silently remove a program from a run. A rejection whose every reason
    is in `exempt` is "in" (see below)."""
    st, _, err = run(argv + ["-fsyntax-only", path], timeout=timeout)
    msg = decode(err, 2000)
    if st == 0:
        return "in", msg
    if driver_failed(err, path) or HOST_FAILURE.search(err.decode(errors="replace")):
        return "error", msg
    if is_rejection(st, err):
        # With `exempt` (reason ids a harness tests on purpose beyond the
        # slice, such as the ABI harness's stack arguments, Bounds's
        # `bounds.params`), a rejection for exempt reasons alone is "in".
        ids, tagged = rejection_ids(err.decode(errors="replace"))
        if exempt and tagged and ids and ids <= set(exempt):
            return "in", msg
        return "out", msg
    if is_driver_refusal(st, err, path):
        return "out", msg
    return "error", f"slice checker failed (status {st}): {msg}"


# Sanitizer builds of the reference program, tried in order; every one
# that works on this host is used. ASan+UBSan catch out-of-bounds
# accesses, overflow, bad shifts and division by zero; MSan (clang only)
# catches uninitialised reads. The flags are fixed here so that results
# are comparable across hosts.
SANITIZER_CANDIDATES = [
    ("gcc-asan-ubsan", ["gcc", "-O0", "-g", "-fsanitize=address,undefined",
                        "-fno-sanitize-recover=all"]),
    ("clang-asan-ubsan", ["clang", "-O0", "-g", "-fsanitize=address,undefined",
                          "-fno-sanitize-recover=all"]),
    ("clang-msan", ["clang", "-O0", "-g", "-fsanitize=memory", "-fno-sanitize-recover=all"]),
]

# A sanitizer that reports an error exits with this status (set through
# the runtimes' options), which no generated program uses: the exit
# statuses of generated programs are 0..127, from dt_finish.
SANITIZER_EXIT = 223
SANITIZER_ENV = {
    "ASAN_OPTIONS": f"exitcode={SANITIZER_EXIT}:detect_leaks=0",
    "UBSAN_OPTIONS": f"exitcode={SANITIZER_EXIT}:halt_on_error=1:print_stacktrace=0",
    "MSAN_OPTIONS": f"exitcode={SANITIZER_EXIT}",
}

# Text that only a sanitizer runtime writes, whatever the exit status.
SANITIZER_MARKERS = ("runtime error:", "AddressSanitizer", "MemorySanitizer",
                     "UndefinedBehaviorSanitizer", "LeakSanitizer", "SUMMARY: ")

# The diagnostic each sanitizer must print for its deliberate error.
EXPECTED_REPORT = {"ubsan": "runtime error: signed integer overflow",
                   "msan": "use-of-uninitialized-value"}


def sanitizer_env():
    env = dict(os.environ)
    env.update(SANITIZER_ENV)
    return env


def sanitizer_report(status, stderr, reserved_exit=True):
    """Did a sanitizer report an error? stderr is bytes or str. Independent
    of whatever the program printed on stdout or how it exited otherwise.
    With reserved_exit (generated programs, which never exit with
    SANITIZER_EXIT), that status alone is a report; a corpus program may
    exit with any status, so for it only the runtime's own text counts."""
    s = stderr.decode(errors="replace") if isinstance(stderr, bytes) else stderr
    return (reserved_exit and status == SANITIZER_EXIT) or any(m in s for m in SANITIZER_MARKERS)


def reports_expected(name, status, stderr):
    """Did the run of a sanitizer's deliberately bad probe report exactly
    the expected error? A timeout, a launch failure, a crash or a failing
    status without the diagnostic does not count: those show only that
    the sanitizer build is unusable."""
    if status in ("timeout", LAUNCH_ERROR) or not isinstance(status, int):
        return False
    s = stderr.decode(errors="replace") if isinstance(stderr, bytes) else stderr
    want = EXPECTED_REPORT["msan" if "msan" in name else "ubsan"]
    return status == SANITIZER_EXIT and want in s


def has_ubsan(sanitizers):
    """Does the sanitizer configuration catch signed overflow?"""
    return any("ubsan" in (s[0] if isinstance(s, (tuple, list)) else s) for s in sanitizers)


def detect_sanitizers(candidates=None):
    """The sanitizer builds that compile, link and run a small program
    cleanly, and report the expected diagnostic for one with a deliberate
    error, on this host. At most one ASan+UBSan build is kept.
    $DIFFTEST_SANITIZERS (comma-separated names) restricts the candidates."""
    cands = SANITIZER_CANDIDATES if candidates is None else candidates
    only = os.environ.get("DIFFTEST_SANITIZERS")
    if only is not None:
        keep = {n.strip() for n in only.split(",") if n.strip()}
        cands = [c for c in cands if c[0] in keep]
    found = []
    env = sanitizer_env()
    with tempfile.TemporaryDirectory(prefix="dt-san-", dir=os.environ.get("TMPDIR")) as d:
        good = os.path.join(d, "good.c")
        with open(good, "w") as f:
            f.write("int g(int *p) { return *p; }\nint main(void) { int x = 3; return g(&x) - 3; }\n")
        # Each build must report its deliberate error: a signed overflow
        # (ASan+UBSan) or a branch on an uninitialised value (MSan).
        bad_ub = os.path.join(d, "bad-ub.c")
        with open(bad_ub, "w") as f:
            f.write("int v; int main(int c, char **a) { (void)a; int x = 2147483647; v = x + c; return 0; }\n")
        bad_msan = os.path.join(d, "bad-msan.c")
        with open(bad_msan, "w") as f:
            f.write("int h(int *p) { return *p; }\n"
                    "int main(int c, char **a) { (void)a; int x; if (c > 5) x = 1; return h(&x) ? 3 : 0; }\n")
        for name, argv in cands:
            if name.endswith("asan-ubsan") and any(n.endswith("asan-ubsan") for n, _ in found):
                continue
            exe = os.path.join(d, name)
            st, _, _ = run(argv + [good, "-o", exe], timeout=120)
            if st != 0:
                continue
            st, _, err = run([exe], timeout=60, env=env)
            if st != 0 or sanitizer_report(st, err):
                continue
            bad = bad_msan if "msan" in name else bad_ub
            st, _, _ = run(argv + [bad, "-o", exe + "-bad"], timeout=120)
            if st != 0:
                continue
            st, _, err = run([exe + "-bad"], timeout=60, env=env)
            if not reports_expected(name, st, err):
                continue
            found.append((name, argv))
    return found


def decode(b, limit=4000):
    s = b.decode(errors="replace") if isinstance(b, bytes) else str(b)
    return s if len(s) <= limit else s[:limit] + "\n...[truncated]"
