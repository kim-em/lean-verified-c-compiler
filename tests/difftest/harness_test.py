# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Unit tests of the differential and ABI harnesses' building blocks
(docs/TESTING.md, *Self-tests*): each test is a regression for a way the
harnesses could pass without testing anything. Run by quick.sh; prints
one PASS/FAIL line per test (or a SKIP line for a test the host cannot
run: no compiler with -ftrivial-auto-var-init, no sanitizer build) and
exits non-zero if any fails. A host-dependent test the host cannot run
may instead print PASS with "(skipped: ...)", or, under `if guard`,
nothing; an aggregate check drops its host-dependent subcases (clang's)
and still prints PASS.

Usage: python3 -I harness_test.py
"""

import contextlib
import io
import json
import os
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "abi"))
import difftest  # noqa: E402
import gen_abi  # noqa: E402
import gen_slice  # noqa: E402
import check_slice  # noqa: E402
import harness  # noqa: E402
import reduce as reducer  # noqa: E402

fails = 0
nresults = 0  # the result lines printed, for the completion trailer tests/difftest/quick.sh checks (#773)


def t(name, cond):
    global fails, nresults
    nresults += 1
    # One line: a message's later lines would be read as results.
    print(("PASS" if cond else "FAIL") + " difftest unit: " + " ".join(name.split("\n")))
    if not cond:
        fails += 1


def skip(name):
    global nresults
    nresults += 1
    print("SKIP difftest unit: " + " ".join(name.split("\n")))


def write(p, text):
    with open(p, "w") as f:
        f.write(text)
    return p


# The shell stand-ins that kill themselves set a 1-byte core limit
# first, v-del.c makes itself not dumpable, and die-by (below) checks
# the 1-byte limit it inherits from this process (harness.core_limit),
# so that no core-dump helper runs (docs/TESTING.md, *Deliberate
# crashes and the core-dump helper*).
def script(d, name, body):
    p = os.path.join(d, name)
    with open(p, "w") as f:
        f.write("#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\n" + body)
    os.chmod(p, os.stat(p).st_mode | stat.S_IEXEC)
    return p

def driver_cases():
    """Checkers that print lean-cc's driver output: (script, verdict, what).
    {P} in a line is the input's path."""
    H = harness
    P, SUM = "{P}", "lean-cc: 1 of 1 C inputs rejected"
    REM, BOOL, OVER = H.FOLDED_REM_MSG, H.BOOL_INIT_MSG, H.OVERFLOW_MSG
    OVER_SYS = ("a constant expression overflows (C11 6.6p4) at {P}:3:9; the frontend folded it, "
                "so it is outside the verified subset (checked in system headers too) [driver.overflow]")
    INCOMPLETE = ("the check for overflowing constant expressions (C11 6.6p4) could not be "
                  "completed: the program depends on the leniency the frontend gives system "
                  "headers, and elaborated without it, it is rejected (y [e]); "
                  "outside the verified subset [driver.overflow-check]")
    THR = ("<threads.h> (/usr/include/threads.h) is not supported in a C99 unit: it is the thread support "
           "library of C11 (C11 7.26), which C99 does not have; compile with -std=c11 or -std=c17 (or gnu11, gnu17)")
    PROBE = "the frontend's preprocessor probe failed: cannot run gcc [cpp.probe]"
    WARN = "warning: ignoring #pragma foo [pragma.unknown]"

    def sh(lines, status=1):
        q = lambda x: "'" + x.replace("'", "'\\''") + "'"
        out = ""
        for l in lines:
            out += "printf '%s\\n' " + '"$2"'.join(q(x) for x in l.split(P)) + " >&2\n"
        return out + f"exit {status}\n"

    cases = [
        ([f"lean-cc: {P}:2:12: {BOOL}", SUM], "out",
         "lean-cc's own refusal (a reason line, then its summary) is a rejection"),
        ([f"lean-cc: {P}:2: {REM}", SUM], "out", "a refusal at a position with no column is a rejection"),
        *[([f"lean-cc: {P}:3:25: {m}", SUM], "out", "a refusal of a GNU fold (issue #980) is a rejection")
          for m in H.GNU_FOLD_MSGS],
        ([f"lean-cc: {P}: {OVER}", SUM], "out", "an overflow refusal located by the input's path is a rejection"),
        ([f"lean-cc: {P}: {OVER_SYS}", SUM], "out", "an overflow refusal with its position is a rejection"),
        ([f"lean-cc: {P}: {INCOMPLETE}", SUM], "out", "an incomplete overflow check is a rejection"),
        ([f"lean-cc: {P}: {THR}", SUM], "out", "the refusal of <threads.h> in a C99 unit is a rejection"),
        ([f"{P}:1:2: warning: thr-warn [cpp.warning]", f"lean-cc: {P}: {THR}", SUM], "out",
         "the <threads.h> refusal after the frontend's warnings is a rejection"),
        ([f"lean-cc: {P}: {THR}; more", SUM], "error", "the <threads.h> refusal with text appended is no rejection"),
        ([f"{P}:1:1: {WARN}", f"lean-cc: {P}:2:12: {REM}", SUM], "out",
         "a subset refusal after the frontend's warnings is a rejection"),
        ([f"{P}:1:9: warning: cannot run until input is ready [pragma.message]", f"lean-cc: {P}:2:12: {REM}", SUM],
         "out", "a failure-like phrase in a warning does not stop a subset refusal"),
        ([f"lean-cc: internal compiler error.c:60:13: {REM}", SUM], "out",
         "a subset refusal at a #line name holding a driver failure's words is a rejection"),
        ([f"lean-cc: cannot run.c:42:15: {REM}", SUM], "out",
         "a subset refusal located by a #line name holding a failure-like phrase is a rejection"),
        ([f"lean-cc: {P}.inc:3:9: {REM}", SUM], "out",
         "a subset refusal in an included file whose name starts with the input's is a rejection"),
        ([f":17:1: {WARN}", f"lean-cc: {P}:2:12: {REM}", SUM], "out",
         "a warning at an empty #line name does not stop a subset refusal"),
        ([f"lean-cc: a\vb.h:3:9: {REM}", SUM], "out",
         "a subset refusal at a #line name holding a vertical tab is a rejection"),
        ([SUM], "error", "the driver's summary without a reason line is a checker error"),
        ([f"lean-cc: {P}: the frontend's checker rejects the elaborated program (x); this is a bug in lean-c-frontend", SUM],
         "error", "a refusal that names a bug is a checker error"),
        ([f"lean-cc: {P}: {PROBE}", SUM], "error", "a failed preprocessor probe is a checker error"),
        ([f"lean-cc: {P}: internal compiler error in p: x (a bug in lean-cc: ...)", SUM], "error",
         "an internal compiler error is a checker error"),
        ([f"lean-cc: {P}: rejected by lean-c-frontend", SUM], "error", "another driver error is a checker error"),
        ([f"lean-cc: {P}: x.c:1:2: error: internal compiler error [pp.error]", SUM], "out",
         "a diagnostic at a #line name 'lean-cc: PATH: x.c' quoting a failure's words is a rejection"),
        ([f"lean-cc: {P}: the frontend's checker rejects the unit without its unused header definitions (x); "
          "this is a bug in lean-cc's intake", SUM], "error", "an intake bug is a checker error"),
        ([f"lean-cc: {P}: the frontend's preprocessor probe failed: x.c:1:2: error: y [e]", SUM], "error",
         "a failed probe quoting an error diagnostic is a checker error, not a rejection"),
        ([f"lean-cc: {P}:1:1: {REM}", f"lean-cc: {P}: {PROBE}", "lean-cc: 2 of 2 C inputs rejected"], "error",
         "a subset refusal next to a tool failure is a checker error"),
        ([f"lean-cc: {P}:1:1: {REM}", "lean-cc: 1 of 2 C inputs rejected"], "error",
         "a refusal with a summary of two C inputs (another input in the checker's command) is a checker error"),
        ([f"lean-cc: {P}:1:1: {REM}", f"lean-cc: {P}:2:1: {REM}", SUM], "error",
         "two refusals of one unit (the driver stops at the first) are a checker error"),
        ([f"lean-cc: /x/outside the verified subset/a.c: {PROBE}", SUM], "error",
         "a tool failure whose path holds the subset phrase is a checker error"),
        ([f"lean-cc: {P}: the frontend's preprocessor probe failed: x: {OVER}", SUM], "error",
         "a tool failure whose text holds a refusal is a checker error"),
        ([f"lean-cc: {P}.inc:3:9: warning: x", SUM], "error", "warnings alone with the driver's summary are a checker error"),
        ([f"lean-cc: {P}: {REM}.h:1:2: the frontend's checker rejects the elaborated program (x); this is a bug in lean-c-frontend", SUM],
         "error", "a located checker failure whose #line name reads like a refusal is a checker error"),
        ([f"lean-cc: odd:1:2: name.h:42:15: {REM}", SUM], "error",
         "a refusal at a #line name holding ': ' fails closed"),
        ([f"lean-cc: {P}:12:24: generated.c:3:9: {REM}", SUM], "error",
         "a refusal at a #line name PATH:L:C: x fails closed"),
        ([f"lean-cc: generated.h:1:9: {WARN}", f"lean-cc: {P}:2:12: {REM}", SUM], "error",
         "a warning at a #line name starting lean-cc: fails closed"),
        # Codex round 10: a driver failure whose input path looks like a
        # warning's location, before a refusal.
        ([f"lean-cc: /x/a.c:1:2: warning: y/b.c: {PROBE}", f"lean-cc: {P}:1:1: {REM}", SUM], "error",
         "a preprocessor-probe failure whose path holds a warning's form is a checker error"),
        ([f"{P}:1:9: warning: internal compiler error example [pragma.message]", f"lean-cc: {P}:2:12: {REM}", SUM],
         "out", "a frontend warning quoting a driver failure's words does not stop a subset refusal"),
        ([f"{P}:1:9: warning: this is a bug in x [pragma.message]", f"lean-cc: {P}: rejected by lean-c-frontend", SUM],
         "error", "a warning quoting a failure's words before a driver error is still a checker error"),
        # A raw newline in a #line name that a checker error quotes: the
        # rest of the message reads as a warning, after a refusal.
        ([f"lean-cc: {P}: {OVER}", "w.c:1:2: warning: v:3:4: z", SUM], "error",
         "a warning after the driver's refusal (a #line name split by a newline) is a checker error"),
        ([f"lean-cc: {P}: cannot read q:1:2: {REM}", SUM], "error",
         "a driver error quoting a #line name that ends in a refusal is a checker error"),
        # Codex round 10: a #line name "PATH: <an overflow stem>" before a
        # folded-'%' refusal.
        ([f"lean-cc: {P}: a constant expression overflows (C11 6.6p4):1:2: {REM}", SUM], "error",
         "a #line name starting with the input's path and an overflow stem fails closed"),
        ([f"lean-cc: {P}:2:12: {REM}", SUM], "error", None),  # exit 2, below
    ]
    out = []
    for lines, want, what in cases:
        if what is None:
            out.append((sh(lines, 2), "error", "a subset refusal with another exit status is a checker error"))
        else:
            out.append((sh(lines), want, what))
    return out



def raises(f):
    try:
        f()
    except ValueError:
        return True
    return False


def raises_with(f, msg):
    """`f` raises a ValueError whose message is `msg`."""
    try:
        f()
    except ValueError as e:
        return str(e) == msg
    return False


def main():
    d = tempfile.mkdtemp(prefix="harness-test-", dir=os.environ.get("TMPDIR"))
    try:
        run(d)
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)
    print(f"difftest unit: {nresults} results")  # the run finished (#773)
    return 1 if fails else 0


def run(d):
    # --- Seed ranges: an empty or reversed range is an error.
    t("an empty seed range (2:2) is rejected", raises(lambda: harness.parse_seeds("2:2")))
    t("a reversed seed range (5:2) is rejected", raises(lambda: harness.parse_seeds("5:2")))
    t("seed range 3:5 is [3, 5)", list(harness.parse_seeds("3:5")) == [3, 4])

    # --- Launch failures are not exit statuses.
    st, _, err = harness.run([os.path.join(d, "no-such-program")])
    t("a program that cannot be started has status launch-error, not an exit status",
      st == harness.LAUNCH_ERROR and err)

    # --- A program run by the harness that dies by a signal that dumps core
    #     still reports that signal, with and without stack, and ran with
    #     the 1-byte core limit (no core-dump helper; docs/TESTING.md,
    #     *Deliberate crashes and the core-dump helper*).
    die = script(d, "die-by", 'exec python3 -I -c "import os, resource, signal, sys\n'
                 's = getattr(signal, sys.argv[1]); signal.signal(s, signal.SIG_DFL)\n'
                 'signal.pthread_sigmask(signal.SIG_UNBLOCK, [s])\n'
                 'print(*resource.getrlimit(resource.RLIMIT_CORE)); sys.stdout.flush()\n'
                 'os.kill(os.getpid(), s)" "$1"\n')
    for sig_ in ("SIGSEGV", "SIGABRT", "SIGILL"):
        for stack_ in (False, True):
            st, out, _ = harness.run([die, sig_], timeout=120, stack=stack_)
            t(f"a harness-run program killed by {sig_}{' (stack)' if stack_ else ''} reports it,"
              f" and ran with a 1-byte core limit", st == -getattr(signal, sig_) and out == b"1 1\n")
    # The limit is set by importing harness: a fresh process, started with
    # core limit (0, 1) whatever this one's is, has (1, 1) once harness is
    # imported, before it runs anything.
    imp = subprocess.run([sys.executable, "-I", "-c",
                          "import resource, sys\nresource.setrlimit(resource.RLIMIT_CORE, (0, 1))\n"
                          "sys.path.insert(0, sys.argv[1])\nimport harness\n"
                          "print(*resource.getrlimit(resource.RLIMIT_CORE))",
                          os.path.dirname(os.path.abspath(harness.__file__))],
                         stdout=subprocess.PIPE, timeout=120)
    t("importing harness sets the process's core limit to 1 byte, soft and hard",
      imp.returncode == 0 and imp.stdout == b"1 1\n")

    # --- The compiler-under-test probe: the two known refusals, and anything else.
    ms = script(d, "m1-cc", f'echo "lean-cc: x.c: {harness.NOT_YET_C}; milestone 1" >&2\nexit 1\n')
    m3 = script(d, "m3-cc", 'echo "lean-cc: x.c: in the first slice, but code generation for C is not '
                'implemented yet (use -fsyntax-only to check only)" >&2\nexit 1\n')
    br = script(d, "broken-cc", 'echo "lean-cc: internal error" >&2\nexit 1\n')
    t("probe: lean-cc's milestone-1 refusal is not-yet", harness.probe_cut([ms], d)[0] == "not-yet")
    t("probe: lean-cc's milestone-3 intake-only refusal is intake-only", harness.probe_cut([m3], d)[0] == "intake-only")
    t("probe: any other failure is broken", harness.probe_cut([br], d)[0] == "broken")
    t("probe: gcc is ready", harness.probe_cut(["gcc"], d)[0] == "ready")

    # --- The slice-check probe.
    unsup = script(d, "unsup", "echo \"lean-cc: unsupported option '-fsyntax-only'\" >&2\nexit 1\n")
    t("slice probe: a lean-cc without -fsyntax-only is unavailable", harness.probe_slice([unsup], d)[0] == "unavailable")
    t("slice probe: a checker that accepts everything is broken", harness.probe_slice(["true"], d)[0] == "broken")
    t("slice probe: a missing checker is unavailable",
      harness.probe_slice([os.path.join(d, "missing")], d)[0] == "unavailable")
    # The ids' spelling: another prefix (the old slice1.* included) is broken.
    for idp, want in (("slice", "ready"), ("slice1", "broken"), ("slicex", "broken")):
        sp = script(d, "spell-" + idp, 'case "$2" in *slice-bad.c) echo "$2:1:1: error: a double [' + idp
                    + '.type]" >&2; echo "lean-cc: $2: outside the slice (1 reason above)" >&2; exit 1 ;; esac\nexit 0\n')
        t(f"slice probe: a checker rejecting with [{idp}.type] is {want}", harness.probe_slice([sp], d)[0] == want)
    # "[slice." in the path, not in the id, is no slice diagnostic.
    sp = script(d, "spell-path", 'case "$2" in *slice-bad.c) echo "/x/[slice.path]/bad.c:1:1: error: a double '
                '[slice1.type]" >&2; echo "lean-cc: $2: outside the slice (1 reason above)" >&2; exit 1 ;; esac\nexit 0\n')
    t("slice probe: [slice. in the path with an old id ([slice1.type]) is broken", harness.probe_slice([sp], d)[0] == "broken")

    # --- Sanitizer reports.
    diag = b"x.c:1:5: runtime error: signed integer overflow: 2147483647 + 1 cannot be represented in type 'int'\n"
    t("sanitizer report: a diagnostic counts whatever the exit status", harness.sanitizer_report(1, diag))
    t("sanitizer report: the sanitizers' exit status counts", harness.sanitizer_report(harness.SANITIZER_EXIT, b""))
    t("sanitizer report: a clean run is not one", not harness.sanitizer_report(1, b""))
    t("sanitizer probe: the expected diagnostic is detection",
      harness.reports_expected("gcc-asan-ubsan", harness.SANITIZER_EXIT, diag))
    for st, err, what in (("timeout", b"", "a timeout"), (harness.LAUNCH_ERROR, b"", "a launch failure"),
                          (-11, b"", "a crash without diagnostic"), (-4, b"", "a trap without diagnostic"),
                          (1, b"", "a failing status without diagnostic"),
                          (harness.SANITIZER_EXIT, b"==1==ERROR: AddressSanitizer: SEGV\n", "a different report")):
        t(f"sanitizer probe: {what} is not detection", not harness.reports_expected("gcc-asan-ubsan", st, err))
    t("sanitizer probe: MSan must report use-of-uninitialized-value",
      not harness.reports_expected("clang-msan", harness.SANITIZER_EXIT, diag))
    # A trapping "sanitizer" (no runtime, no diagnostic) used to be kept,
    # because its deliberately bad program fails.
    trap = [("trap-asan-ubsan", ["gcc", "-O0", "-fsanitize=signed-integer-overflow",
                                 "-fsanitize-undefined-trap-on-error"])]
    # Without $DIFFTEST_SANITIZERS (nightly.yml's long job sets it), which would drop
    # the synthetic candidate before its probe.
    saved = os.environ.pop("DIFFTEST_SANITIZERS", None)
    try:
        t("detect_sanitizers rejects a build that traps without a diagnostic", harness.detect_sanitizers(trap) == [])
    finally:
        if saved is not None:
            os.environ["DIFFTEST_SANITIZERS"] = saved
    t("has_ubsan: an MSan-only configuration has no UBSan",
      not harness.has_ubsan([("clang-msan", [])]) and harness.has_ubsan([("clang-asan-ubsan", [])]))

    # --- Interpreter replies.
    V = difftest.validate_verdict
    t("verdict: unique with exit and stdout is valid", V({"status": "unique", "exit": 0, "stdout": "1\n"}) is None)
    t("verdict: set with outcomes is valid", V({"status": "set", "outcomes": [{"exit": 1, "stdout": ""}]}) is None)
    for v, what in (({"status": "set"}, "set without outcomes"), ({"status": "set", "outcomes": []}, "empty set"),
                    ({"status": "unique", "exit": "0", "stdout": ""}, "unique with a string exit"),
                    ({"status": "unique", "exit": True, "stdout": ""}, "unique with a boolean exit"),
                    ({"status": "unique", "exit": 0}, "unique without stdout"),
                    ({"status": "fine"}, "an unknown status"), ([1], "not an object")):
        t(f"verdict: {what} is malformed", V(v) is not None)
    bad_exit = script(d, "interp-bad-exit", 'echo \'{"status": "unique", "exit": 0, "stdout": ""}\'\nexit 1\n')
    t("verdict: a reply from an interpreter that then fails is an error",
      difftest.interp_verdict(bad_exit, [], d, 5)["status"] == "error")

    # --- A program that cannot be started fails the test, never agrees.
    src = os.path.join(d, "prog.c")
    with open(src, "w") as f:
        f.write(gen_slice.generate(1, size="small"))
    cfg = difftest.Config(["gcc"], gen_slice.parse_features(""), "small", 10, [], None, d, deliver=False)
    saved = difftest.observe
    difftest.observe = lambda exe, timeout, env=None, merge=False: {"status": harness.LAUNCH_ERROR, "stdout": b"",
                                                       "stderr": b"Permission denied"}
    try:
        c = difftest.classify(src, cfg, os.path.join(d, "w-launch"))["class"]
    finally:
        difftest.observe = saved
    t("classify: executables that cannot be started are launch-fail, not agree", c == "launch-fail")
    t("classify: the same program, run normally, agrees",
      difftest.classify(src, cfg, os.path.join(d, "w-ok"))["class"] == "agree")
    # The delivery the non-PIE link guard refuses: a refusal, kept with its
    # status and code in the exported result, not cut-deliver-fail; a
    # refusal that leaves an executable behind, or another delivery
    # failure, is cut-deliver-fail.
    nopie_line = ("lean-cc: prog.c:2:3: the address of 'f', a function with external linkage no lean-cc C unit of the "
                  "link defines, taken by a unit linked into a non-PIE executable (-no-pie), is outside the verified "
                  "subset (x) [driver.fn-addr-nopie]")
    def deliver_cut(name, body):
        return script(d, name, 'case " $* " in *" -c "*) exec gcc "$@";; esac\n'
                      'o=; prev=; for a in "$@"; do [ "$prev" = -o ] && o=$a; prev=$a; done\n' + body)
    cfg_d = {n: difftest.Config([deliver_cut("cut-deliver-" + n, b)], gen_slice.parse_features(""), "small", 10, [], None, d)
             for n, b in (("refused", "echo " + shlex.quote(nopie_line) + " >&2; exit 1\n"),
                          ("refused-left", ': > "$o" && [ -e "$o" ] || exit 7\necho ' + shlex.quote(nopie_line)
                           + " >&2; exit 1\n"),
                          ("failed", "echo 'lean-cc: x: something else' >&2; exit 1\n"))}
    r_d = {n: difftest.classify(src, c_, os.path.join(d, "w-deliver-" + n)) for n, c_ in cfg_d.items()}
    t("classify: a delivery the non-PIE link guard refuses is a refusal, kept in the export; one that leaves an "
      "executable, or another delivery failure, is cut-deliver-fail",
      r_d["refused"]["class"] == "agree" and r_d["refused"]["cut_deliver_refused"]["status"] == 1
      and difftest.redact({"corpus": "c", **r_d["refused"]})["deliver_refused"] == "driver.fn-addr-nopie"
      and difftest.redact({"corpus": "c", **r_d["refused"]})["statuses"].get("cut_deliver_refused") == 1
      and difftest.selected_entry(difftest.redact({"corpus": "c", **r_d["refused"]}))["deliver_refused"]
      == "driver.fn-addr-nopie"
      and "deliver_refused" not in difftest.selected_entry(difftest.redact({"corpus": "c", **r_d["failed"]}))
      and r_d["refused-left"]["class"] == "cut-deliver-fail" and r_d["refused-left"]["cut_deliver"]["status"] == 1
      and os.path.exists(os.path.join(d, "w-deliver-refused-left", "cut-delivered"))
      and r_d["failed"]["class"] == "cut-deliver-fail")
    split_ = nopie_line.replace("lean-cc: prog.c:2:3: ", "lean-cc: gen\npart.c:2:3: ", 1)
    panic_name = nopie_line.replace("lean-cc: prog.c:2:3: ", "lean-cc: gen\nPANIC: part.c:2:3: ", 1)
    t("deliver_refusal: a refusal whose location holds a newline (a crash-like one too) is one record; a crash "
      "before or after it is not a refusal",
      difftest.deliver_refusal(1, split_.encode()) and difftest.deliver_refusal(1, panic_name.encode())
      and not difftest.deliver_refusal(0, nopie_line.encode())
      and not difftest.deliver_refusal(1, (nopie_line + "\nPANIC at X.y X:1:2: z").encode())
      and not difftest.deliver_refusal(1, ("PANIC at X.y X:1:2: z\n" + nopie_line).encode()))

    # --- The refusal texts the harness matches are lean-cc's.
    fe = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "Driver", "Frontend.lean")).read()
    t("slice check: the incomplete-overflow refusal is matched by the refusal rule",
      harness.subset_reason("lean-cc: a.c: the check for overflowing constant expressions (C11 6.6p4) could "
                            "not be completed: the program depends on the leniency the frontend gives system "
                            "headers, and elaborated without it, it is rejected (a.c:1:2: error: y [e]); outside "
                            "the verified subset [driver.overflow-check]", "a.c"))
    t("slice check: the driver's failure texts are Driver/Frontend.lean's",
      all(m in fe for m in harness.FAILURE_STARTS + harness.FAILURE_ENDS))
    # The driver's refusals are Driver.subsetRefusal's (Driver/Refusal.lean):
    # `lean-cc: LOC: BEFORE` the phrase `AFTER [driver.CODE]`, its BEFORE
    # and AFTER literals at the call site.
    drv = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "Driver")
    refusal_src = open(os.path.join(drv, "Refusal.lean")).read()
    phrase = "outside the verified subset"

    def renders(msg):
        """Whether a call of subsetRefusal in Frontend.lean prints MSG (or,
        for a MSG that starts inside its BEFORE, ends so)."""
        b, rest = msg.split(phrase, 1)
        a, code = rest.rsplit(" [driver.", 1)
        ctor = re.sub(r"-([a-z])", lambda m: m.group(1).upper(), code[:-1])

        def esc(x):
            return x.replace("\\", "\\\\").replace('"', '\\"')
        return (f'  | .{ctor} => "{code[:-1]}"' in refusal_src and re.search(
            r"subsetRefusal \." + ctor + r" (?:\([^)]*\)|\S+) (?:s!)?\"[^\n]*?" + re.escape(esc(b)) + r'" (?:s!)?"' + re.escape(esc(a))
            + r'"\)?$', fe, re.M) is not None)
    t("slice check: the refusal texts are Driver/Frontend.lean's",
      'lean-cc: {loc}: {before}outside the verified subset{after} [driver.{code.name}]' in refusal_src
      and all(renders(m) for m in (harness.OVERFLOW_MSG, harness.FOLDED_REM_MSG, harness.BOOL_INIT_MSG,
                                   *harness.GNU_FOLD_MSGS,
                                   "; the frontend folded it, so it is outside the verified subset (checked in system "
                                   "headers too) [driver.overflow]",
                                   "); outside the verified subset [driver.overflow-check]"))
      and "the check for overflowing constant expressions (C11 6.6p4) could not be completed: "
      "the program depends on the leniency the frontend gives system headers, and elaborated "
      "without it, it is rejected (" in fe)
    t("slice check: renders tells a wrong code or text from the driver's",
      not renders(harness.OVERFLOW_MSG.replace("[driver.overflow]", "[driver.folded-rem]"))
      and not renders(harness.FOLDED_REM_MSG.replace("discarded", "dropped")))

    # --- The slice checker's own failures are never rejections.
    good = os.path.join(d, "slice-in.c")
    with open(good, "w") as f:
        f.write("int f(int x) { return x; }\n")
    for body, want, what in (
            ("exit 0\n", "in", "exit 0 is in the slice"),
            ('echo "$2:1:1: error: outside the slice [slice.type]" >&2\nexit 1\n', "out",
             "exit 1 with a diagnostic is a rejection"),
            ("prlimit --pid $$ --core=1:1\nkill -SEGV $$\n", "error", "a death by signal is a checker error"),
            ("exit 1\n", "error", "exit 1 without a diagnostic is a checker error"),
            *driver_cases(),
            ('echo "$2:1:1: error: x" >&2\nexit 2\n', "error", "another exit status is a checker error"),
            ("sleep 30\n", "error", "a timeout is a checker error")):
        chk = script(d, f"chk-{want}-{len(body)}-{abs(hash(what))}", body)
        t(f"slice check: {what}", harness.slice_check([chk], good, timeout=3)[0] == want)
    THR = ("<threads.h> (/usr/include/threads.h) is not supported in a C99 unit: it is the thread support "
           "library of C11 (C11 7.26), which C99 does not have; compile with -std=c11 or -std=c17 (or gnu11, gnu17)")
    THR2 = THR.replace("/usr/include/threads.h", "/opt/a\u2028b/threads.h")
    chk = script(d, "chk-exempt-thr", 'printf \'%s\\n\' "$2:2:2: error: #error after_read [cpp.error]" >&2\n'
                 f'printf \'%s\\n\' "lean-cc: $2: {THR2}" >&2\n'
                 'printf \'%s\\n\' "lean-cc: 1 of 1 C inputs rejected" >&2\nexit 1\n')
    t("slice check: an exempt diagnostic does not hide the <threads.h> refusal",
      harness.slice_check([chk], good, exempt=("cpp.error",))[0] == "out")
    chk = script(d, "chk-exempt-only", 'printf \'%s\\n\' "$2:2:2: error: #error after_read [cpp.error]" >&2\n'
                 'printf \'%s\\n\' "lean-cc: $2: rejected by lean-c-frontend" >&2\n'
                 'printf \'%s\\n\' "lean-cc: 1 of 1 C inputs rejected" >&2\nexit 1\n')
    t("slice check: the exempt diagnostic alone is in (the control)",
      harness.slice_check([chk], good, exempt=("cpp.error",))[0] == "in")
    t("slice check: a checker that cannot be started is a checker error",
      harness.slice_check([os.path.join(d, "missing")], good)[0] == "error")
    # The check runs in the compiles' code model (harness.CODE_MODEL_CC),
    # not the checker's default: a checker that defaults to PIE, and
    # rejects only under -fno-pie, rejects.
    chk = script(d, "chk-pie-default", 'for a; do [ "$a" = -fno-pie ] && { echo "$2:1:1: error: non-PIE only '
                 '[slice.type]" >&2; exit 1; }; done\nexit 0\n')
    t("slice check: the check is in the compiles' code model, not a PIE-default checker's",
      harness.CODE_MODEL_CC == ["-fno-pie"] and harness.slice_check([chk], good)[0] == "out"
      and harness.slice_check([chk], good, model=[])[0] == "in"
      and harness.probe_slice([chk], d)[0] == "broken")

    # --- Interpreter outcomes: normal exit statuses and exact bytes.
    t("verdict: a negative exit (a death by signal) is malformed",
      V({"status": "set", "outcomes": [{"exit": 0, "stdout": ""}, {"exit": -11, "stdout": ""}]}) is not None)
    t("verdict: an exit above 255 is malformed", V({"status": "unique", "exit": 256, "stdout": ""}) is not None)
    perm = difftest.permitted_fn({"status": "unique", "exit": 0, "stdout": "\udcff"}, None)
    t("interpreter stdout is compared as exact bytes (0xff permitted, 0xfe not)",
      perm({"status": 0, "stdout": b"\xff"}) and not perm({"status": 0, "stdout": b"\xfe"}))
    perm = difftest.permitted_fn({"status": "set", "outcomes": [{"exit": 0, "stdout": ""}]}, None)
    t("a crash is never a permitted observation", not perm({"status": -11, "stdout": b""}))

    # --- The c-testsuite oracle: exit 0, stdout and stderr in one stream.
    cfgc = difftest.Config(["gcc"], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    for name, src_text, oracle, want, what in (
            ("ret7", "int main(void) { return 7; }\n", {"expected": b"", "merge": True, "exit0": True}, "invalid",
             "a reference exiting 7 fails the suite's exit-0 oracle"),
            ("err", "int write(int fd, int *b, int n);\nint s[1] = {10};\n"
             "int main(void) { write(2, s, 1); return 0; }\n", {"expected": b"\n", "merge": True, "exit0": True},
             "agree", "output on stderr is part of the suite's expected output"),
            ("nomain", "int missing(int x);\nint main(void) { return missing(1); }\n", None, "invalid",
             "a program whose main calls an undefined function is a link failure, not compile-only"),
            ("lib", "int twice(int x) { return x + x; }\n", None, "compile-only",
             "a file that defines no main is compile-only")):
        p = os.path.join(d, name + ".c")
        with open(p, "w") as f:
            f.write(src_text)
        t("corpus: " + what, difftest.classify(p, cfgc, os.path.join(d, "w-" + name), oracle=oracle)["class"] == want)

    # A reference object whose symbols readelf cannot read: the external
    # definitions cannot be compared, which is a failure, never a skip; a
    # refusal of the compiler under test is then no result either, but its
    # crash still fails it. The reference's symbols are read once: a read
    # that would fail the second time changes nothing.
    p = os.path.join(d, "lib.c")
    real_defs = difftest.global_defs
    ref_reads = []

    def noref(obj):
        return (None, "readelf failed (status 1): STAND-IN") if os.path.basename(obj) == "ref.o" else real_defs(obj)

    def flaky(obj):
        if os.path.basename(obj) != "ref.o":
            return real_defs(obj)
        ref_reads.append(obj)
        return real_defs(obj) if len(ref_reads) == 1 else (None, "readelf failed (status 1): STAND-IN")

    refuse = script(d, "cut-refuses", f"echo 'x.c:1:1: error: no [slice.x]' >&2; exit {harness.REFUSAL_EXIT}\n")
    crash = script(d, "cut-crashes", "exit 134\n")
    # Crashes and tool failures reported with exit 1, each after a located
    # error (so that only the crash tells them from a refusal): gcc's
    # internal compiler error, lean-cc's report of a crashed assembler, an
    # uncaught exception, and an internal compiler error after 5000 bytes
    # of diagnostics (past what the record keeps); and a compiler that
    # cannot be started.
    err1 = "echo 'x.c:1:1: error: no [slice.x]' >&2; "
    ice1 = script(d, "cut-ice-exit1", err1 + "echo 'x.c:1:1: internal compiler error: in expand_expr, at expr.cc:1' >&2; exit 1\n")
    sig1 = script(d, "cut-sig-exit1", err1 + "echo 'gcc: fatal error: Killed signal terminated program cc1' >&2; exit 1\n")
    as1 = script(d, "cut-as-exit1", err1 + "echo \"lean-cc: 'as' failed with exit status 139\" >&2; exit 1\n")
    unc1 = script(d, "cut-uncaught-exit1", err1 + "echo 'uncaught exception: index out of bounds' >&2; exit 1\n")
    late1 = script(d, "cut-late-ice", "i=0; while [ $i -lt 100 ]; do echo 'x.c:1:1: error: no, padding the "
                   "diagnostics past four thousand bytes [slice.x]' >&2; i=$((i + 1)); done; "
                   "echo 'x.c:1:1: internal compiler error: in expand_expr, at expr.cc:1' >&2; exit 1\n")
    # The same in other tools' real formats (as bash, gcc and clang print
    # them): bash's padded reports of a child killed by SIGSEGV, SIGILL and
    # SIGFPE, and its bare report of one killed by SIGTERM; clang's report
    # of a crashed frontend; a bare internal compiler error; gcc's
    # "confused by earlier errors" notice; and the frontend's unlocated
    # preprocessor failure.
    real_crashes = {
        "bash-segv": "bash: line 1:     4 Segmentation fault      (core dumped) sh -c 'kill -SEGV $$'",
        "bash-ill": "bash: line 1: 707273 Illegal instruction     (core dumped) sh -c 'kill -ILL $$'",
        "bash-fpe": "bash: line 1: 715881 Floating point exception(core dumped) sh -c 'kill -FPE $$'",
        "bash-term": "Terminated",
        "clang-signal": "clang: error: clang frontend command failed due to signal (use -v to see invocation)",
        "bare-ice": "internal compiler error: Segmentation fault",
        "confused": "x.c:3:1: confused by earlier errors, bailing out",
        "cfront-unlocated": "lean-cfront: error: the preprocessor's output exceeds its limit [cpp.output-limit]",
        "bash-space": "compiler wrapper.sh: line 1:  1234 Segmentation fault      (core dumped) cc1 x.c",
        "bash-hup": "bash: line 1: 1503907 Hangup                  sh -c 'kill -HUP $$'",
        "bash-alrm": "bash: line 1: 1503945 Alarm clock             sh -c 'kill -ALRM $$'",
        "bash-usr1": "bash: line 1: 1503978 User defined signal 1   sh -c 'kill -USR1 $$'",
        "bash-xcpu": "bash: line 1: 1504001 CPU time limit exceeded (core dumped) sh -c 'kill -XCPU $$'",
        "bash-quit": "bash: line 1: 1504002 Quit                    (core dumped) sh -c 'kill -QUIT $$'",
        # (At presumed file names, and a shell script's name, with colons.)
        "colon-ice": "Generated: parser.c:9:1: internal compiler error: in expand_expr, at expr.cc:1",
        "colon-limit": "Generated: parser.c:9:1: error: the preprocessed text exceeds 100 bytes [cpp.output-limit]",
        "colon-bash": "tools:v2/cc-wrapper: line 12:  4321 Segmentation fault      (core dumped) cc1 x.c",
        "numeric-ice": "grammar.y:91: generated.c:1:9: internal compiler error: in expand_expr, at expr.cc:1",
        "bash-io": "bash: line 1: 1504003 I/O possible            sh -c 'kill -IO $$'",
        "bash-rt": "bash: line 1: 1504004 Real-time signal 0      sh -c 'kill -RTMIN $$'",
        "located-limit": "x.c:3:1: error: macro expansion produced more than 20 tokens [cpp.expansion-limit]",
        # (The frontend's located internal error and nesting limit; its
        # unlocated failure and an uncaught exception, each quoting a
        # located error; and GNU as's fatal error.)
        "located-internal": "lib.c:3:7: error: internal error: a flexible array member that is not last "
                            "[internal.flexible-array]",
        "located-nesting": "x.c:2:1: error: expression too deeply nested (the limit is 256 levels) "
                           "[parse.too-deeply-nested]",
        "cfront-quoted": "lean-cfront: error: the external preprocessor failed: x.c:10:4: error: oops [cpp.failed]",
        "uncaught-located": "uncaught exception: frontend.c:14:7: error: cannot read input",
        "as-fatal": "/tmp/ccA1b2.s: Fatal error: can't write 24 bytes to section .text of x.o: "
                    "'No space left on device'"}
    real_crash_cuts = {n: script(d, "cut-" + n, err1 + "printf '%s\\n' " + shlex.quote(l) + " >&2; exit 1\n")
                       for n, l in real_crashes.items()}
    # Refusals, not crashes: lean-cc's subset refusal as `-c` prints it
    # (no summary line), a located rejection in a file whose path holds a
    # crash word, one whose presumed file name (#line) starts with a
    # signal's name, and gcc's own rejection without a column (as
    # -fno-show-column prints it).
    fold1 = script(d, "cut-folded-rem", 'src=; prev=; for a in "$@"; do [ "$prev" = -c ] && src=$a; prev=$a; done; '
                   'printf \'lean-cc: %s:1:9: %s\\n\' "$src" ' + shlex.quote(harness.FOLDED_REM_MSG) + ' >&2; exit 1\n')
    panicpath = script(d, "cut-panic-path", "echo '/tmp/PANIC/lib.c:1:1: error: uncaught exception: no [slice.x]' >&2; "
                       "exit 1\n")
    abortpath = script(d, "cut-aborted-path", "echo 'Aborted transaction.c:1:9: error: expected expression' >&2; "
                       "exit 1\n")
    bad_c = os.path.join(d, "nocol-bad.c")
    with open(bad_c, "w") as f:
        f.write("int f(void) { return 1 }\n")
    # (gcc's fixtures run in the C locale, with gcc's default palette, so
    # that their own output is as the checks below read it.)
    gcc_env = "exec env LC_ALL=C GCC_COLORS='error=01;31:warning=01;35:note=01;36:caret=01;32:locus=01:quote=01' "
    nocol = script(d, "cut-gcc-nocol", gcc_env + "gcc -fno-show-column -c " + shlex.quote(bad_c) + " -o /dev/null\n")
    # More of gcc's own rejections, real: a missing header (a located
    # fatal error), a colored diagnostic (-fdiagnostics-color=always), an
    # #error whose text quotes an internal compiler error, a syntax error
    # whose source excerpt quotes one, an #error quoting a frontend
    # failure code, and diagnostics whose presumed file names (#line)
    # start like a Lean panic and a shell's report.
    src_of = {"missing-header": '#include "no-such-header-766.h"\nint f(void) { return 1; }\n',
              "ice-in-error": "#error known diagnostic sample.c:12: internal compiler error: example\n",
              "ice-in-excerpt": 'const char *s = "a.c:3: internal compiler error: x" x;\n',
              "error-code": "#error recovered [cpp.failed]\n",
              "panic-name": '#line 1 "PANIC: syntax.c"\nint x = ;\n',
              "shell-name": '#line 1 "script: line 4: Killed helpers.c"\nint x = ;\n',
              "numeric-name": '#line 1 "grammar.y:91: generated.c"\nint x = ;\n',
              "bar-name": '#line 1 "|generated.c"\nint x = ;\n'}
    gcc_rej = {}
    for n, text in src_of.items():
        with open(os.path.join(d, n + ".c"), "w") as f:
            f.write(text)
        gcc_rej[n] = script(d, "cut-gcc-" + n, gcc_env + "gcc -c " + shlex.quote(os.path.join(d, n + ".c"))
                            + " -o /dev/null\n")
    gcc_rej["color"] = script(d, "cut-gcc-color", gcc_env + "gcc -fdiagnostics-color=always -c " + shlex.quote(bad_c)
                              + " -o /dev/null\n")
    # clang's excerpt, which quotes the line as it is: a label named PANIC
    # at the start of a line (unused, an error under -Werror).
    clang_c = os.path.join(d, "clang-label.c")
    with open(clang_c, "w") as f:
        f.write("int f(void) {\nPANIC: return 1;\n}\n")
    with open(os.path.join(d, "error-digraph.c"), "w") as f:
        f.write("%:error recovered [cpp.failed]\n")
    if shutil.which("clang"):
        # (And the digraph spelling, without excerpts.)
        gcc_rej["clang-digraph"] = script(d, "cut-clang-digraph", "exec env LC_ALL=C clang -fno-caret-diagnostics -c "
                                          + shlex.quote(os.path.join(d, "error-digraph.c")) + " -o /dev/null\n")
        # (And clang's #error, which it gives as the directive's tokens.)
        gcc_rej["clang-error-code"] = script(d, "cut-clang-error-code", "exec env LC_ALL=C clang -c "
                                             + shlex.quote(os.path.join(d, "error-code.c")) + " -o /dev/null\n")
        gcc_rej["clang-excerpt"] = script(d, "cut-clang-excerpt", "exec env LC_ALL=C clang -Werror=unused-label -c "
                                          + shlex.quote(clang_c) + " -o /dev/null\n")
    # clang 15's excerpt, with no line-number gutter (whatever the clang
    # installed here prints): the label's line as it is, then a caret.
    clang15 = script(d, "cut-clang15-excerpt", "printf '%s\\n' " + shlex.quote(clang_c + ":2:1: error: unused label "
                     "'PANIC' [-Werror,-Wunused-label]") + " 'PANIC: return 1;' '^~~~~~' '1 error generated.' >&2; "
                     "exit 1\n")
    # clang 15's report of that #error, as it prints it.
    clang15e = script(d, "cut-clang15-error-code", "printf '%s\\n' " + shlex.quote(os.path.join(d, "error-code.c")
                      + ":1:2: error: recovered [cpp.failed]") + " '#error recovered [cpp.failed]' ' ^' "
                      "'1 error generated.' >&2; exit 1\n")
    # The same without an excerpt (-fno-caret-diagnostics).
    clang15n = script(d, "cut-clang15-noexcerpt", "printf '%s\\n' " + shlex.quote(os.path.join(d, "error-code.c")
                      + ":1:2: error: recovered [cpp.failed]") + " '1 error generated.' >&2; exit 1\n")
    # The frontend's refusal of an explicit hidden visibility on a C
    # library name; and a refusal after lean-cc -v's banner and steps.
    fehidden = script(d, "cut-fe-hidden", 'src=; prev=; for a in "$@"; do [ "$prev" = -c ] && src=$a; prev=$a; done; '
                      "printf 'lean-cc: %s: %smemset is outside the verified subset%s [driver.hidden-library]\\n' "
                      '"$src" ' + shlex.quote(difftest.FE_HIDDEN_BEFORE) + " "
                      + shlex.quote(difftest.FE_HIDDEN_AFTER.replace("%", "%%")) + " >&2; exit 1\n")
    verbose = script(d, "cut-verbose-refusal", 'src=; prev=; for a in "$@"; do [ "$prev" = -c ] && src=$a; prev=$a; '
                     "done; printf '%s\\n' 'lean-cc version 0.1 (lean-verified-c-compiler)' "
                     "'Target: x86_64-pc-linux-gnu' 'Host toolchain (preprocessing, assembly and linking):' "
                     "'gcc (GCC) 11.5.0' >&2; printf ' lean-cc -cc1 %s -o /tmp/x.s\\n' \"$src\" >&2; "
                     'printf \'lean-cc: %s:1:9: %s\\n\' "$src" ' + shlex.quote(harness.FOLDED_REM_MSG) + ' >&2; exit 1\n')
    # The frontend's unlocated warning (the external preprocessor's
    # unrecognised output, over two lines, and a note), then a refusal.
    warnfold = script(d, "cut-warn-folded-rem", 'src=; prev=; for a in "$@"; do [ "$prev" = -c ] && src=$a; '
                      "prev=$a; done; printf '%s\\n' 'lean-cfront: warning: cc1: some output' 'that goes on "
                      "[cpp.output]' 'note: a note' >&2; "
                      'printf \'lean-cc: %s:1:9: %s\\n\' "$src" ' + shlex.quote(harness.FOLDED_REM_MSG) + ' >&2; exit 1\n')
    # A compile that exits 0 and writes a text file as its object; and one
    # that writes its object and exits 0 after a Lean panic whose message
    # reads like a located error.
    textobj = script(d, "cut-text-object", 'o=; prev=; for a in "$@"; do [ "$prev" = -o ] && o=$a; prev=$a; done; '
                     'echo not an object > "$o"\n')
    panicdiag = script(d, "cut-panic-diag", 'o=; prev=; for a in "$@"; do [ "$prev" = -o ] && o=$a; prev=$a; done; '
                       'gcc -c ' + shlex.quote(p) + ' -o "$o" && echo "PANIC at Foo.bar VerifiedCC.X:1:2: error: '
                       'cannot read the input" >&2\n')
    # The frontend's unlocated warning quoting a located error, then a
    # failure with no error of its own: a failure, not a refusal.
    uwarn = script(d, "cut-unlocated-warning-quote", "echo 'lean-cfront: warning: reference to source.c:2:1: error: is "
                   "only an example [cpp.warning]' >&2; echo 'as: error: cannot write the object' >&2; exit 1\n")
    # A warning's text, or an excerpt, that quotes a located error, then a
    # failure with no located error of its own: a failure, not a refusal.
    quoted1 = script(d, "cut-quoted-error", "echo 'x.c:1:2: warning: expected format worker.c:1: error: example' >&2; "
                     "echo '    1 | worker.c:1: error: example' >&2; echo 'as: error: cannot write the object' >&2; "
                     "exit 1\n")
    # gcc in the caller's locale (French, where installed): the compile
    # whose diagnostics are parsed runs in the C locale.
    fr_cut = script(d, "cut-gcc-locale", "exec gcc -c " + shlex.quote(bad_c) + " -o /dev/null\n")
    fr_ok = b"erreur" in harness.run([fr_cut], timeout=120, env=dict(os.environ, LC_ALL="fr_FR.utf8"))[2]
    gcc_rej_out = {n: harness.run([x], timeout=120) for n, x in gcc_rej.items()}
    # lean-cc's hidden-library refusal, which only -c prints, of the input.
    hidden1 = script(d, "cut-hidden-lib", 'src=; prev=; for a in "$@"; do [ "$prev" = -c ] && src=$a; prev=$a; done; '
                     "printf 'lean-cc: %s: memset%soutside the verified subset%s [driver.hidden-library]\\n' "
                     '"$src" ' + shlex.quote(difftest.HIDDEN_LIB_BEFORE) + " "
                     + shlex.quote(difftest.HIDDEN_LIB_AFTER.replace("%", "%%")) + " >&2; exit 1\n")
    # A compile that writes its object and exits 0, but reports a Lean
    # panic (which can return a default value and let lean-cc go on).
    panic0 = script(d, "cut-panic-exit0", 'o=; prev=; for a in "$@"; do [ "$prev" = -o ] && o=$a; prev=$a; done; '
                    'gcc -c ' + shlex.quote(p) + ' -o "$o" && echo "PANIC at Foo.bar VerifiedCC.X:1:2: oops" >&2\n')

    def cfg_of(cut):
        return difftest.Config([cut], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    cfg_refuse, cfg_crash = cfg_of(refuse), cfg_of(crash)
    try:
        difftest.global_defs = noref
        c = difftest.classify(p, cfgc, os.path.join(d, "w-lib-noref"))
        c_refuse = difftest.classify(p, cfg_refuse, os.path.join(d, "w-lib-noref-refuse"))
        c_crash = difftest.classify(p, cfg_crash, os.path.join(d, "w-lib-noref-crash"))
        c_ice1 = difftest.classify(p, cfg_of(ice1), os.path.join(d, "w-lib-noref-ice1"))
        c_exit1 = {n: difftest.classify(p, cfg_of(x), os.path.join(d, "w-lib-noref-" + n))["class"]
                   for n, x in (("as", as1), ("uncaught", unc1), ("late", late1), ("signal", sig1),
                                ("folded-rem", fold1), ("panic-path", panicpath), ("panic-exit0", panic0),
                                ("aborted-path", abortpath), ("gcc-nocol", nocol), ("hidden-lib", hidden1),
                                ("quoted-error", quoted1), ("clang15-excerpt", clang15), ("clang15-error-code", clang15e), ("clang15-noexcerpt", clang15n),
                                ("fe-hidden", fehidden), ("verbose-refusal", verbose),
                                ("unlocated-warning-quote", uwarn),
                                ("warn-folded-rem", warnfold), ("text-object", textobj), ("panic-diag", panicdiag),
                                *(("gcc-" + n, x) for n, x in gcc_rej.items()), *real_crash_cuts.items())}
        c_panic0 = difftest.classify(p, cfg_of(panic0), os.path.join(d, "w-lib-noref-panic0"))
        c_panic0_want = difftest.classify(p, cfg_of(panic0), os.path.join(d, "w-lib-noref-panic0-want"),
                                          want="cut-compile-fail")
        nocol_st, _, nocol_err = harness.run([nocol], timeout=120)
        c_late = difftest.classify(p, cfg_of(late1), os.path.join(d, "w-lib-noref-late-raw"))
        fr_env = os.environ.get("LC_ALL")
        os.environ["LC_ALL"] = "fr_FR.utf8"
        try:
            c_fr = difftest.classify(p, cfg_of(fr_cut), os.path.join(d, "w-lib-noref-fr"))["class"]
        finally:
            if fr_env is None:
                del os.environ["LC_ALL"]
            else:
                os.environ["LC_ALL"] = fr_env
        c_nolaunch = difftest.classify(p, cfg_of(os.path.join(d, "no-such-cc")), os.path.join(d, "w-lib-noref-nl"))
        difftest.global_defs = flaky
        c_once = difftest.classify(p, cfgc, os.path.join(d, "w-lib-once"))
    finally:
        difftest.global_defs = real_defs
    t("corpus: an unreadable reference object fails the definitions' comparison, not skips it",
      c["class"] == "invalid" and "reference's object" in c.get("why", "")
      and c.get("why", "").endswith("readelf failed (status 1): STAND-IN"))
    # An output readelf cannot read: the reason names readelf, with its
    # status and diagnostic.
    junk = os.path.join(d, "junk.o")
    with open(junk, "wb") as f:
        # An x86-64 relocatable object's first 20 bytes, and no more.
        f.write(b"\x7fELF\x02\x01\x01" + bytes(9) + (1).to_bytes(2, "little") + (62).to_bytes(2, "little"))
    jw = difftest.object_problem(junk, {})
    # The real readelf on a real object whose symbol table extends past the
    # end of the file: GNU readelf exits 0, but reports the error, which
    # is a failure, for the output and for the reference; the intact
    # object (and an empty set of definitions) is the control.
    good_c, good_o, cut_sym = (os.path.join(d, n) for n in ("symtab.c", "symtab.o", "symtab-cut.o"))
    with open(good_c, "w") as f:
        f.write("int f(void) { return 1; }\nint g = 3;\n")
    st_gcc = harness.run(["gcc", "-c", good_c, "-o", good_o], timeout=120)[0]
    with open(good_o, "rb") as f:
        elf = bytearray(f.read())
    shoff = int.from_bytes(elf[0x28:0x30], "little")
    shentsize, shnum = int.from_bytes(elf[0x3a:0x3c], "little"), int.from_bytes(elf[0x3c:0x3e], "little")
    for i in range(shnum):
        o = shoff + i * shentsize
        if int.from_bytes(elf[o + 4:o + 8], "little") == 2:  # SHT_SYMTAB
            elf[o + 0x18:o + 0x20] = (len(elf) + 0x10000).to_bytes(8, "little")
    with open(cut_sym, "wb") as f:
        f.write(elf)
    good_defs, good_why = difftest.global_defs(good_o)
    bad_defs, bad_why = difftest.global_defs(cut_sym)
    empty_o = os.path.join(d, "empty.o")
    with open(os.path.join(d, "empty.c"), "w") as f:
        f.write("static int h(void) { return 0; }\n")
    harness.run(["gcc", "-c", os.path.join(d, "empty.c"), "-o", empty_o], timeout=120)
    t("global_defs: readelf's error on a symbol table past the end of the file is a failure, though it exits 0",
      st_gcc == 0 and good_why is None and set(good_defs) == {"f", "g"}
      and bad_defs is None and "extends past end of file" in bad_why and bad_why.startswith("readelf failed (status 0)")
      and difftest.object_problem(cut_sym, {}) is not None
      and difftest.global_defs(empty_o) == ({}, None) and difftest.object_problem(empty_o, {}) is None)
    # A symbol whose name is past the string table: readelf prints
    # `<corrupt>`, silently, and exits 0; a failure, not a name.
    with open(good_o, "rb") as f:
        elf = bytearray(f.read())
    for i in range(shnum):
        o = shoff + i * shentsize
        if int.from_bytes(elf[o + 4:o + 8], "little") == 2:
            off_, size_ = int.from_bytes(elf[o + 0x18:o + 0x20], "little"), int.from_bytes(elf[o + 0x20:o + 0x28], "little")
            for j in range(off_, off_ + size_, 24):
                if elf[j + 4] >> 4 == 1:  # STB_GLOBAL
                    elf[j:j + 4] = (0x7fffffff).to_bytes(4, "little")
    corrupt_o = os.path.join(d, "corrupt-name.o")
    with open(corrupt_o, "wb") as f:
        f.write(elf)
    cn_defs, cn_why = difftest.global_defs(corrupt_o)
    t("global_defs: a symbol name readelf prints as <corrupt> is a failure",
      cn_defs is None and "could not read a symbol's name" in cn_why and "<corrupt>" in cn_why)
    # A symbol table whose size is zeroed: readelf exits 0 and reports no
    # entries (nm "no symbols"); a failure, not an object defining
    # nothing, for the output and for the reference, which defines f and g.
    with open(good_o, "rb") as f:
        elf = bytearray(f.read())
    for i in range(shnum):
        o = shoff + i * shentsize
        if int.from_bytes(elf[o + 4:o + 8], "little") == 2:
            elf[o + 0x20:o + 0x28] = bytes(8)
    zero_o = os.path.join(d, "zero-symtab.o")
    with open(zero_o, "wb") as f:
        f.write(elf)
    zero_defs, zero_why = difftest.global_defs(zero_o)
    zero_ref = script(d, "ref-zero-symtab", "o=; while [ $# -gt 0 ]; do [ \"$1\" = -o ] && o=$2; shift; done; "
                      "cp " + shlex.quote(zero_o) + " \"$o\"\n")
    real_ref = harness.REFERENCE
    harness.REFERENCE = [zero_ref]
    try:
        r_zero = difftest.classify(good_c, cfgc, os.path.join(d, "w-zero-symtab"))
    finally:
        harness.REFERENCE = real_ref
    t("global_defs: a symbol table readelf reports with 0 entries is a failure, for the output and the reference",
      zero_defs is None and "contains 0 entries" in zero_why
      and (difftest.object_problem(zero_o, {}) or "").startswith("cannot read the output's symbols: ")
      and r_zero["class"] == "invalid" and "contains 0 entries" in r_zero.get("ref_symbols", ""))
    # The same reference with a run oracle: nm finds no main in it, which
    # is no evidence of a file that is not a whole program: its symbols
    # are unreadable (invalid), or the compiler under test's crash fails.
    ora = {"expected": b"", "merge": False, "exit0": True}
    harness.REFERENCE = [zero_ref]
    try:
        r_zero_ora = difftest.classify(good_c, cfgc, os.path.join(d, "w-zero-symtab-ora"), oracle=ora)
        r_zero_ora_crash = difftest.classify(good_c, cfg_crash, os.path.join(d, "w-zero-symtab-ora-crash"), oracle=ora)
    finally:
        harness.REFERENCE = real_ref
    t("corpus: with a run oracle, an unreadable reference symbol table is invalid, or a crash of the compiler under "
      "test, not a file that defines no main",
      r_zero_ora["class"] == "invalid" and "contains 0 entries" in r_zero_ora.get("ref_symbols", "")
      and r_zero_ora_crash["class"] == "cut-compile-fail" and "status 134" in r_zero_ora_crash.get("why", ""))
    # A symbol table whose type is overwritten (SHT_PROGBITS), in an
    # object defining no external symbol: nm says "no symbols" and readelf
    # lists no table, both exiting 0; the reference's failure, never an
    # object that defines nothing (empty.o, intact, is the control).
    with open(empty_o, "rb") as f:
        elf = bytearray(f.read())
    e_shoff = int.from_bytes(elf[0x28:0x30], "little")
    e_shentsize, e_shnum = int.from_bytes(elf[0x3a:0x3c], "little"), int.from_bytes(elf[0x3c:0x3e], "little")
    for i in range(e_shnum):
        o = e_shoff + i * e_shentsize
        if int.from_bytes(elf[o + 4:o + 8], "little") == 2:
            elf[o + 4:o + 8] = (1).to_bytes(4, "little")  # SHT_PROGBITS
    notab_o = os.path.join(d, "no-symtab.o")
    with open(notab_o, "wb") as f:
        f.write(elf)
    notab_defs, notab_why = difftest.global_defs(notab_o)
    notab_ref = script(d, "ref-no-symtab", "o=; while [ $# -gt 0 ]; do [ \"$1\" = -o ] && o=$2; shift; done; "
                       "cp " + shlex.quote(notab_o) + " \"$o\"\n")
    harness.REFERENCE = [notab_ref]
    try:
        r_notab = difftest.classify(os.path.join(d, "empty.c"), cfgc, os.path.join(d, "w-no-symtab"))
    finally:
        harness.REFERENCE = real_ref
    t("global_defs: an object whose symbol table readelf does not list is a failure; with it as the reference, "
      "an object defining nothing is invalid, not compile-only",
      notab_defs is None and notab_why
      and harness.run(["readelf", "-s", "-W", notab_o], timeout=60)[0] == 0
      and r_notab["class"] == "invalid" and r_notab.get("ref_symbols") == notab_why
      and difftest.global_defs(empty_o) == ({}, None))
    # An object with no symbols at all, as lean-cc writes for a unit that
    # only declares (`typedef int T;`: no .symtab, GNU as writes none): it
    # defines nothing, which is no failure (skipped without a built lean-cc).
    lcc = os.path.join(HERE, "..", "..", ".lake", "build", "bin", "lean-cc")
    if os.access(lcc, os.X_OK):
        decl_c, decl_o = os.path.join(d, "decl-only.c"), os.path.join(d, "decl-only.o")
        with open(decl_c, "w") as f:
            f.write("typedef int T;\n")
        decl_st = harness.run([lcc, "-c", decl_c, "-o", decl_o], timeout=300)[0]
        t("object_problem: lean-cc's object for a unit that only declares (no symbol table) defines nothing",
          decl_st == 0 and difftest.global_defs(decl_o) == ({}, None) and difftest.object_problem(decl_o, {}) is None
          and b"SYMTAB" not in harness.run(["readelf", "-S", "-W", decl_o], timeout=60)[1])
        # The driver's refusal of a function's address by code model
        # (Driver/FnAddr.lean), and the frontend's of a hidden library
        # name, are refusals on both paths: the slice check's
        # -fsyntax-only and the corpus's -c.
        fa_src = {"fa-pic.c": ("int f(int x) { return x; }\nint (*p)(int) = f;\nint main(void) { return p(0); }\n",
                               ["-fPIC"], "[driver.fn-addr-pic]"),
                  "fe-hidden.c": ('int puts(const char *) __attribute__((visibility("hidden")));\n'
                                  'int main(void) { return puts("x"); }\n', [], "[driver.hidden-library]")}
        fa_ok = True
        for n_, (text_, fl_, code_) in fa_src.items():
            src_ = os.path.join(d, n_)
            with open(src_, "w") as f:
                f.write(text_)
            v_, m_ = harness.slice_check([lcc], src_, model=fl_)
            st_, _, err_ = harness.run([lcc] + fl_ + ["-c", src_, "-o", src_ + ".o"], timeout=300)
            fa_ok = (fa_ok and v_ == "out" and code_ in m_
                     and difftest.compile_refusal(st_, err_.decode(errors="replace"), src_))
            # With a ": " in FILE (a #line name), the located refusal fails closed.
            if code_ != "[driver.hidden-library]":
                line_ = next((l for l in err_.decode(errors="replace").split("\n") if code_ in l), None)
                fa_ok = (fa_ok and line_ is not None
                         and not harness.subset_reason(line_.replace(src_ + ":", src_ + ": x:", 1), src_))
        t("slice check and corpus: the function-address and frontend hidden-library refusals are refusals, "
          "and a located one whose FILE holds ': ' is not", fa_ok)
        # A non-PIE compile refuses no declared function's address; the
        # delivery link refuses it when no unit of the link defines the
        # function (the non-PIE guard), a refusal, not a delivery failure.
        np_src = os.path.join(d, "fa-nopie.c")
        with open(np_src, "w") as f:
            f.write("int putchar(int);\nint (*p)(int) = putchar;\nint main(void) { return p(10) != 10; }\n")
        np_v = harness.slice_check([lcc], np_src, model=["-fno-pie"])[0]
        np_st, _, np_err = harness.run([lcc, "-fno-pie", "-no-pie", np_src, "-o", np_src + ".exe"], timeout=300)
        t("delivery: a non-PIE link's refusal of a shared library's function's address is a refusal "
          "(deliver_refusal), and its -fno-pie slice check is in",
          np_v == "in" and difftest.deliver_refusal(np_st, np_err)
          and not os.path.exists(np_src + ".exe")
          and not difftest.deliver_refusal(np_st, np_err.replace(b"[driver.fn-addr-nopie]", b"[driver.x]")))
    else:
        t("object_problem: lean-cc's object for a unit that only declares (skipped: no built lean-cc)", True)
        t("slice check and corpus: the function-address and frontend hidden-library refusals (skipped: no built "
          "lean-cc)", True)
    # A damaged table in an output (good_o, which defines f and g, its last
    # entry damaged): a partial last entry, a nameless global, a global
    # turned local past sh_info, and a bad section index. readelf exits 0
    # for each; each is a failure, never an object defining f alone.
    with open(good_o, "rb") as f:
        good_elf = bytes(f.read())

    def damaged(how):
        elf = bytearray(good_elf)
        stro = shoff + int.from_bytes(elf[0x3e:0x40], "little") * shentsize
        stroff = int.from_bytes(elf[stro + 0x18:stro + 0x20], "little")

        def sec_name(o):
            n = stroff + int.from_bytes(elf[o:o + 4], "little")
            return bytes(elf[n:elf.index(0, n)])
        for i in range(shnum):
            o = shoff + i * shentsize
            if int.from_bytes(elf[o + 4:o + 8], "little") == 2:
                off_, size_ = int.from_bytes(elf[o + 0x18:o + 0x20], "little"), int.from_bytes(elf[o + 0x20:o + 0x28], "little")
                last = off_ + size_ - 24
                if how == "partial":
                    elf[o + 0x20:o + 0x28] = (size_ - 1).to_bytes(8, "little")
                elif how == "nameless":
                    elf[last:last + 4] = bytes(4)
                elif how == "local":
                    elf[last + 4] = elf[last + 4] & 0xf
                elif how == "badndx":
                    elf[last + 6:last + 8] = (1024).to_bytes(2, "little")
                elif how == "infopast":
                    # (sh_info past every entry: all of them locals.)
                    elf[o + 0x2c:o + 0x30] = (size_ // 24).to_bytes(4, "little")
                elif how == "null0":
                    elf[off_ + 8:off_ + 16] = (1).to_bytes(8, "little")
                elif how == "noname":
                    elf[o:o + 4] = bytes(4)
                elif how == "spacename":
                    n = stroff + int.from_bytes(elf[o:o + 4], "little")
                    elf[n:n + 8] = b".sym ab\0"
                elif how == "twonamed":
                    # (.comment named .symtab too, still PROGBITS.)
                    for j in range(shnum):
                        c = shoff + j * shentsize
                        if sec_name(c) == b".comment":
                            elf[c:c + 4] = elf[o:o + 4]
                elif how == "dynsym":
                    # (The table retyped and renamed: a .dynsym alone.)
                    elf[o + 4:o + 8] = (11).to_bytes(4, "little")
                    n = stroff + int.from_bytes(elf[o:o + 4], "little")
                    elf[n:n + 8] = b".dynsym\0"
                elif how == "both":
                    # (.comment made a .dynsym listing the same entries.)
                    for j in range(shnum):
                        c = shoff + j * shentsize
                        if sec_name(c) == b".comment":
                            elf[c + 4:c + 8] = (11).to_bytes(4, "little")
                            elf[c + 0x18:c + 0x40] = elf[o + 0x18:o + 0x40]
        path = os.path.join(d, f"damaged-{how}.o")
        with open(path, "wb") as f:
            f.write(elf)
        return path
    dmg = {how: difftest.global_defs(damaged(how)) for how in ("partial", "nameless", "local", "badndx", "dynsym", "both",
                                                               "noname", "spacename", "twonamed", "infopast", "null0")}
    t("global_defs: a partial last entry, a nameless global, a local past sh_info, a bad section index, a .dynsym "
      "alone, a .dynsym beside the .symtab, a symbol table with no name or a name with a space, and a second "
      "section named .symtab, sh_info past a global, and an entry 0 that is not the null symbol are failures, not a "
      "table defining fewer symbols",
      all(defs_ is None and why_ for defs_, why_ in dmg.values())
      and all(difftest.object_problem(damaged(how), {"f": good_defs["f"]}) is not None for how in dmg))
    # With the reference's symbols unreadable, a compile that exits 0 with
    # an object whose symbol table is damaged (its header sound), or with
    # a text file for an object, fails the compiler under test, and a
    # reduction for cut-compile-fail keeps it.
    dmg_cut = script(d, "cut-damaged-object", 'o=; prev=; for a in "$@"; do [ "$prev" = -o ] && o=$a; prev=$a; done; '
                     "cp " + shlex.quote(damaged("partial")) + ' "$o"\n')
    try:
        difftest.global_defs = noref
        c_dmg = {(n, w): difftest.classify(p, cfg_of(x), os.path.join(d, f"w-lib-noref-own-{n}-{w}"), want=w)["class"]
                 for n, x in (("damaged", dmg_cut), ("text", textobj)) for w in (None, "cut-compile-fail")}
    finally:
        difftest.global_defs = real_defs
    # A .symtab whose entry size is not 24 (readelf's listing, otherwise
    # the real one's, through a stand-in run).
    real_run = difftest.harness.run

    def es16(argv, **kw):
        st_, out_, err_ = real_run(argv, **kw)
        return st_, re.sub(rb"(?m)^(\s*\[\s*\d+\] \.symtab\s+SYMTAB\s+[0-9a-f]+ [0-9a-f]+ [0-9a-f]+) 18 ",
                           rb"\1 10 ", out_), err_
    try:
        difftest.harness.run = es16
        es_defs, es_why = difftest.global_defs(good_o)
    finally:
        difftest.harness.run = real_run
    t("global_defs: a .symtab whose entry size is not 24 bytes is a failure, so reported",
      es_defs is None and "entry size is 16 bytes, not 24" in (es_why or ""))
    # A bad section index in either release's words (binutils 2.41's
    # `bad section index[1024]`, 2.42's `BAD[0x400]`), readelf's real
    # listing respelled through a stand-in run: each is a failure, and the
    # intact object's listing in either spelling still defines f and g.
    def spelled(old):
        def run_(argv, **kw):
            st_, out_, err_ = real_run(argv, **kw)
            if old:
                out_ = re.sub(rb"BAD\[0x([0-9a-f]+)\]", lambda m: b"bad section index[%3d]" % int(m.group(1), 16), out_)
            else:
                out_ = re.sub(rb"bad section index\[\s*(\d+)\]", lambda m: b"BAD[0x%x]" % int(m.group(1)), out_)
            seen.append(out_)
            return st_, out_, err_
        return run_
    spell, seen = {}, []
    try:
        for old in (True, False):
            difftest.harness.run = spelled(old)
            del seen[:]
            spell[old] = (difftest.global_defs(damaged("badndx")), difftest.global_defs(good_o),
                          (b"bad section index[1024]" if old else b"BAD[0x400]") in seen[0])
    finally:
        difftest.harness.run = real_run
    t("global_defs: a bad section index is a failure in binutils 2.41's words and in 2.42's",
      all(bad_[0] is None and "in a bad section" in (bad_[1] or "") and good_ == (good_defs, None) and spelt
          for bad_, good_, spelt in spell.values()))
    # A symbol whose binding readelf prints in two words (`<OS specific>:
    # 11`), in a bad section: the shifted columns are a failure, never an
    # index read from the binding; the same for a type (`<processor specific>:
    # 13`, a processor-specific type). (The last entry, g, so changed.)
    def odd(byte):
        elf = bytearray(open(damaged("badndx"), "rb").read())
        for i in range(shnum):
            o = shoff + i * shentsize
            if int.from_bytes(elf[o + 4:o + 8], "little") == 2:
                last = int.from_bytes(elf[o + 0x18:o + 0x20], "little") + int.from_bytes(elf[o + 0x20:o + 0x28], "little") - 24
                elf[last + 4] = byte
        path = os.path.join(d, f"odd-{byte}.o")
        with open(path, "wb") as f:
            f.write(elf)
        return path
    odd_defs = [difftest.global_defs(odd(b)) for b in (0xb1, 0x1d)]
    t("global_defs: a binding or a type readelf prints in two words is a failure, not its columns shifted",
      all(x[0] is None and "cannot read" in (x[1] or "") for x in odd_defs)
      and all(difftest.object_problem(odd(b), {"f": good_defs["f"]}) is not None for b in (0xb1, 0x1d)))
    real_gd = difftest.global_defs
    try:
        difftest.global_defs = lambda obj: (None, "readelf failed (status timeout): ")
        own_timeout = difftest.own_problem(damaged("partial"))
        difftest.global_defs = lambda obj: (None, "readelf failed (status -9): ")
        own_signal = difftest.own_problem(damaged("partial"))
    finally:
        difftest.global_defs = real_gd
    t("own_problem: readelf's timeout or death by a signal is not the object's defect",
      own_timeout is None and own_signal is None)
    t("corpus: with an unreadable reference object, an output with a damaged symbol table or no ELF header fails "
      "the compiler under test, also in a reduction",
      all(v == "cut-compile-fail" for v in c_dmg.values()))
    # The whole probe sequence on a real unreadable reference object: a
    # stand-in reference compiler writes an ELF header and nothing more.
    # nm cannot read it; the file is invalid, the reference's failure,
    # unless the compiler under test crashed.
    ref_stub = script(d, "ref-truncated", "o=; while [ $# -gt 0 ]; do [ \"$1\" = -o ] && o=$2; shift; done; "
                      "head -c 20 " + shlex.quote(junk) + " > \"$o\"\n")
    real_ref = harness.REFERENCE
    harness.REFERENCE = [ref_stub]
    try:
        r_ok = difftest.classify(p, cfgc, os.path.join(d, "w-lib-trunc"))
        r_crash = difftest.classify(p, cfg_crash, os.path.join(d, "w-lib-trunc-crash"))
    finally:
        harness.REFERENCE = real_ref
    t("corpus: a real reference object nm cannot read is invalid, or cut-compile-fail when the compiler under test "
      "crashed (status kept)",
      r_ok["class"] == "invalid" and ("nm failed (status 1)" in r_ok.get("why", "")
                                      or "nm failed (status 0): bfd plugin: " in r_ok.get("why", ""))
      and r_crash["class"] == "cut-compile-fail" and "status 134" in r_crash.get("why", ""))
    # nm with a linker plugin that claims the file it cannot parse, as
    # LLVMgold 18 does in Ubuntu's bfd-plugins (the hosted CI's: there nm
    # exits 0 for the truncated object above, its plugin's error on its
    # standard output): a real plugin, built here, through the real nm
    # (--plugin, by a stand-in run). nm's failure, not an object without
    # main; the intact object (without the plugin) is the control.
    plug_c, plug_so = os.path.join(d, "claim.c"), os.path.join(d, "claim.so")
    with open(plug_c, "w") as f:
        f.write("enum { LDPT_NULL = 0, LDPT_REGISTER_CLAIM_FILE_HOOK = 5, LDPT_MESSAGE = 11 };\n"
                "struct tv { int tag; union { int val; void *ptr; } u; };\n"
                "typedef int (*claim_t)(const void *, int *);\n"
                "static int (*msg)(int, const char *, ...);\n"
                "static int claim(const void *file, int *claimed) {\n"
                "  (void) file; *claimed = 1;\n"
                "  msg(3, \"LLVM gold plugin has failed to create LTO module: %s\", \"STAND-IN\");\n"
                "  return 1;\n}\n"
                "int onload(struct tv *tv) {\n"
                "  int (*reg)(claim_t) = 0;\n"
                "  for (; tv->tag != LDPT_NULL; tv++) {\n"
                "    if (tv->tag == LDPT_MESSAGE) msg = (int (*)(int, const char *, ...)) tv->u.ptr;\n"
                "    if (tv->tag == LDPT_REGISTER_CLAIM_FILE_HOOK) reg = (int (*)(claim_t)) tv->u.ptr;\n"
                "  }\n"
                "  if (reg) reg(claim);\n"
                "  return 0;\n}\n")
    plug_st = harness.run(["gcc", "-shared", "-fPIC", plug_c, "-o", plug_so], timeout=120)[0]

    def with_plugin(argv, **kw):
        return real_run(argv[:1] + ["--plugin", plug_so] + argv[1:] if argv[:1] == ["nm"] else argv, **kw)
    try:
        difftest.harness.run = with_plugin
        plug_main = difftest.defines_main(junk)
    finally:
        difftest.harness.run = real_run
    t("defines_main: a file a linker plugin claimed (nm exits 0, the plugin's error on its output) is nm's failure",
      plug_st == 0 and plug_main[0] is None
      and (plug_main[1] or "").startswith("nm failed (status 0): bfd plugin: LLVM gold plugin has failed")
      and "STAND-IN" in plug_main[1]
      and difftest.defines_main(good_o) == (False, None))
    t("object_problem: an output readelf cannot read is reported with readelf's status and diagnostic",
      jw is not None and jw.startswith("cannot read the output's symbols: readelf failed (status ")
      and "readelf:" in jw and "nm failed" not in jw)
    t("corpus: with an unreadable reference object, a refusal is invalid and a crash of the compiler under test fails",
      c_refuse["class"] == "invalid" and "reference's object" in c_refuse.get("why", "")
      and c_crash["class"] == "cut-compile-fail" and "status 134" in c_crash.get("why", ""))
    t("corpus: with an unreadable reference object, a crash reported with exit 1, and a compiler that cannot be "
      "started, fail the compiler under test",
      c_ice1["class"] == "cut-compile-fail" and "status 1" in c_ice1.get("why", "")
      and c_exit1 == {"as": "cut-compile-fail", "uncaught": "cut-compile-fail", "late": "cut-compile-fail",
                      "signal": "cut-compile-fail", "panic-exit0": "cut-compile-fail",
                      "folded-rem": "invalid", "panic-path": "invalid", "aborted-path": "invalid",
                      "gcc-nocol": "invalid", "hidden-lib": "invalid", **{"gcc-" + n: "invalid" for n in gcc_rej},
                      "quoted-error": "cut-compile-fail", "clang15-excerpt": "invalid", "clang15-error-code": "invalid", "clang15-noexcerpt": "invalid",
                      "fe-hidden": "invalid", "verbose-refusal": "invalid",
                      "unlocated-warning-quote": "cut-compile-fail", "warn-folded-rem": "invalid",
                      "text-object": "cut-compile-fail", "panic-diag": "cut-compile-fail",
                      **{n: "cut-compile-fail" for n in real_crashes}}
      and c_crash.get("ref_symbols") == "readelf failed (status 1): STAND-IN"
      and c_nolaunch["class"] == "cut-compile-fail")
    t("corpus: gcc's real rejections the fixtures stand on: exit 1, a located fatal error for the missing header, "
      "styling for the colored one, and the internal-compiler-error text in the #error and the excerpt",
      all(st_ == 1 for st_, _, _ in gcc_rej_out.values())
      and re.search(rb"(?m)^" + re.escape(os.path.join(d, "missing-header.c").encode()) + rb":1:\d+: fatal error: ",
                    gcc_rej_out["missing-header"][2]) is not None
      and b"\x1b[" in gcc_rej_out["color"][2]
      and re.search(rb"(?m)^" + re.escape(os.path.join(d, "ice-in-error.c").encode())
                    + rb":1:\d+: error: #error .*internal compiler error",
                    gcc_rej_out["ice-in-error"][2]) is not None
      and re.search(rb"(?m)^ *1 \| .*internal compiler error", gcc_rej_out["ice-in-excerpt"][2]) is not None
      and re.search(rb"(?m)^PANIC: syntax\.c:1:\d+: error: ", gcc_rej_out["panic-name"][2]) is not None
      and re.search(rb"(?m)^script: line 4: Killed helpers\.c:1:\d+: error: ", gcc_rej_out["shell-name"][2]) is not None
      and b"error: #error recovered [cpp.failed]" in gcc_rej_out["error-code"][2]
      and re.search(rb"(?m)^grammar\.y:91: generated\.c:1:\d+: error: ", gcc_rej_out["numeric-name"][2]) is not None
      and re.search(rb"(?m)^\|generated\.c:1:\d+: error: ", gcc_rej_out["bar-name"][2]) is not None
      and (not shutil.which("clang") or re.search(rb"(?m)^" + re.escape(os.path.join(d, "error-code.c").encode())
                                                  + rb":1:\d+: error: recovered \[cpp\.failed\]$",
                                                  gcc_rej_out["clang-error-code"][2]) is not None
                                        and re.search(rb"(?m)^" + re.escape(os.path.join(d, "error-digraph.c").encode())
                                                      + rb":1:\d+: error: recovered \[cpp\.failed\]$",
                                                      gcc_rej_out["clang-digraph"][2]) is not None)
      and (not shutil.which("clang") or re.search(rb"(?m)^\s*(\d+ \| )?PANIC: return 1;$", gcc_rej_out["clang-excerpt"][2]) is not None))
    t("corpus: the decisive crash line is kept in the result, though it comes after the record's cut",
      c_late["class"] == "cut-compile-fail" and "internal compiler error" in c_late.get("cut_crash", "")
      and "internal compiler error" not in c_late["cut_compile"]["stderr"])
    t("corpus: the compile of the compiler under test is parsed in the C locale" + ("" if fr_ok else
      " (skipped: gcc gives no French diagnostics here)"), c_fr == "invalid" if fr_ok else True)
    cunit_src = open(os.path.join(drv, "CUnit.lean")).read()

    def lean_esc(x):
        return x.replace("\\", "\\\\").replace('"', '\\"')
    fe_src = open(os.path.join(drv, "Frontend.lean")).read()
    t("corpus: the hidden-library refusals' texts are Driver/CUnit.lean's and Driver/Frontend.lean's",
      'subsetRefusal .hiddenLibrary path s!"{n}' + lean_esc(difftest.HIDDEN_LIB_BEFORE) + '" "'
      + lean_esc(difftest.HIDDEN_LIB_AFTER) + '"\n' in cunit_src
      and 'subsetRefusal .hiddenLibrary path s!"' + lean_esc(difftest.FE_HIDDEN_BEFORE) + '{n} is " "'
      + lean_esc(difftest.FE_HIDDEN_AFTER) + '")\n' in fe_src
      and '  | .hiddenLibrary => "hidden-library"' in refusal_src)
    t("corpus: gcc's rejection without a column (-fno-show-column) is a located rejection, exit 1",
      nocol_st == 1 and re.search(rb"(?m)^" + re.escape(bad_c.encode()) + rb":1: error: ", nocol_err) is not None)
    t("corpus: a compile that exits 0 with a panic keeps its output in the result, and a reduction for "
      "cut-compile-fail keeps it",
      c_panic0["class"] == "cut-compile-fail" and "PANIC at" in c_panic0.get("cut_compile", {}).get("stderr", "")
      and c_panic0_want["class"] == "cut-compile-fail")
    # The reference tool's diagnostic (its STAND-IN marker) is exported to
    # the raw result only: not to the case's meta.json, nor to the record
    # the log and summary are made from.
    fin_raw, fin_out = os.path.join(d, "fin-raw"), os.path.join(d, "fin-out")
    _, fin_rec, fin_case = difftest.finish_corpus_file(p, "dir", {"corpus": "dir", "path": p, **c}, cfgc, fin_out, fin_raw)
    fin_raw_text = "".join(open(os.path.join(fin_raw, n_)).read() for n_ in os.listdir(fin_raw))
    t("corpus: the reference's unreadable-symbols diagnostic is in --raw-out's result, not in meta.json or the log",
      '"ref_symbols": "readelf failed (status 1): STAND-IN"' in fin_raw_text
      and "STAND-IN" not in open(os.path.join(fin_case, "meta.json")).read()
      and "STAND-IN" not in json.dumps(fin_rec) and fin_rec["class"] == "invalid")
    t("corpus: the reference object's symbols are read once",
      c_once["class"] == "compile-only" and len(ref_reads) == 1)

    # --- An inconclusive verdict on a corpus program leaves gcc no oracle.
    unsup = script(d, "interp-unsup", 'echo \'{"status": "unsupported"}\'\n')
    p = os.path.join(d, "sub.c")
    with open(p, "w") as f:
        f.write("int g = 50;\nint sub(int a, int b) { return a - b; }\nint main(void) { return sub(g, 8) - 42; }\n")
    fault = [sys.executable, "-I", os.path.join(HERE, "fault_cc.py"), "--fault=sub-as-add"]
    cfgi = difftest.Config(fault, frozenset(), "small", 10, [], unsup, d, runtime="none", deliver=False)
    t("corpus: a difference from gcc under an inconclusive verdict is interp-inconclusive, not disagree",
      difftest.classify(p, cfgi, os.path.join(d, "w-inc"))["class"] == "interp-inconclusive")
    cfgg = difftest.Config(fault, gen_slice.parse_features(""), "small", 10, [], unsup, d, deliver=False)
    with open(src, "w") as f:
        f.write(gen_slice.generate(4, size="small"))  # sub-as-add disagrees on seed 4
    t("generated: a difference from gcc is a disagreement even under an inconclusive verdict",
      difftest.classify(src, cfgg, os.path.join(d, "w-gen"))["class"] == "disagree")

    # --- The manifest records the corpora.
    ct = harness.manifest_record("c-testsuite")
    t("manifest: c-testsuite excludes 00141.c (uninitialised reads) with a reason",
      ct and any(e.split(" ", 1)[0].endswith("/00141.c") and len(e.split(" ", 1)) == 2 for e in ct.get("exclude", [])))
    ct_rev = ct and difftest.git_rev(ct.get("revision", [""])[0])
    t("manifest: c-testsuite excludes 00200.c (left shifts of negative values) at the pinned revision's path, with a reason",
      ct and ct_rev and any(e.split(" ", 1)[0] == f"c-testsuite-{ct_rev}/tests/single-exec/00200.c" and "6.5.7p4" in e
                            for e in ct.get("exclude", [])))
    t("manifest: c-testsuite excludes 00001.c (no .otags, so no stated licence)",
      ct and any(e.split(" ", 1)[0].endswith("/00001.c") and "otags" in e for e in ct.get("exclude", [])))
    t("manifest: c-testsuite's scc evidence is scc's LICENSE at the pinned revision 355356a9",
      ct and "355356a9836e487939cf5e98b5332a63e5264e27" in ct["licence-evidence"][0]
      and "2a97ef09b68fea951a9db0abee44d0e0e97d66b9" in ct["licence-evidence"][0])
    fe = harness.manifest_record("lean-c-frontend-corpus")
    t("manifest: the frontend corpus has a record with its pin, licence evidence, redistribution and files",
      fe and difftest.git_rev(fe["revision"][0]) and fe.get("licence") == ["Apache-2.0"] and fe.get("licence-evidence")
      and fe.get("redistributed") and all(re.match(r"^[0-9a-f]{64} tests/", x) for x in fe.get("file", [""])))

    # --- Every path is accounted for before a non-failing class.
    def wfile(name, text):
        q = os.path.join(d, name)
        with open(q, "w") as f:
            f.write(text)
        return q
    # A compiler under test whose objects exit 7 and whose own link gives
    # a program that crashes (it compiles other sources than it is given).
    two = wfile("two.c", "int main(void) { return 0; }\n")
    wfile("v-obj.c", "int main(void) { return 7; }\n")
    # (If prctl fails, v-del exits 0, as the reference does, so the check
    # below fails rather than passing slowly.)
    wfile("v-del.c", "#include <sys/prctl.h>\n"
          "int main(void) { if (prctl(PR_SET_DUMPABLE, 0UL, 0UL, 0UL, 0UL) != 0) return 0;"
          " *(volatile int *)0 = 1; return 0; }\n")
    pick_o = 'o=; p=; for a in "$@"; do [ "$p" = -o ] && o=$a; p=$a; done\n'
    twocc = script(d, "twocc", pick_o + f'case " $* " in *" -c "*) exec gcc -O0 -c {d}/v-obj.c -o "$o";; '
                   f'*) exec gcc -O0 {d}/v-del.c -o "$o";; esac\n')
    cfg2 = difftest.Config([twocc], frozenset(), "small", 10, [], unsup, d, runtime="none", deliver=True)
    r = difftest.classify(two, cfg2, os.path.join(d, "w-two"))
    t("corpus: a crash on the delivery path fails even when the object path is inconclusive",
      r["class"] == "disagree" and "delivered" in r.get("why", ""))

    # --- The reference compiler: a rejection is reference-rejects, a crash is a failure.
    saved = harness.REFERENCE
    try:
        harness.REFERENCE = [script(d, "refcrash", "prlimit --pid $$ --core=1:1\nkill -SEGV $$\n")]
        r1 = difftest.classify(wfile("rr.c", "int main(void) { return 0; }\n"), cfgc, os.path.join(d, "w-rc"))
    finally:
        harness.REFERENCE = saved
    t("corpus: a reference compiler killed by a signal is a failure, not reference-rejects",
      r1["class"] == "invalid" and r1["class"] in difftest.FAILURES)
    r2 = difftest.classify(wfile("rej.c", "int main(void) { return ; }\nint x = ;\n"), cfgc, os.path.join(d, "w-rj"))
    t("corpus: a source the reference rejects with a diagnostic is reference-rejects", r2["class"] == "reference-rejects")

    # --- The suite's oracle binds the compiler under test, whatever the interpreter permits.
    ex16 = wfile("ex16.c", "int main(void) { return 0; }\n")
    wfile("v-16.c", "int main(void) { return 16; }\n")
    cc16 = script(d, "cc16", pick_o + f'case " $* " in *" -c "*) exec gcc -O0 -c {d}/v-16.c -o "$o";; '
                  f'*) exec gcc -O0 {d}/v-16.c -o "$o";; esac\n')
    allow = script(d, "interp-allow16", 'echo \'{"status": "set", "outcomes": [{"exit": 0, "stdout": ""}, '
                   '{"exit": 16, "stdout": ""}]}\'\n')
    cfg16 = difftest.Config([cc16], frozenset(), "small", 10, [], allow, d, runtime="none", deliver=True)
    r = difftest.classify(ex16, cfg16, os.path.join(d, "w-16"), oracle={"expected": b"", "merge": True, "exit0": True})
    t("corpus: the compiler under test must meet the suite's oracle even inside the interpreter's set",
      r["class"] == "disagree")
    lib = os.path.join(d, "lib.c")
    t("corpus: a file with an expected run output but no main is invalid, not compile-only",
      difftest.classify(lib, cfgc, os.path.join(d, "w-libx"),
                        oracle={"expected": b"x\n", "merge": True, "exit0": True})["class"] == "invalid")
    emptycc = script(d, "emptycc", 'while [ $# -gt 0 ]; do [ "$1" = -o ] && { : > "$2"; exit 0; }; shift; done\nexit 1\n')
    cfge = difftest.Config([emptycc], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    t("corpus: an empty object from the compiler under test is not a compile-only pass",
      difftest.classify(lib, cfge, os.path.join(d, "w-empty"))["class"] == "cut-compile-fail")
    staticcc = script(d, "staticcc", 'exec gcc -O0 -Dtwice=static_twice -include /dev/null "$@"\n')
    cfgs = difftest.Config([staticcc], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    t("corpus: an object defining other external symbols than the reference's is not a compile-only pass",
      difftest.classify(lib, cfgs, os.path.join(d, "w-sym"))["class"] == "cut-compile-fail")

    # --- The uninitialised-read guard: run-to-run variation is not an uninitialised read.
    guard = difftest.detect_init_guard(d)
    if guard:
        pid = wfile("pid.c", "int getpid(void);\nint main(void) { return getpid() & 255; }\n")
        every = script(d, "interp-every", "printf '{\"status\": \"set\", \"outcomes\": ['; i=0; "
                       "while [ $i -lt 256 ]; do [ $i -gt 0 ] && printf ', '; printf '{\"exit\": %d, \"stdout\": \"\"}' $i; "
                       "i=$((i+1)); done; echo ']}'\n")
        cfgp = difftest.Config(["gcc"], frozenset(), "small", 10, [], every, d, runtime="none", deliver=True,
                               init_guard=guard)
        r = difftest.classify(pid, cfgp, os.path.join(d, "w-pid"))
        t("corpus: a program whose output varies run to run (getpid) is not uninit-dependent", r["class"] == "agree")
        # c-testsuite's 00174.c: a call of <math.h>'s sin that gcc -O0 does
        # not fold (a volatile argument) links only with -lm, on every path.
        mth = wfile("libm.c", "#include <math.h>\n#include <stdio.h>\n"
                    "int main(void) { volatile double x = 2; printf(\"%.6f\\n\", sin(x)); return 0; }\n")
        cfgm = difftest.Config(["gcc"], frozenset(), "small", 10, [], None, d, runtime="none", deliver=True,
                               init_guard=guard, slice_argv=[script(d, "slice-all", "exit 0\n")])
        r = difftest.classify(mth, cfgm, os.path.join(d, "w-libm"))
        t("corpus: a program calling a <math.h> function links with the math library on every path "
          f"(class {r['class']}: {r.get('why', '')[:200]})", r["class"] == "agree")
    else:
        skip("init guard (no compiler with -ftrivial-auto-var-init)")

    # --- The interpreter gets absolute corpus paths (it runs in a scratch directory).
    needs = script(d, "interp-needs-file", '[ -f "$1" ] || { echo "no such file: $1" >&2; exit 3; }\n'
                   'echo \'{"status": "unique", "exit": 0, "stdout": ""}\'\n')
    wfile("rel.c", "int main(void) { return 0; }\n")
    cfgr = difftest.Config(["gcc"], frozenset(), "small", 10, [], needs, d, runtime="none", deliver=False)
    here = os.getcwd()
    try:
        os.chdir(d)
        r = difftest.classify("rel.c", cfgr, os.path.join(d, "w-rel"))
    finally:
        os.chdir(here)
    t("corpus: a relative corpus path reaches the interpreter as an existing file", r["class"] == "agree")

    # --- Exported corpus results quote nothing from the file.
    rec = {"corpus": "frontend", "path": "p.c", "sha256": "0" * 64, "class": "reference-rejects",
           "why": "reference does not compile: p.c:3:5: error: enum SOURCE_LINE = 1 << 40;",
           "ref": {"status": 0, "stdout": "PROGRAM_OUTPUT", "stderr": "x"}}
    red = json.dumps(difftest.redact(rec))
    t("corpus: an exported result has the reason and statuses but no diagnostic or output",
      "SOURCE_LINE" not in red and "PROGRAM_OUTPUT" not in red and '"reference does not compile"' in red
      and '"ref": 0' in red)
    t("corpus: an exported result keeps each status under its own step (cut and cut_delivered distinct)",
      difftest.redact({"corpus": "dir", "path": "p.c", "sha256": "0" * 64, "class": "disagree",
                       "ref": {"status": 0}, "cut": {"status": 3}, "cut_delivered": {"status": 5}})["statuses"]
      == {"ref": 0, "cut": 3, "cut_delivered": 5})
    t("corpus: an exported result with no step reached has empty statuses, not none (one shape in the summary and meta.json)",
      difftest.redact({"corpus": "dir", "path": "p.c", "sha256": "0" * 64, "class": "slice-check-error", "why": "x"})["statuses"] == {})

    # --- The compiler-under-test probe: a refusal is exit 1 with the message.
    for body, want, what in (
            (f'echo "lean-cc: p.c: {harness.NOT_YET_C}" >&2\nexit 1\n', "not-yet", "the milestone-1 refusal is not-yet"),
            (f'echo "lean-cc: p.c: {harness.NOT_YET_C}" >&2\nprlimit --pid $$ --core=1:1\nkill -SEGV $$\n', "broken",
             "a crash after the milestone-1 message is broken"),
            (f'echo "lean-cc: p.c: {harness.INTAKE_ONLY}" >&2\nexit 1\n', "intake-only", "the milestone-3 refusal is intake-only"),
            (f'echo "lean-cc: p.c: {harness.INTAKE_ONLY}" >&2\nsleep 200\n', "broken",
             "a timeout after the milestone-3 message is broken"),
            (f'echo "lean-cc: p.c: {harness.INTAKE_ONLY}" >&2\nexit 2\n', "broken",
             "another exit status after the milestone-3 message is broken")):
        cc = script(d, f"probe-cc-{len(body)}", body)
        saved_run = harness.run
        try:
            harness.run = lambda argv, timeout=None, **k: saved_run(argv, timeout=min(timeout or 3, 3), **k)
            got = harness.probe_cut([cc], d)[0]
        finally:
            harness.run = saved_run
        t(f"compiler probe: {what}", got == want)

    # --- A compiler-under-test crash is kept when gcc rejects the file.
    crashcc = script(d, "crashcc", "prlimit --pid $$ --core=1:1\nkill -SEGV $$\n")
    cfgk = difftest.Config([crashcc], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    t("corpus: a crash of the compiler under test on a file gcc rejects is a failure, not reference-rejects",
      difftest.classify(os.path.join(d, "rej.c"), cfgk, os.path.join(d, "w-rejk"))["class"] == "cut-compile-fail")

    # --- The init guard does not hide a crash of the compiler under test.
    if guard:
        un = wfile("un.c", "int main(void) { int x; int y = 0; if (y) { x = 1; } return x == 0; }\n")
        wfile("v-ok.c", "int main(void) { return 0; }\n")
        crdel = script(d, "crdel", pick_o + f'case " $* " in *" -c "*) exec gcc -O0 -c {d}/v-ok.c -o "$o";; '
                       f'*) exec gcc -O0 {d}/v-del.c -o "$o";; esac\n')
        cfgu = difftest.Config([crdel], frozenset(), "small", 10, [], None, d, runtime="none", deliver=True,
                               init_guard=guard)
        r = difftest.classify(un, cfgu, os.path.join(d, "w-un"))
        t("corpus: a delivered program that crashes fails even when the init guard sees an uninitialised read",
          r["class"] == "disagree")

    # --- Compile-only objects: symbol kinds and data sizes.
    wfile("v-int.c", "int twice = 3;\n")
    kindcc = script(d, "kindcc", pick_o + f'exec gcc -O0 -c {d}/v-int.c -o "$o"\n')
    cfgk2 = difftest.Config([kindcc], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    t("corpus: an object defining a function's name as data is not a compile-only pass",
      difftest.classify(lib, cfgk2, os.path.join(d, "w-kind"))["class"] == "cut-compile-fail")
    tab = wfile("tab.c", "int tab[4] = {1, 2, 3, 4};\n")
    wfile("v-tab.c", "int tab[2] = {1, 2};\n")
    sizecc = script(d, "sizecc", pick_o + f'exec gcc -O0 -c {d}/v-tab.c -o "$o"\n')
    cfgk3 = difftest.Config([sizecc], frozenset(), "small", 10, [], None, d, runtime="none", deliver=False)
    t("corpus: an object whose data object has another size is not a compile-only pass",
      difftest.classify(tab, cfgk3, os.path.join(d, "w-size"))["class"] == "cut-compile-fail")
    t("corpus: the same data object from gcc -O2 is a compile-only pass",
      difftest.classify(tab, difftest.Config(["gcc", "-O2"], frozenset(), "small", 10, [], None, d, runtime="none",
                                             deliver=False), os.path.join(d, "w-size2"))["class"] == "compile-only")

    # --- Exit 223 is reserved only in generated programs.
    t("sanitizer report: exit 223 alone is not a report for a corpus program",
      not harness.sanitizer_report(harness.SANITIZER_EXIT, b"", reserved_exit=False))
    sans = harness.detect_sanitizers()
    if sans:
        e223 = wfile("e223.c", "int main(void) { return 223; }\n")
        cfgz = difftest.Config(["gcc"], frozenset(), "small", 10, sans, None, d, runtime="none", deliver=True)
        t("corpus: a clean program exiting 223 agrees under the sanitizer builds",
          difftest.classify(e223, cfgz, os.path.join(d, "w-223"))["class"] == "agree")
    else:
        skip("exit 223 under the sanitizer builds (no sanitizer here)")

    # --- Slice diagnostics: paths with spaces; the probe's rejection rule.
    sp = wfile("has space.c", "int f(int x) { return x; }\n")
    chk = script(d, "chk-space", 'echo "$2:1:1: error: outside the slice [slice.type]" >&2\nexit 1\n')
    t("slice check: a rejection of a path with a space is a rejection", harness.slice_check([chk], sp)[0] == "out")
    icdir = os.path.join(d, "internal compiler error examples")
    os.makedirs(icdir, exist_ok=True)
    icp = os.path.join(icdir, "fp.c")
    with open(icp, "w") as f:
        f.write("int (*g)(void);\n")
    chk = script(d, "chk-icpath", 'echo "$2:1:7: error: function pointer [slice.type]" >&2\n'
                 'echo "lean-cc: $2: outside the slice (1 reason above)" >&2\n'
                 'echo "lean-cc: 1 of 1 C inputs rejected" >&2\nexit 1\n')
    t("slice check: a rejection of a path holding a driver failure's words is a rejection",
      harness.slice_check([chk], icp)[0] == "out")
    chk = script(d, "chk-lclinename", 'echo "lean-cc: internal compiler error.c:42:7: error: function pointer [slice.type]" >&2\n'
                 'echo "lean-cc: $2: outside the slice (1 reason above)" >&2\n'
                 'echo "lean-cc: 1 of 1 C inputs rejected" >&2\nexit 1\n')
    t("slice check: a diagnostic at a #line name 'lean-cc: internal compiler error.c' is a rejection",
      harness.slice_check([chk], good)[0] == "out")
    # A driver refusal after lean-cc -v's preamble and steps (SLICE_CHECK
    # with -v): the PIC guard's, a refusal, not a checker error (fn-ptr
    # F3a's twenty-sixth review).
    pic_msg = (harness.FN_ADDR_BEFORE + "f" + harness.FN_ADDR_PIC_MID + "outside the verified subset"
                 + harness.FN_ADDR_PIC_AFTER + " [driver.fn-addr-pic]")
    chk = script(d, "chk-verbose-pic", "printf '%s\\n' 'lean-cc version 0.1 (lean-verified-c-compiler)' "
                 "'Target: x86_64-pc-linux-gnu' 'Host toolchain (preprocessing, assembly and linking):' "
                 "'gcc (GCC) 11.5.0' >&2; printf ' lean-cc -cc1 %s\\n' \"$2\" >&2; "
                 'printf \'lean-cc: %s:1:9: %s\\n\' "$2" ' + shlex.quote(pic_msg) + ' >&2; '
                 "echo 'lean-cc: 1 of 1 C inputs rejected' >&2; exit 1\n")
    t("slice check: a driver refusal after lean-cc -v's preamble and steps is a rejection",
      harness.slice_check([chk], good)[0] == "out")
    t("slice check: without the preamble's first line it is a checker error, not a rejection",
      harness.is_driver_refusal(1, "Target: x86_64-pc-linux-gnu\n lean-cc -cc1 x\nlean-cc: " + good + ":1:9: "
                                + pic_msg + "\nlean-cc: 1 of 1 C inputs rejected\n", good) is False)
    chk = script(d, "chk-crash-after-diag", 'case "$2" in */slice-good.c) exit 0;; esac\n'
                 'echo "$2:1:1: error: outside the slice [slice.type]" >&2\nprlimit --pid $$ --core=1:1\nkill -SEGV $$\n')
    t("slice probe: a checker that crashes after a slice diagnostic is broken",
      harness.probe_slice([chk], d)[0] == "broken")
    cfgf = difftest.Config(["gcc"], gen_slice.parse_features("+fnptr"), "small", 10, [], None, d)
    fp = wfile("fp.c", gen_slice.generate(3, gen_slice.parse_features("+fnptr"), "small"))
    cfgn = difftest.Config(["gcc"], gen_slice.parse_features(""), "small", 10, [], None, d)
    t("lexical slice check: function pointers are in the slice with +fnptr (fn-ptr F3b-i), not without",
      re.search(r"\(\*\w+\)\(", open(fp).read()) and difftest.membership(fp, cfgf)[0] == "in"
      and difftest.membership(fp, cfgn)[0] == "out")

    # --- A slice-check error is not reduced.
    cd = os.path.join(d, "case-sce")
    os.makedirs(cd, exist_ok=True)
    with open(os.path.join(cd, "meta.json"), "w") as f:
        json.dump({"config": cfgn.to_json(), "result": {"class": "slice-check-error"}}, f)
    t("reducer: a slice-check-error case has no interestingness test",
      raises_with(lambda: difftest.make_checker(os.path.join(cd, "meta.json"), d),
                  "a slice-check-error case has no interestingness test"))
    t("reducer: run --reduce skips slice-check-error", "slice-check-error" in difftest.NOT_REDUCIBLE)

    # --- A +voidptr case is reduced only under the real slice check: the
    #     lexical check admits `*(int *)(void *)(k ? &x : p)`, whose arms
    #     the intake classifies differently and refuses (`slice.expr`).
    cfgv = difftest.Config(["gcc"], gen_slice.parse_features("+voidptr"), "small", 10, [], None, d)
    cdv = os.path.join(d, "case-voidptr")
    os.makedirs(cdv, exist_ok=True)
    with open(os.path.join(cdv, "meta.json"), "w") as f:
        json.dump({"config": cfgv.to_json(), "result": {"class": "cut-compile-fail"}}, f)
    idc = wfile("mixcast.c", "int x;\nint main(void) { int y = 0; int *p = &y; int k = x; "
                "return *(int *)(void *)(k ? &x : p); }\n")
    t("lexical slice check: a cast of a mixed-arm conditional is admitted under +voidptr (why the next holds)",
      difftest.membership(idc, cfgv)[0] == "in")
    t("reducer: a +voidptr case under the lexical check has no interestingness test",
      cfgv.lexical_unreducible() is not None
      and raises(lambda: difftest.make_checker(os.path.join(cdv, "meta.json"), d)))
    # Likewise +strinit: `goto L; char a[] = "x"; L: ...` passes the
    # allowance, and the intake refuses it (slice.jump-init).
    cfgs = difftest.Config(["gcc"], gen_slice.parse_features("+strinit"), "small", 10, [], None, d)
    cds = os.path.join(d, "case-strinit")
    os.makedirs(cds, exist_ok=True)
    with open(os.path.join(cds, "meta.json"), "w") as f:
        json.dump({"config": cfgs.to_json(), "result": {"class": "cut-compile-fail"}}, f)
    t("reducer: a +strinit case under the lexical check has no interestingness test, and configuring a real check "
      "lifts the restriction",
      difftest.membership(wfile("jumpinit.c", "int main(void) { goto L; char a[] = \"x\"; L: return 0; }\n"), cfgs)[0] == "in"
      and cfgs.lexical_unreducible() is not None
      and raises(lambda: difftest.make_checker(os.path.join(cds, "meta.json"), d))
      and difftest.Config(["gcc"], gen_slice.parse_features("+strinit"), "small", 10, [], None, d,
                          slice_argv=["lean-cc"]).lexical_unreducible() is None)
    # And +fnptr: `int (*p)() = g;` passes the allowance, and the intake
    # refuses the unprototyped pointer type (slice.type).
    cdf = os.path.join(d, "case-fnptr")
    os.makedirs(cdf, exist_ok=True)
    with open(os.path.join(cdf, "meta.json"), "w") as f:
        json.dump({"config": cfgf.to_json(), "result": {"class": "cut-compile-fail"}}, f)
    t("reducer: a +fnptr case under the lexical check is unreducible (make_checker refuses it), and configuring a real check lifts the restriction",
      difftest.membership(wfile("fnunproto.c", "static int g(int a, int b) { return a + b; }\n"
                                "int main(void) { int (*p)() = g; return p(1, 2) - 3; }\n"), cfgf)[0] == "in"
      and cfgf.lexical_unreducible() is not None
      and raises_with(lambda: difftest.make_checker(os.path.join(cdf, "meta.json"), d),
                      "a +fnptr case is reduced only under the real slice check (lean-cc -fsyntax-only)")
      and difftest.Config(["gcc"], gen_slice.parse_features("+fnptr"), "small", 10, [], None, d,
                          slice_argv=["lean-cc"]).lexical_unreducible() is None)
    # ... and make_checker itself, from a +fnptr case's metadata with a
    # real slice check configured, gives an interestingness test.
    cdfr = os.path.join(d, "case-fnptr-real")
    os.makedirs(cdfr, exist_ok=True)
    with open(os.path.join(cdfr, "meta.json"), "w") as f:
        json.dump({"config": difftest.Config(["gcc"], gen_slice.parse_features("+fnptr"), "small", 10, [], None, d,
                                             slice_argv=["lean-cc"]).to_json(),
                   "result": {"class": "cut-compile-fail"}}, f)
    t("reducer: make_checker gives a +fnptr case under the real slice check an interestingness test",
      callable(difftest.make_checker(os.path.join(cdfr, "meta.json"), d)))
    # ... which consults the configured checker: with a compiler under
    # test that fails every compile (`false`) and no runtime (the
    # standalone fnunproto.c defines none of rt.o's symbols, so its
    # reference links), one that accepts every candidate makes the test
    # true for the lexically admitted fnunproto.c, and one that rejects
    # every candidate (and records that it ran) makes it false: the
    # verdict, not a link failure, decides.
    def fnptr_case(name, script):
        sh = wfile(name + ".sh", script)
        os.chmod(sh, 0o755)
        cd_ = os.path.join(d, "case-fnptr-" + name)
        os.makedirs(cd_, exist_ok=True)
        with open(os.path.join(cd_, "meta.json"), "w") as f:
            json.dump({"config": difftest.Config(["false"], gen_slice.parse_features("+fnptr"), "small", 10, [], None, d,
                                                 slice_argv=[sh], runtime="none").to_json(),
                       "result": {"class": "cut-compile-fail"}}, f)
        return difftest.make_checker(os.path.join(cd_, "meta.json"), d)
    mark = os.path.join(d, "fnptr-checker-ran")
    chka = fnptr_case("accept", "#!/bin/sh\nexit 0\n")
    chkx = fnptr_case("reject", "#!/bin/sh\n: > '%s'\nfor a; do f=$a; done\n"
                      "echo \"$f:1:1: error: refused [slice.type]\" >&2\nexit 1\n" % mark)
    t("reducer: a +fnptr case's interestingness test follows its configured slice check: true when it accepts, "
      "false when it rejects",
      chka(os.path.join(d, "fnunproto.c")) is True
      and chkx(os.path.join(d, "fnunproto.c")) is False and os.path.exists(mark))
    def reduce_status(case):
        e = io.StringIO()
        with contextlib.redirect_stderr(e):
            r = difftest.cmd_reduce(type("A", (), {"case": case, "reducer": None})())
        return r, e.getvalue()
    rs, rerr = reduce_status(cds)
    t("reducer: difftest.py reduce refuses a lexical +strinit case with status 2, no traceback",
      rs == 2 and "not reduced" in rerr)
    cfgvr = difftest.Config(["gcc"], gen_slice.parse_features("+voidptr"), "small", 10, [], None, d,
                            slice_argv=["lean-cc"])
    t("reducer: a +voidptr case under the real slice check is reducible", cfgvr.lexical_unreducible() is None)
    cdr = os.path.join(d, "case-voidptr-real")
    os.makedirs(cdr, exist_ok=True)
    with open(os.path.join(cdr, "meta.json"), "w") as f:
        json.dump({"config": cfgvr.to_json(), "result": {"class": "cut-compile-fail"}}, f)
    t("reducer: a saved +voidptr case under the real slice check has an interestingness test",
      callable(difftest.make_checker(os.path.join(cdr, "meta.json"), d)))
    # Under a configured real check, membership asks that check, not the
    # lexical one, also for +voidptr (a stub check refuses the mixed-arm
    # cast the lexical check admits).
    saved_sc = harness.slice_check
    try:
        harness.slice_check = lambda argv, src: ("out", "x") if "(k ? &x : p)" in open(src).read() else ("in", "")
        t("membership: a +voidptr candidate under the real check is judged by it",
          difftest.membership(idc, cfgvr)[0] == "out")
    finally:
        harness.slice_check = saved_sc
    # The saved case's test hands each candidate to classify with the saved
    # real check (a stub classify records the checker it is given).
    seen = []
    saved_classify = difftest.classify
    try:
        difftest.classify = lambda path, cfg, work, want=None: (
            seen.append(list(cfg.slice_argv or [])) or
            {"class": "outside" if "(k ? &x : p)" in open(path).read() else want})
        chk = difftest.make_checker(os.path.join(cdr, "meta.json"), d)
        rt = wfile("rt.c", "int x;\nint main(void) { return *(int *)(void *)&x; }\n")
        t("reducer: the saved +voidptr case's test passes the saved real check to classify",
          chk(idc) is False and chk(rt) is True and seen == [["lean-cc"], ["lean-cc"]])
    finally:
        difftest.classify = saved_classify
    # `run --reduce` under the lexical check skips the reduction of a
    # +voidptr failure (a stub reducer records any call) and still writes
    # its summary.
    import argparse
    calls = []
    saved = (difftest.run_seed, difftest.reduce_with, difftest.Config.runtime_objs)
    try:
        difftest.run_seed = lambda seed, cfg, out_dir, keep: (seed, {"class": "cut-compile-fail", "why": "x"},
                                                              os.path.join(d, "case-stub"))
        difftest.reduce_with = lambda case, reducer: calls.append(case) or case
        difftest.Config.runtime_objs = lambda self: []
        outr = os.path.join(d, "run-voidptr")
        args = argparse.Namespace(seeds="0:1", features="+voidptr", out=outr, sanitize="off", slice="off",
                                  slice_check=None, cc="gcc", size="small", timeout=1.0, interp=None,
                                  no_deliver=True, jobs=1, keep=False, reduce=True, reduce_max=3,
                                  reducer="builtin")
        runlog = io.StringIO()
        try:
            with contextlib.redirect_stdout(runlog):
                rc = difftest.cmd_run(args)
        except SystemExit as e:
            rc = e.code
        with open(os.path.join(outr, "summary.json")) as f:
            summ = json.load(f)
        t("run --reduce: a lexical +voidptr failure is not reduced, the run fails, and the summary is written",
          rc == 1 and calls == [] and summ["reduced"] == [] and summ["failed_seeds"] == [0]
          and summ["slice_check"] == "lexical" and "seed 0 not reduced" in runlog.getvalue())
    finally:
        difftest.run_seed, difftest.reduce_with, difftest.Config.runtime_objs = saved

    # --- The reducer's interestingness script quotes its paths.
    meta = os.path.join(d, "a dir; with $pace", "meta.json")
    line = [ln for ln in reducer.interestingness_script(meta).splitlines() if ln.startswith("exec ")][0]
    t("reducer script: paths with spaces and metacharacters stay single arguments",
      shlex.split(line)[1:] == [sys.executable, "-I", reducer.DIFFTEST, "check", "--meta", meta, "prog.c"])

    # --- The generator: the slice's features, no function pointers, and
    #     a fresh budget for every top-level call.
    texts = [gen_slice.generate(s, size=z) for s in range(40) for z in ("small", "medium")]
    t("generator: default programs have no function pointers",
      not any(re.search(r"\(\*\w+\)\(", x) or "dt_apply" in x for x in texts))
    for what, pat in (("arrays", r"\w+\[dt_idx\("), ("pointer arithmetic", r"\(\w+ \+ \d+\)"),
                      ("compound assignment", r" (\+|-|&|\||\^)= "), ("++/--", r"(\+\+|--)\w|\w(\+\+|--)"),
                      ("callbacks from the environment", r"dt_call_unit\(")):
        n = sum(1 for x in texts if re.search(pat, x))
        t(f"generator: {what} occur in default programs ({n} of {len(texts)})", n >= len(texts) // 4)
    ok = True
    for x in texts:
        nf = len(re.findall(r"^(?:static )?(?:int |void |int \*)f\d+\(.*\) \{$", x, re.M))
        body = x[x.index("int main(void) {"):].splitlines()
        resets = [k for k, ln in enumerate(body) if ln == "  dt_budget = 500;"]
        called = {re.match(r"^  (?:dt_out\(\*?)?(f\d+)\(", body[k + 1]).group(1) for k in resets[:-1]
                  if re.match(r"^  (?:dt_out\(\*?)?(f\d+)\(", body[k + 1])}
        ok = ok and len(resets) == nf + 1 and called == {f"f{i}" for i in range(nf)}
    t("generator: main resets the call budget before every top-level call", ok)
    t("generator: default programs have no do, for, break or continue",
      not any(re.search(r"\b(do|for|break|continue)\b", x) for x in texts))
    loops = [gen_slice.generate(s, gen_slice.parse_features("+loops"), "medium") for s in range(40)]
    for what, pat in (("do-while", r"\} while \("), ("for with a step", r"for \(; .*; lc\d+ = lc\d+ - 1\)"),
                      ("for (;;)", r"for \(;;\)"), ("break", r"^\s+break;"), ("continue", r"^\s+continue;")):
        n = sum(1 for x in loops if re.search(pat, x, re.M))
        t(f"generator: {what} occurs with +loops ({n} of {len(loops)})", n >= len(loops) // 4)
    t("lexical slice check: +loops programs are in the first slice",
      all(not check_slice.check(x, ()) for x in loops))
    t("generator: default programs have no switch, case or default",
      not any(re.search(r"\b(switch|case|default)\b", x) for x in texts))
    sws = [gen_slice.generate(s, gen_slice.parse_features("+switch,+loops"), "medium") for s in range(40)]
    for what, pat in (("switch", r"^\s+switch \("), ("case", r"^\s+case -?\d+: \{"), ("default", r"^\s+default: \{"),
                      ("break after a label's block", r"^\s+\}\n\s+break;")):
        n = sum(1 for x in sws if re.search(pat, x, re.M))
        t(f"generator: {what} occurs with +switch ({n} of {len(sws)})", n >= len(sws) // 4)
    t("generator: with +switch, a label is followed by a block (no declaration a jump could pass)",
      all(re.match(r"^\s+(case -?\d+|default): \{$", ln) for x in sws for ln in x.splitlines()
          if re.match(r"^\s+(case|default)\b", ln)))
    t("lexical slice check: +switch programs are in the first slice",
      all(not check_slice.check(x, ()) for x in sws))
    t("generator: default programs have no goto",
      not any(re.search(r"\bgoto\b", x) for x in texts))
    gts = [gen_slice.generate(s, gen_slice.parse_features("+goto,+switch,+loops"), "medium") for s in range(40)]
    goto_back = ("a backward goto (its label on a block, its counter decremented first)",
                 r"^\s+(L\d+): \{\n\s+gc\d+ = gc\d+ - 1;\n(?:.*\n)*?\s+goto \1;")
    # Issue #123: the closing brace is the one of the block the jump
    # leaves: the first line after the goto at that block's indentation
    # (every line between is deeper), followed by the sibling's opening
    # brace and the label at the same indentation.
    goto_sib = ("a forward goto into the start of a sibling block",
                r"^( +)(?:\S.* )?\{\n(?:\1 +\S.*\n)*?\1 +goto (L\d+);\n(?:\1 +\S.*\n)*?\1\}\n\1\{\n\1\2: ;$")
    sib_ok = "    {\n      if (y) {\n        goto L1;\n      }\n      z = 1;\n    }\n    {\n    L1: ;\n"
    # A label in a child block of the goto's own block: no block is left.
    sib_child = ("    {\n      goto L1;\n      if (y) {\n        z = 1;\n      }\n      {\n      L1: ;\n      }\n"
                 "    }\n")
    t("generator: the sibling-goto pattern ties the closing brace to the block the jump leaves",
      re.search(goto_sib[1], sib_ok, re.M) is not None and re.search(goto_sib[1], sib_child, re.M) is None)
    for what, pat in (goto_back, goto_sib,
                      # Issue #87: the variant of #78, with locals in the
                      # shared block, in the block the jump leaves (before
                      # it) and in the one it enters (after the label);
                      # the pattern above also matches the plain form.
                      ("a forward goto between sibling blocks with locals in the shared, source and destination blocks",
                       r"^(\s+)\{\n\1  int .*;\n\1  \{\n\1    int .*;\n\1    if \(.*\) \{\n\1      goto (L\d+);\n"
                       r"(?:.*\n)*?\1  \}\n\1  \{\n\1  \2: ;\n\1    int ")):
        n = sum(1 for x in gts if re.search(pat, x, re.M))
        t(f"generator: {what} occurs with +goto ({n} of {len(gts)})", n >= len(gts) // 4)
    # Issue #87: without nested declarations, the goto variants declare
    # nothing in a nested block but their own counters (gc, and lc of loops).
    gtn = [gen_slice.generate(s, gen_slice.parse_features("+goto,-nested"), "medium") for s in range(40)]
    # Issue #113: any declaration, pointers included (`int *p7 = ...`).
    # Issue #123: function-pointer locals too (`int (*fp7)(int, int) = f0;`).
    nested_decl = (r"^\s{4,}(?:_Bool|char|short|int|long|signed|unsigned|struct|union|const|volatile)\b"
                   r"(?:[\w *]*?[ *](?!gc\d|lc\d)\w+ *(?:=|;|\[)|[\w *]*?\(\*\w+\)\()")
    t("generator: the nested-declaration pattern sees pointer locals and skips counters",
      re.search(nested_decl, "    int *p7 = &x;", re.M) is not None
      and re.search(nested_decl, "      unsigned long x3;", re.M) is not None
      and re.search(nested_decl, "    int gc2 = 3;\n    int lc0 = 4;", re.M) is None
      and re.search(nested_decl, "    int (*fp7)(int, int) = f0;", re.M) is not None
      and re.search(nested_decl, "  int (*fp7)(int, int) = f0;", re.M) is None)
    t("generator: +goto,-nested declares nothing in a nested block but counters",
      not any(re.search(nested_decl, x, re.M) for x in gtn))
    # The void-pointer round trips (#221) declare their pointers in a block
    # of their own only with nested declarations.
    gvn = [gen_slice.generate(s, gen_slice.parse_features("+voidptr,-nested"), "large") for s in range(20)]
    gvy = [gen_slice.generate(s, gen_slice.parse_features("+voidptr"), "large") for s in range(20)]
    vp_decl = r"(?:^|[{;])\s*void\s*\*\s*\w+\s*[=;]"
    back = r"\bint\s*\*\s*\w+\s*=\s*vp\d+\s*;"
    t("generator: the void-pointer declaration pattern sees any spacing and line",
      re.search(vp_decl, "  {\n    void *vp3 = &x;", re.M) is not None
      and re.search(vp_decl, "    { void*vp3=&x;", re.M) is not None
      and re.search(vp_decl, "    x = *(int *)(void *)&g;", re.M) is None
      and re.search(vp_decl, "    void *vp3;", re.M) is not None
      and re.search(back, "int *q = vp3;") is not None and re.search(back, "int *p9 = x2;") is None)
    t("generator: +voidptr,-nested declares no void-pointer locals, nor converts one back implicitly"
      " (and +voidptr does both, and both convert through void *)",
      not any(re.search(vp_decl, x, re.M) for x in gvn) and not any(re.search(back, x) for x in gvn)
      and any(re.search(vp_decl, x, re.M) for x in gvy) and any(re.search(back, x) for x in gvy)
      and any("(void *)&" in x for x in gvn))
    t("generator: +voidptr stores through a converted pointer, with and without nested declarations",
      any(re.search(r"^\s*\*\(int \*\)\(void \*\)&\w+ = ", x, re.M) for x in gvn)
      and any(re.search(r"\*\(int \*\)vp\d+ = ", x) for x in gvy))
    # The feature combination the real-intake and differential sweeps of
    # quick.sh submit (+voidptr,+loops,+switch) keeps its conversions.
    gvc = {z: [gen_slice.generate(s, gen_slice.parse_features("+voidptr,+loops,+switch"), z) for s in range(20)]
           for z in ("small", "medium", "large")}
    t("generator: +voidptr,+loops,+switch programs convert through void * (small, medium and large)",
      sum("(void *)" in x for x in gvc["small"]) >= 5
      and all("(void *)" in x for z in ("medium", "large") for x in gvc[z]))
    t("generator: +voidptr,-nested reads through a converted pointer",
      any(re.search(r"^\s*\w+ = \*\(int \*\)\(void \*\)&\w+;", x, re.M) for x in gvn))
    t("generator: with nested declarations, a void-pointer local, its conversion back and its use share a block of their own",
      any(re.search(r"^\s*\{ void \*(vp\d+) = &\w+; int \*(ip\d+) = \1; \w+ = \*\2; \}$", x, re.M) for x in gvy))
    # Issue #123: with +fnptr, the function-pointer locals stay at the top
    # of the function too (with nested declarations, some are nested).
    gtf = [gen_slice.generate(s, gen_slice.parse_features("+goto,-nested,+fnptr"), "medium") for s in range(40)]
    gtfn = [gen_slice.generate(s, gen_slice.parse_features("+goto,+fnptr"), "medium") for s in range(40)]
    fp_decl = r"^ +int \(\*fp\d+\)\(int, int\) = "
    # Issue #132: the control asks for a nested function-pointer local
    # (literal spaces, so the indentation is on the declaration's line).
    nested_fp = r"^ {4,}int \(\*fp\d+\)\(int, int\) = "
    t("generator: +goto,-nested,+fnptr declares function-pointer locals, none in a nested block"
      " (and +goto,+fnptr nests some)",
      any(re.search(fp_decl, x, re.M) for x in gtf) and not any(re.search(nested_decl, x, re.M) for x in gtf)
      and any(re.search(nested_fp, x, re.M) for x in gtfn))
    # Issue #113: the gate on nested is the sibling variant's only; the
    # other goto forms remain without nested declarations.
    for what, pat in (goto_back, goto_sib):
        n = sum(1 for x in gtn if re.search(pat, x, re.M))
        t(f"generator: {what} occurs with +goto,-nested ({n} of {len(gtn)})", n >= len(gtn) // 4)
    t("lexical slice check: +goto programs are in the first slice",
      all(not check_slice.check(x, ()) for x in gts))
    t("generator: default programs have no builtins", not any("__builtin_" in x for x in texts))
    bits = [gen_slice.generate(s, gen_slice.parse_features("+bits"), "medium") for s in range(40)]
    for what, pat in (("popcount", r"__builtin_popcount"), ("clz", r"__builtin_clzl?l?\("),
                      ("ctz", r"__builtin_ctzl?l?\("), ("bswap", r"__builtin_bswap(16|32|64)\(")):
        n = sum(1 for x in bits if re.search(pat, x))
        t(f"generator: {what} occurs with +bits ({n} of {len(bits)})", n >= len(bits) // 4)
    t("lexical slice check: +bits programs are in the first slice with --allow bits, and refused without",
      all(not check_slice.check(x, ("bits",)) for x in bits)
      and all(check_slice.check(x, ()) for x in bits if "__builtin_" in x))
    big = [gen_slice.generate(s, gen_slice.parse_features("+bits,+loops,+switch"), "large") for s in (27, 61, 95)]
    t(f"generator: at most {gen_slice.BITS_CAP} byte swaps and bit counts in a unit (seed 27 had 29, issue #92)",
      all(len(re.findall(r"__builtin_", x)) <= gen_slice.BITS_CAP for x in big)
      and len(re.findall(r"__builtin_", big[0])) == gen_slice.BITS_CAP)
    t("difftest: +bits allows the builtins in the lexical check",
      difftest.Config(["gcc"], gen_slice.parse_features("+bits"), "small", 10, [], None, d).lexical_allow() == ("bits",))
    strs = [gen_slice.generate(s, gen_slice.parse_features("+strinit"), "medium") for s in range(40)]

    def lit_units(text):
        # The code units of a run of generated literals, counted
        # independently of check_slice: one per character, octal escape
        # (three digits) or hex escape (two).
        return sum(len(re.findall(r'\\[0-7]{3}|\\x[0-9a-fA-F]{2}|[^\\]', m)) for m in re.findall(r'"([^"]*)"', text))

    decls = [(m.group(1), m.group(2), m.group(3), lit_units(m.group(4)))
             for x in strs for m in re.finditer(r"^\s*(?:static )?((?:unsigned )?char) (s[0-9]+)\[([0-9]*)\] = (.*);$", x, re.M)]
    def bound_kind(n, u):
        return "[]" if n == "" else "null dropped" if int(n) == u else "null fits exactly" if int(n) == u + 1 \
            else "zero fill"
    # Each (element type, bound kind) pair, counted separately.
    kinds = {(ty, k): sum(1 for t2, _, n, u in decls if t2 == ty and bound_kind(n, u) == k)
             for ty in ("char", "unsigned char") for k in ("[]", "null dropped", "null fits exactly", "zero fill")}
    for what, pat in (("a hex escape", r"\\x[0-9a-f]{2}\"\""), ("an octal escape", r"\\[0-7]{3}"),
                      ("sizeof of a literal", r"sizeof \""), ("a read of an initialised array", r"s[0-9]+\[dt_idx\(")):
        n = sum(1 for x in strs if re.search(pat, x))
        t(f"generator: {what} occurs with +strinit ({n} of {len(strs)})", n >= len(strs) // 4)
    t(f"generator: +strinit declares char and unsigned char arrays, each with each bound kind ({kinds})",
      all(v >= 1 for v in kinds.values())
      and all(n == "" or int(n) >= u for _, _, n, u in decls))
    t("generator: default programs have no string literals", not any('"' in x.split("*/", 1)[1] for x in texts))
    t("lexical slice check: --allow strinit admits the +strinit programs, and the check without it refuses them",
      all(not check_slice.check(x, ("strinit",)) for x in strs) and all(check_slice.check(x, ()) for x in strs))
    # The fallback matches the generator's forms token by token and refuses
    # the rest, lean-cc's acceptances included (docs/TESTING.md).
    t("lexical slice check: --allow strinit takes the generator's forms",
      not any(check_slice.check(x, ("strinit",)) for x in (
          "char a[] = \"ok\";\n", "char a[2] = \"ok\";\n", "unsigned char a[9] = \"\\377\\x41\"\"z\";\n",
          "static char a[] = \"\";\n", "int f(void) { char a[3] = \"a\" \"b\"; return a[0]; }\n",
          "int g(int a, int b); int f(void) { return g(sizeof \"ab\", 1); }\n",
          "int g(int a, int b); int f(void) { int a[2] = {g(sizeof \"ab\", 1), 2}; return a[0]; }\n")))
    t("lexical slice check: --allow strinit counts each escape as one unit and sums the units of adjacent literals",
      not any(check_slice.check(x, ("strinit",)) for x in (
          "char a[2] = \"\\377\" \"\\x41\";\n", "char a[3] = \"\\101\\x42\"\"c\";\n", "char a[1] = \"\\x41\";\n"))
      and all(bool(check_slice.check(x, ("strinit",))) for x in (
          "char a[1] = \"\\377\" \"\\x41\";\n", "char a[2] = \"\\101\\x42\"\"c\";\n", "char a[1] = \"\\101b\";\n")))
    # The hex escape's boundary: exactly two digits, then the literal's end
    # (`"\x041"` is one escape in C, 6.4.4.4, outside the generator's form).
    t("lexical slice check: --allow strinit takes a two-digit final hex escape and refuses a three-digit one",
      not check_slice.check("char a[] = \"\\x41\"\"F\";\n", ("strinit",))
      and bool(check_slice.check("char a[] = \"\\x041\";\n", ("strinit",))))
    t("lexical slice check: --allow strinit refuses every other use of a literal, char, unsigned and sizeof",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "char a[1] = \"ok\";\n", "char a[] = \"\\400\";\n", "char a[] = \"\\x4\";\n", "char a[] = \"\\n\";\n",
          "char a[0] = \"\";\n", "char a[10000] = \"x\";\n", "char a[01] = \"x\";\n", "char a[] = {\"x\"};\n",
          "char a[] = \"x\", b;\n", "char *a = \"x\";\n", "signed char a[] = \"x\";\n", "extern char a[] = \"x\";\n",
          "char a[] = L\"x\";\n", "char a[] = u8\"x\";\n", "char a[] = (\"x\");\n", "char a[] = 'x';\n",
          "int f(void) { static char a[] = \"x\"; return a[0]; }\n",
          "int f(void) { for (char a[] = \"x\";;) break; return 0; }\n",
          "int f(void) { return \"hi\"[0]; }\n", "int f(void) { return sizeof \"ab\"; }\n",
          "int g(int a, int b); int f(void) { return g(sizeof \"ab\"[0], 1); }\n",
          "int g(int a); int f(void) { return g(sizeof \"ab\"); }\n",
          "int g(int a, int b, int c); int f(void) { return g(1, sizeof \"ab\", 2); }\n",
          "int g(int a, int b); int a[g(sizeof \"x\", 1)];\n",
          "int g(int a, int b) { return a + b; } int a[] = { 0 && g(sizeof \"x\", 1) };\n",
          "int g(int a, int b) { return a + b; }\nint *p = (int[]){0 && g(sizeof \"x\", 1)};\n",
          "int f(int x) { return (unsigned char)x; }\n", "int f(void) { char c = 1; return c; }\n")))
    t("lexical slice check: a compound literal's braces at file scope are no function body, also under ints",
      bool(check_slice.check("int g(int a, int b) { return a + b; }\nint n = sizeof (int[]){0 && g(sizeof \"x\", 1)};\n",
                             ("ints", "strinit"))))
    # The allowances are independent: ints alone admits no literal, and
    # both together admit the strinit forms.
    sd = "int g(int a, int b); char a[] = \"ok\"; int f(void) { return g(sizeof \"ab\", 1); }\n"
    t("lexical slice check: --allow ints alone refuses the strinit forms, ints,strinit takes them",
      bool(check_slice.check(sd, ("ints",))) and not check_slice.check(sd, ("ints", "strinit")))
    # fnptr and strinit together (Codex round 15 on #782): the generated
    # +fnptr,+strinit programs, with dt_apply's prototype and function-
    # pointer locals, keep the strinit forms; a block-scope function
    # declaration, or a function-pointer declarator of another shape, is
    # still refused under both allowances.
    fs = [gen_slice.generate(s_, gen_slice.parse_features("+fnptr,+strinit,+loops,+switch"), "medium") for s_ in range(30)]
    fsd = "char a[] = \"ok\"; int f(void) { "
    t("lexical slice check: --allow fnptr,strinit admits the +fnptr,+strinit programs, function-pointer locals among them",
      all(not check_slice.check(x, ("fnptr", "strinit")) for x in fs) and any("int (*fp" in x for x in fs)
      and all(bool(check_slice.check(fsd + x, ("fnptr", "strinit"))) for x in (
          "int g(int a); return sizeof \"ab\"; }\n",
          "int (*fp)(int) = 0; return sizeof \"ab\"; }\n",
          "int (*fp)(int, int, int) = 0; return sizeof \"ab\"; }\n")))
    # Headers beyond the generator's give no function body (valid C, so
    # counted: the sizeof form there is refused).
    g2 = "int g(int a, int b); "
    t("lexical slice check: --allow strinit takes sizeof LIT only after the generator's whole headers",
      all(bool(check_slice.check(x, ("ints", "const", "strinit"))) for x in (
          g2 + "unsigned int f(void) { return g(sizeof \"ab\", 1); }\n",
          g2 + "long int *f(long int *p) { g(sizeof \"ab\", 1); return p; }\n",
          g2 + "const int f(void) { return g(sizeof \"ab\", 1); }\n"))
      and not check_slice.check("static int f(void) { return 0; }\n" + g2
                                + "int *h(int *p) { g(sizeof \"ab\", 1); return p; }\n", ("strinit",)))
    # Under ints, `signed` is allowed and the literal check refuses the
    # array; under const, `const` is allowed and the `char` keyword and
    # literal checks refuse it (`strinit_ok` takes no `const char`).
    t("lexical slice check: strinit refuses signed char and const char arrays with ints and const allowed",
      bool(check_slice.check("signed char a[] = \"x\";\n", ("ints", "strinit")))
      and not check_slice.check("signed char a[2];\n", ("ints", "strinit"))
      and bool(check_slice.check("const char a[] = \"x\";\n", ("const", "strinit")))
      and not check_slice.check("const int a = 1;\n", ("const", "strinit")))
    # A line splice (C17 5.1.1.2p1, a backslash then a newline; gcc also
    # splices with spaces or tabs between them) would hide a token from gcc
    # that the physical-line tokenizer sees: such a unit gets no strinit
    # allowance.
    t("lexical slice check: --allow strinit takes nothing from a unit with a line splice",
      all(bool(check_slice.check(x, al)) for x, al in (
          ("int main(void) { // open \\\n}\nstatic char a[] = \"x\";\nreturn a[0] != 120;\n}\n", ("strinit",)),
          ("const // t \\ \n;\nchar a[] = \"x\";\n", ("const", "strinit")),
          ("char a[] = \"x\" // t \\\n;\n, b;\n", ("strinit",)),
          ("int g(int n); int f(void) { return g(sizeof \"ab\" // s \\\n, 1\n); }\n", ("strinit",)),
          ("char a[] = \"x\"; // t \\\r", ("strinit",)))))
    # gcc splices a backslash, a NUL and a newline: any NUL withholds the
    # allowance (PLAIN_BYTES).
    t("lexical slice check: --allow strinit takes nothing from a unit with a NUL byte",
      bool(check_slice.check("int main(void) { // c \\\x00\n}\nstatic char a[] = \"x\";\nreturn a[0] != 120;\n}\n",
                             ("strinit",))))
    # The sizeof form's function header has the generator's parameter
    # lists only: not `()` (no prototype) nor GNU forward declarations.
    t("lexical slice check: the sizeof form needs a header with the generator's parameters",
      all(bool(check_slice.check("int g(int a, int b) { return a + b; }\n" + x, ("strinit",))) for x in (
          "int main() { return g(sizeof \"x\", 1) != 3; }\n",
          "int f(int n; int a[n], int n) { return g(sizeof \"x\", 1); }\n"))
      and not check_slice.check("int g(int a, int b) { return a + b; }\n"
                                "static int *h(int x0, int *x1) { return x1 + g(sizeof \"x\", x0); }\n", ("strinit",)))
    # The byte allowlist (PLAIN_BYTES): printable ASCII, newline and tab
    # only; any other byte withholds the allowance, wherever it is.
    t("lexical slice check: --allow strinit takes nothing from a unit with a byte outside printable ASCII, newline and tab",
      all(bool(check_slice.check("char a[] = \"x\"; // c" + b + "\n", ("strinit",)))
          for b in ("\r", "\x00", "\f", "\v", "\x7f", "\x01", "\u00e9"))
      and bool(check_slice.check("char a[] = \"x\" // c\r, b[2]\n;\n", ("strinit",)))
      and not check_slice.check("char a[] = \"x\";\t// c\n", ("strinit",)))
    # The header allowlist (headers_ok): every file-scope function declarator is
    # one the generator writes; a prototype with an unnamed parameter, an
    # old-style or grouped declarator, or another return type, is not.
    t("lexical slice check: --allow strinit takes nothing from a unit with a header the generator does not write",
      all(bool(check_slice.check(x + "char a[] = \"x\";\n", ("strinit",))) for x in (
          "int h(int);\n", "int h();\n", "int (h)(void);\n", "int h(x) int x; { return x; }\n",
          "int *h(int *p, int);\n"))
      and not check_slice.check("int h(int x, int *p);\nstatic void k(void);\nint *m(int *const q, const int r);\n"
                                "char a[] = \"x\";\n", ("strinit", "const")))
    # A nested definition (GNU C) would take main's header: refused, the
    # unit given no strinit allowance (not refused for the unrelated
    # forms: a block, a control statement, a call).
    t("lexical slice check: --allow strinit takes nothing from a unit with a nested function definition",
      bool(check_slice.check("int g(int a, int b) { return a + b; }\nint main(void) { unsigned int h(void) "
                             "{ return g(sizeof \"ab\", 1); } return h() != 4; }\n", ("ints", "strinit")))
      and bool(check_slice.check("int g(int a, int b) { return a + b; }\nint main(void) { int h(x) int x; "
                                 "{ return g(sizeof \"ab\", x); } return h(1) != 4; }\n", ("strinit",)))
      and all(bool(check_slice.check("int g(int a, int b) { return a + b; }\nint main(void) { int a[2] = {0, 1}; "
                                     + x + " return 0; }\n", ("strinit",))) for x in (
          "int (f(void)) { char s[] = \"x\"; return g(sizeof \"x\", s[0]); }",
          "int (f(x)) int x; { char s[] = \"x\"; return g(sizeof \"x\", s[0]); }",
          "int (*f(void))[2] { char s[] = \"x\"; a[0] = g(sizeof \"x\", s[0]); return &a; }",
          "int (*f(x))[2] int x; { char s[] = \"x\"; a[0] = g(sizeof \"x\", s[0]); return &a; }",
          "int *(h(void)) { char s[] = \"x\"; a[0] = g(sizeof \"x\", s[0]); return &a[0]; }",
          "int *(h(x)) int x; { char s[] = \"x\"; a[0] = g(sizeof \"x\", s[0]); return &a[0]; }",
          "int *(*h(void))[2] { char s[] = \"x\"; a[0] = g(sizeof \"x\", s[0]); return 0; }",
          "int h(void) { return g(sizeof \"x\", 1); }", "int h() { return g(sizeof \"x\", 1); }"))
      and not check_slice.check("int g(int a, int b) { return a + b; }\nint main(void) { int n = 1; "
                                "if (n) { n = g(sizeof \"ab\", n); } while (n > 9) { n--; } { n++; } "
                                "return g(n, 0) != 4; }\n", ("strinit",)))
    # nested_def's specifiers are its own: the base check's cast test
    # (DECL_KEYWORDS) still refuses a storage class after `int`.
    t("lexical slice check: the base check still refuses `int extern (f)(void)` as a cast",
      [m for _, m in check_slice.check("int extern (f)(void); int f(void) { return 0; } "
                                       "int main(void) { return f(); }\n", ())] == ["cast"])
    # The header allowlist's other parts: a declarator after an
    # initialiser at file scope, a function declaration in a body, and
    # parameter or return spellings the generator does not write.
    P = "char s[] = \"x\"; int main(void) { return s[0] != 120; }\n"
    t("lexical slice check: --allow strinit takes nothing from a unit with a header spelling the generator does not write",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int n = 0, f(int);\n" + P, ("strinit",)), ("int n[1] = {0}, f(int);\n" + P, ("strinit",)),
          ("int main(void) { int f(int); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int main(void) { int (f)(void); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int main(void) { extern int f(int); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int main(void) { int n = 0, f(int); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int f(_Bool b) { return b; }\n" + P, ("ints", "const", "strinit")),
          ("int f(const char b) { return b; }\n" + P, ("ints", "const", "strinit")),
          ("int f(int *restrict p) { return *p; }\n" + P, ("ints", "const", "strinit")),
          ("int f(const int *const p) { return *p; }\n" + P, ("ints", "const", "strinit")),
          ("char f(void) { return 0; }\n" + P, ("ints", "strinit")),
          ("int main(void) { L: int f(int); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int main(void) { switch (1) { default: int f(int); } char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int main(void) { int n[1] = {0}, f(int); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int main(void) { int n = ({ int f(int); 0; }); char s[] = \"x\"; return s[0] != 120; }\n", ("strinit",)),
          ("int g(int a, int b, int c, int d, int e, int f, int h, int i, int j) { return a; }\n" + P, ("strinit",)),
          ("static char f(void) { return 0; }\n" + P, ("ints", "strinit")),
          ("static char f(int *p) { return 0; }\n" + P, ("ints", "strinit")),
          ("static int f(unsigned long n, const int *restrict p);\n" + P, ("const", "ints", "strinit"))))
      and not check_slice.check("static char f(int x, unsigned long y) { return x; }\n"
                                "static int dt_csum(const int *restrict a, const int *restrict b) { return *a + *b; }\n"
                                "int dt_mix8(int a, int b, int c, int d, int e, int f, int g, int h);\n"
                                "char s[] = \"x\"; int main(void) { int a = 1, b = (a + 2); int c[2] = {a, b}; "
                                "return s[0] != 120 + c[0]; }\n", ("ints", "const", "strinit")))
    # The generator writes its narrow-integer and const helpers only as
    # definitions: a prototype of those shapes gets no allowance.
    t("lexical slice check: --allow strinit takes nothing from a prototype of a definition-only helper shape",
      all(bool(check_slice.check(x + P, ("ints", "const", "strinit"))) for x in (
          "static char f(int x);\n", "static int f(char x);\n", "static int f(const int *p);\n",
          "static int f(const int *restrict a, const int *restrict b);\n"))
      and not check_slice.check("static char f(int x) { return x; }\nstatic int g(char x) { return x; }\n"
                                "static int h(const int *p) { return *p; }\n" + P, ("ints", "const", "strinit")))
    # An earlier visible declaration with a known bound would give a
    # file-scope `NAME[]` that bound (C17 6.2.7p3, p4); the fallback conservatively withholds the
    # allowance for any other declarator of the name (a later one, a
    # block-scope one, one after a compound literal), see
    # `check_slice.declarators`. Uses in calls and initialisers, and
    # parameter names, do not count.
    M = " int main(void) { return a[0]; }\n"
    t("lexical slice check: --allow strinit takes nothing from a file-scope NAME[] with a second declarator "
      "check_slice.declarators recognises",
      all(bool(check_slice.check(x + M, ("ints", "strinit"))) for x in (
          'char a[8]; char a[] = "ab";', 'extern char a[8]; char a[] = "ab";',
          'static char a[8]; static char a[] = "ab";', 'unsigned char a[8]; unsigned char a[] = "ab";',
          'extern unsigned char a[1]; unsigned char a[] = "ab";', 'char x, a[8]; char a[] = "ab";',
          'int b[1] = {0}; char x = 0, a[8]; char a[] = "ab";', 'char a[] = "ab"; char a[8];',
          'char (a)[8]; char a[] = "ab";', 'int f(void) { extern char a[8]; return 0; } char a[] = "ab";',
          'int f(void) { extern char x, a[8]; return 0; } char a[] = "ab";',
          'char a[] = "ab"; int f(void) { extern char b[sizeof (int){0}], a[]; return 0; }',
          'char a[] = "ab"; int f(void) { int t = sizeof (int){0}, a = 1; return t + a; }'))
      and not check_slice.check('char a[] = "ab"; int g(int x, int y) { return x; } int main(void) { '
                                'int n = g(1, a[0]); int m[2] = {n, a[1]}; return g(n, a[1]) * (a[0]); }\n',
                                ("ints", "strinit"))
      and not check_slice.check('char a[3] = "ab"; char a[3];' + M, ("ints", "strinit"))
      and not check_slice.check('int g(int a, int b); char a[] = "ab";' + M, ("ints", "strinit")))
    # GNU type spellings that are not `__` keywords start a declaration
    # too (see `block_fn_decl` and `declarators`): a block prototype so
    # spelled withholds the allowance from the unit, and a shadow of an
    # unsized file-scope array from that array.
    t("lexical slice check: --allow strinit takes nothing from a _FloatN block prototype, nor an unsized "
      "file-scope array from a _FloatN shadow",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int main(void) { _Float32 helper(int x); char s[] = \"x\"; return s[0] != 120; }\n",
          "char a[] = \"x\"; int main(void) { _Float64x a = 0; return a != 0; }\n")))
    # A trigraph (C17 5.2.1.1, replaced under -std=c17 or -trigraphs):
    # `??/` is a backslash, so it splices the comment's line and hides the
    # `}` after it. Any trigraph withholds the allowance.
    t("lexical slice check: --allow strinit takes nothing from a unit with a trigraph",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "char a[] = \"x\"; // ??/\n",
          "int main(void) { // ??/\n}\nstatic char a[] = \"x\";\nreturn a[0] != 120;\n}\n")))
    # A digraph brace (C17 6.4.6p3) would misplace the function bodies:
    # a unit with any digraph gets no strinit allowance.
    t("lexical slice check: --allow strinit takes nothing from a unit with a digraph",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int main(void) <% ; static char s[] = \"x\"; return s[0] != 120; %>\n",
          "int g(int a, int b) { return a + b; %> int a[] = {0 && g(sizeof \"x\", 1)};\n")))
    # Explicit null units count; the largest bound; the keyword refusals
    # each without a literal.
    t("lexical slice check: --allow strinit counts explicit null units, takes a four-digit bound, and refuses "
      "sizeof and unsigned elsewhere",
      not check_slice.check("char a[1] = \"\\000\";\nchar b[9999] = \"\\000\";\n", ("strinit",))
      and bool(check_slice.check("char a[1] = \"\\000\\x00\";\n", ("strinit",)))
      and bool(check_slice.check("int f(void) { return sizeof 0; }\n", ("strinit",)))
      and bool(check_slice.check("unsigned n = 0;\n", ("strinit",))))
    # CPU time, not wall-clock: a descheduled process does not fail it.
    t("lexical slice check: a large run of adjacent literals and many declarations (smoke test, CPU time)",
      (lambda t0: not check_slice.check("char a[] = " + " ".join(["\"a\""] * 20000) + ";\n", ("strinit",))
       and not check_slice.check("".join(f"char a{i}[] = \"x\";\n" for i in range(20000)), ("strinit",))
       and time.process_time() - t0 < 10)(time.process_time()))

    def want_of(n):
        return list(range(n)) if n <= 16 else list(range(8)) + list(range(n - 8, n))

    def str_obs_ok(x):
        # Every string array's observations are exactly its expected
        # elements, nowhere else: a local's right after its declaration, a
        # global's in the final run of observations before `return`.
        lines = x.splitlines()
        ret = lines.index("  return dt_finish();")
        k = ret
        while k > 0 and re.match(r"^  dt_out\(", lines[k - 1]):
            k -= 1
        for i, ln in enumerate(lines):
            m = re.match(r"^( *)(?:static )?(?:unsigned )?char (s[0-9]+)\[([0-9]*)\] = (.*);$", ln)
            if not m:
                continue
            n = int(m.group(3)) if m.group(3) else lit_units(m.group(4)) + 1
            want = [f"{m.group(1) or '  '}dt_out({m.group(2)}[{j}]);" for j in want_of(n)]
            # The constant-subscript reads (generated expressions read
            # through `dt_idx`).
            reads = [j for j, l2 in enumerate(lines) if re.match(rf"^\s*dt_out\({m.group(2)}\[[0-9]+\]\);$", l2)]
            if m.group(1):
                if [lines[j] for j in reads] != want or reads != list(range(i + 1, i + 1 + len(want))):
                    return False
            elif [lines[j] for j in reads] != want or not all(k <= j < ret for j in reads):
                return False
        return True
    t("generator: +strinit gives each selected element of every string array (units, null, zero fill) one dedicated "
      "constant-subscript observation, a local's right after its declaration and a global's at the end of main",
      all(str_obs_ok(x) for x in strs)
      and sum(len(re.findall(r"^ +(?:unsigned )?char s", x, re.M)) for x in strs) > 40
      and sum(len(re.findall(r"^static (?:unsigned )?char s", x, re.M)) for x in strs) > 5
      and sum(len(re.findall(r"^(?:unsigned )?char s", x, re.M)) for x in strs) > 5)
    # The generator's string arrays have at most 16 elements: the
    # first-and-last-eight branch is tested directly.
    t("generator: observed takes every element up to 16, else the first and last eight",
      all(gen_slice.Gen.observed(None, type("V", (), {"size": n})()) == want_of(n) for n in range(1, 40))
      and gen_slice.Gen.observed(None, type("V", (), {"size": 17})()) == [0, 1, 2, 3, 4, 5, 6, 7] + list(range(9, 17)))
    noarr = [gen_slice.generate(s, gen_slice.parse_features("-arrays,+strinit"), "medium") for s in range(10)]
    t("generator: -arrays,+strinit still defines dt_idx for string subscripts, and gcc accepts the programs",
      all(re.search(r"\bs[0-9]+\[dt_idx\(", x) and "static int dt_idx(int i, int n) {" in x for x in noarr)
      and all(harness.run(["gcc", "-std=gnu17", "-fsyntax-only", *harness.REF_WERROR, write(os.path.join(d, f"noarr{k}.c"), x)])[0] == 0
              for k, x in enumerate(noarr)))
    t("difftest: +strinit allows string literals in the lexical check",
      difftest.Config(["gcc"], gen_slice.parse_features("+strinit"), "small", 10, [], None, d).lexical_allow() == ("strinit",))
    # A program the lexical fallback refuses under +strinit, though gcc
    # compiles it: out of the slice in a run, never a reduction target.
    cfgs = difftest.Config(["gcc"], gen_slice.parse_features("+strinit"), "small", 10, [], None, d, deliver=False)
    lsrc = write(os.path.join(d, "lexstr.c"), "char *p = \"x\";\nint main(void) { return p[0] != 120; }\n")
    t("classify: under +strinit the lexical fallback's refusal is out-of-slice, and uninteresting to the reducer",
      difftest.classify(lsrc, cfgs, os.path.join(d, "w-lexstr"))["class"] == "out-of-slice"
      and difftest.classify(lsrc, cfgs, os.path.join(d, "w-lexstr2"), want="disagree")["class"] == "out-of-slice")
    # The generated run's membership forwards the feature's allowance: a
    # +strinit program is in the slice under the lexical check with
    # +strinit, out of it without.
    gsrc = write(os.path.join(d, "genstr.c"), next(x for x in strs if '"' in x.split("*/", 1)[1]))
    cfgd = difftest.Config(["gcc"], gen_slice.parse_features(""), "small", 10, [], None, d, deliver=False)
    t("membership: the lexical check takes a +strinit program under +strinit and refuses it under the default features",
      difftest.membership(gsrc, cfgs)[0] == "in" and difftest.membership(gsrc, cfgd)[0] == "out")
    def quiet(f, *a):
        with contextlib.redirect_stdout(io.StringIO()):
            return f(*a)
    # Both file readers keep the file's line endings for the byte
    # allowlist: CRLF and a lone CR withhold the allowance, LF does not.
    crs = {e: open(os.path.join(d, f"le{len(e)}{ord(e[-1])}.c"), "w", newline="") for e in ("\n", "\r\n", "\r")}
    for e, fh in crs.items():
        fh.write("char s[] = \"x\";" + e + "int main(void) { return s[0] != 120; }" + e)
        fh.close()
    t("membership and the CLI: a CRLF or CR file gets no strinit allowance, an LF file does",
      [difftest.membership(fh.name, cfgs)[0] for fh in crs.values()] == ["in", "out", "out"]
      and [quiet(check_slice.main, ["--allow", "strinit", fh.name]) for fh in crs.values()] == [0, 1, 1])
    # A byte that is not UTF-8 (Latin-1 `é` in a comment): the CLI
    # refuses the allowance and goes on to the next file, no traceback.
    lat = os.path.join(d, "latin1.c")
    with open(lat, "wb") as fh:
        fh.write(b"char a[] = \"x\"; // caf\xe9\nint main(void) { return a[0] != 120; }\n")
    nxt = os.path.join(d, "after-latin1.c")
    with open(nxt, "w") as fh:
        fh.write("long n;\n")
    cli_out = io.StringIO()
    with contextlib.redirect_stdout(cli_out):
        cli_rc = check_slice.main(["--allow", "strinit", lat, nxt])
    t("CLI: an undecodable byte withholds the strinit allowance and the check goes on to the next file",
      cli_rc == 1 and f"{lat}:" in cli_out.getvalue() and f"{nxt}:" in cli_out.getvalue())
    by, ni = difftest.corpus_tally([{"corpus": "dir", "class": "not-in-slice"}, {"corpus": "dir", "class": "agree"},
                                    {"corpus": "dir", "class": "not-in-slice"},
                                    {"corpus": "frontend", "class": "agree"}, {"corpus": "frontend", "class": "slice-check-error"}])
    t("corpus: exclusions are counted per corpus, a zero count included",
      ni == {"dir": 2, "frontend": 0}
      and by == {"dir": {"candidates": 3, "in_slice": 1}, "frontend": {"candidates": 2, "in_slice": 1}})

    # --- The ABI generator: no function pointers; no out-of-bounds pointer.
    abi = [gen_abi.generate(s)[0] for s in range(30)]
    t("ABI generator: caller and callee have no function pointers",
      not any(re.search(r"\(\*\w+\)\(", f[u]) for f in abi for u in ("caller.c", "callee.c")))
    t("ABI generator: probes form a + 6 only when there are stack arguments",
      all("n > 6 ? a + 6 : a" in f["probe.c"] and not re.search(r"[(,] a \+ 6,", f["probe.c"]) for f in abi))
    t("ABI generator: caller values come from abi_val at run time",
      all(re.search(r"int keep_\d+_\d+ = abi_val\(\d+\);", f["caller.c"]) for f in abi))
    t("ABI generator: abi_run is called through the register probe",
      all("probe((void *)abi_run" in f["probe.c"] for f in abi))


if __name__ == "__main__":
    sys.exit(main())
