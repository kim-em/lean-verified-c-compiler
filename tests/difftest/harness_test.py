# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Unit tests of the differential and ABI harnesses' building blocks
(docs/TESTING.md, *Self-tests*): each test is a regression for a way the
harnesses could pass without testing anything. Run by quick.sh; prints
one PASS/FAIL line per test and exits non-zero if any fails.

Usage: python3 -I harness_test.py
"""

import json
import os
import re
import shlex
import stat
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


def t(name, cond):
    global fails
    print(("PASS" if cond else "FAIL") + " difftest unit: " + name)
    if not cond:
        fails += 1


def write(p, text):
    with open(p, "w") as f:
        f.write(text)
    return p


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
                "so it is outside the verified subset (checked in system headers too)")
    INCOMPLETE = ("the check for overflowing constant expressions (C11 6.6p4) could not be "
                  "completed: the program depends on the leniency the frontend gives system "
                  "headers, and elaborated without it, it is rejected (y [e]); "
                  "outside the verified subset")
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
        ([f"lean-cc: {P}: {OVER}", SUM], "out", "an overflow refusal located by the input's path is a rejection"),
        ([f"lean-cc: {P}: {OVER_SYS}", SUM], "out", "an overflow refusal with its position is a rejection"),
        ([f"lean-cc: {P}: {INCOMPLETE}", SUM], "out", "an incomplete overflow check is a rejection"),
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


def main():
    d = tempfile.mkdtemp(prefix="harness-test-", dir=os.environ.get("TMPDIR"))
    try:
        run(d)
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)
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
    # Without $DIFFTEST_SANITIZERS (hosted CI sets it), which would drop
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

    # --- The refusal texts the harness matches are lean-cc's.
    fe = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "Driver", "Frontend.lean")).read()
    t("slice check: the incomplete-overflow refusal is matched by the refusal rule",
      harness.subset_reason("lean-cc: a.c: the check for overflowing constant expressions (C11 6.6p4) could "
                            "not be completed: the program depends on the leniency the frontend gives system "
                            "headers, and elaborated without it, it is rejected (a.c:1:2: error: y [e]); outside "
                            "the verified subset", "a.c"))
    t("slice check: the driver's failure texts are Driver/Frontend.lean's",
      all(m in fe for m in harness.FAILURE_STARTS + harness.FAILURE_ENDS))
    t("slice check: the refusal texts are Driver/Frontend.lean's",
      all(m in fe for m in (harness.OVERFLOW_MSG, harness.FOLDED_REM_MSG, harness.BOOL_INIT_MSG,
                            "; the frontend folded it, so it is outside the verified subset (checked in system headers too)",
                            "the check for overflowing constant expressions (C11 6.6p4) could not be completed: "
                            "the program depends on the leniency the frontend gives system headers, and elaborated "
                            "without it, it is rejected (")))

    # --- The slice checker's own failures are never rejections.
    good = os.path.join(d, "slice-in.c")
    with open(good, "w") as f:
        f.write("int f(int x) { return x; }\n")
    for body, want, what in (
            ("exit 0\n", "in", "exit 0 is in the slice"),
            ('echo "$2:1:1: error: outside the slice [slice.type]" >&2\nexit 1\n', "out",
             "exit 1 with a diagnostic is a rejection"),
            ("kill -SEGV $$\n", "error", "a death by signal is a checker error"),
            ("exit 1\n", "error", "exit 1 without a diagnostic is a checker error"),
            *driver_cases(),
            ('echo "$2:1:1: error: x" >&2\nexit 2\n', "error", "another exit status is a checker error"),
            ("sleep 30\n", "error", "a timeout is a checker error")):
        chk = script(d, f"chk-{want}-{len(body)}-{abs(hash(what))}", body)
        t(f"slice check: {what}", harness.slice_check([chk], good, timeout=3)[0] == want)
    t("slice check: a checker that cannot be started is a checker error",
      harness.slice_check([os.path.join(d, "missing")], good)[0] == "error")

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
    wfile("v-del.c", "int main(void) { *(volatile int *)0 = 1; return 0; }\n")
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
        harness.REFERENCE = [script(d, "refcrash", "kill -SEGV $$\n")]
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
    else:
        print("SKIP difftest unit: init guard (no compiler with -ftrivial-auto-var-init)")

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

    # --- The compiler-under-test probe: a refusal is exit 1 with the message.
    for body, want, what in (
            (f'echo "lean-cc: p.c: {harness.NOT_YET_C}" >&2\nexit 1\n', "not-yet", "the milestone-1 refusal is not-yet"),
            (f'echo "lean-cc: p.c: {harness.NOT_YET_C}" >&2\nkill -SEGV $$\n', "broken",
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
    crashcc = script(d, "crashcc", "kill -SEGV $$\n")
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
        print("SKIP difftest unit: exit 223 under the sanitizer builds (no sanitizer here)")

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
    chk = script(d, "chk-crash-after-diag", 'case "$2" in */slice-good.c) exit 0;; esac\n'
                 'echo "$2:1:1: error: outside the slice [slice.type]" >&2\nkill -SEGV $$\n')
    t("slice probe: a checker that crashes after a slice diagnostic is broken",
      harness.probe_slice([chk], d)[0] == "broken")
    cfgf = difftest.Config(["gcc"], gen_slice.parse_features("+fnptr"), "small", 10, [], None, d)
    fp = wfile("fp.c", gen_slice.generate(3, gen_slice.parse_features("+fnptr"), "small"))
    t("lexical slice check: function pointers are outside the slice even with +fnptr",
      re.search(r"\(\*\w+\)\(", open(fp).read()) and difftest.membership(fp, cfgf)[0] == "out")

    # --- A slice-check error is not reduced.
    cd = os.path.join(d, "case-sce")
    os.makedirs(cd, exist_ok=True)
    with open(os.path.join(cd, "meta.json"), "w") as f:
        json.dump({"config": cfgf.to_json(), "result": {"class": "slice-check-error"}}, f)
    t("reducer: a slice-check-error case has no interestingness test",
      raises(lambda: difftest.make_checker(os.path.join(cd, "meta.json"), d)))
    t("reducer: run --reduce skips slice-check-error", "slice-check-error" in difftest.NOT_REDUCIBLE)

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
    for what, pat in (("char s[] = literal", r"char s[0-9]+\[\] = \""), ("char s[N] = literal", r"char s[0-9]+\[[0-9]+\] = \""),
                      ("a hex escape", r"\\x[0-9a-f]{2}\"\""), ("an octal escape", r"\\[0-7]{3}"),
                      ("sizeof of a literal", r"sizeof \""), ("a read of an initialised array", r"s[0-9]+\[dt_idx\(")):
        n = sum(1 for x in strs if re.search(pat, x))
        t(f"generator: {what} occurs with +strinit ({n} of {len(strs)})", n >= len(strs) // 4)
    t("generator: default programs have no string literals", not any('"' in x.split("*/", 1)[1] for x in texts))
    t("lexical slice check: +strinit programs are in the first slice with --allow strinit, and refused without",
      all(not check_slice.check(x, ("strinit",)) for x in strs) and all(check_slice.check(x, ()) for x in strs))
    t("lexical slice check: --allow strinit still refuses casts to char and unsigned (without ints)",
      bool(check_slice.check("int f(int *p) { return *(char *)p; }\n", ("strinit",)))
      and bool(check_slice.check("int f(int x) { return (unsigned char)x; }\n", ("strinit",)))
      and not check_slice.check("int f(void) { char s[] = \"ab\"; return s[0] + sizeof \"ab\"; }\n", ("strinit",)))
    t("lexical slice check: --allow strinit refuses string literals outside array initialisers and sizeof",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int f(void) { return \"hi\"[0]; }\n", "int g(int *p); int f(void) { return g(\"hi\"); }\n",
          "int f(void) { int x = 0; x = \"hi\"[1]; return x; }\n",
          "char *a[1] = {\"hi\"};\n", "int f(char **p) { p[0] = \"hi\"; return 0; }\n",
          "char a[] = {\"hi\"[0]};\n", "char a[] = \"hi\" + 1;\n", "char a[1] = \"ab\";\n",
          "char a[1] = {\"a\" \"\\x41\"};\n", "char a[] = {\"a\", \"b\"};\n",
          "char a[1] = \"\u00e9\";\n", "char a[2] = \"\\U0001F600\";\n"))
      and bool(check_slice.check("char a[1u] = \"ab\";\n", ("strinit", "ints")))
      and not any(check_slice.check(x, ("strinit",)) for x in (
          "char a[2] = \"ab\";\n", "char a[] = {\"ab\",};\n", "char a[010] = \"\\101bcdefgh\";\n",
          "char a[2] = \"\\u00e9\";\n", "char a[2] = \"\u00e9\";\n"))
      and not check_slice.check("char a[2u] = \"ab\";\n", ("strinit", "ints"))
      and not check_slice.check("int f(void) { return sizeof \"ab\" + sizeof(\"cd\"); }\n", ("strinit",))
      and not check_slice.check("int f(void) { char s[3] = {\"a\" \"b\"}; return s[0]; }\n", ("strinit",)))
    t("lexical slice check: --allow strinit refuses malformed universal character names and unevaluated bounds, without raising",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "char s[8] = \"\\uZ\";\n", "char s[8] = \"\\U00110000\";\n", "char s[8] = \"\\u123\";\n",
          "char s[8] = \"\\ud800\";\n", "char s[1 + 0] = \"ab\";\n"))
      and not check_slice.check("char s[2] = \"a\\\nb\";\n", ("strinit",)))
    t("lexical slice check: --allow strinit refuses escapes lean-cc rejects, [0] and huge bounds; splices before tokenizing",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "char a[] = \"\\x100\";\n", "char a[] = \"\\400\";\n", "char a[] = \"\\q\";\n",
          "char a[] = \"\\u0041\";\n", "char a[0] = \"\";\n", "char a[" + "9" * 5000 + "] = \"a\";\n"))
      and not any(check_slice.check(x, ("strinit",)) for x in (
          "char a[] = \"\\377\\xff\\u0024\";\n", "char a[2] = \"a\\\\\nn\";\n")))
    def str_obs_ok(x):
        lines = x.splitlines()
        for k, ln in enumerate(lines):
            m = re.match(r"^( +)(?:unsigned )?char (s[0-9]+)\[[0-9]*\] = ", ln)
            if not m:
                continue
            units = sum(check_slice.str_units(v) for _, kd, v in check_slice.tokens(ln.split("=", 1)[1]) if kd == "str")
            dim = re.search(r"\[([0-9]*)\]", ln).group(1)
            n = int(dim) if dim else units + 1
            want = list(range(n)) if n <= 16 else list(range(8)) + list(range(n - 8, n))
            got = lines[k + 1:k + 1 + len(want)]
            if got != [f"{m.group(1)}dt_out({m.group(2)}[{j}]);" for j in want]:
                return False
        return True
    t("generator: +strinit prints every local string array's elements (units, null, zero fill) after its declaration",
      all(str_obs_ok(x) for x in strs) and sum(len(re.findall(r"^ +(?:unsigned )?char s", x, re.M)) for x in strs) > 40)
    def str_global_obs_ok(x):
        # Each file-scope string array (`static` too) is observed at the end
        # of `main`, after its last statement: its expected elements, in order.
        lines = x.splitlines()
        tail = "\n".join(lines[len(lines) - 1 - lines[::-1].index("  dt_budget = 500;"):])
        for ln in lines:
            m = re.match(r"^(?:static )?(?:unsigned )?char (s[0-9]+)\[([0-9]*)\] = ", ln)
            if not m:
                continue
            units = sum(check_slice.str_units(v) for _, kd, v in check_slice.tokens(ln.split("=", 1)[1]) if kd == "str")
            n = int(m.group(2)) if m.group(2) else units + 1
            want = list(range(n)) if n <= 16 else list(range(8)) + list(range(n - 8, n))
            if "\n".join(f"  dt_out({m.group(1)}[{j}]);" for j in want) not in tail:
                return False
        return True
    t("generator: +strinit observes every global string array's elements, static ones too, at the end of main",
      all(str_global_obs_ok(x) for x in strs)
      and sum(len(re.findall(r"^static (?:unsigned )?char s", x, re.M)) for x in strs) > 5
      and sum(len(re.findall(r"^(?:unsigned )?char s", x, re.M)) for x in strs) > 5)
    t("lexical slice check: --allow strinit checks bounds by value, later declarators, physical lines",
      bool(check_slice.check("char a[4611686018427387904] = \"a\";\n", ("strinit",)))
      and not check_slice.check("char a[0x00000000000000000000002] = \"a\";\n", ("strinit",))
      and not check_slice.check("char a[] = \"a\", b[] = \"b\"; char *p, c[] = \"c\";\n", ("strinit",))
      and bool(check_slice.check("int x, b[] = \"b\";\n", ("strinit",)))
      and [ln for ln, _ in check_slice.check("char a[] =\\\n\"\\q\";\n", ("strinit",))] == [2])
    t("lexical slice check: --allow strinit refuses literals in comma and conditional operands; extern, signed and octal bounds",
      bool(check_slice.check("int f(void) { char *p[2]; char n = 1 ? 0, p[1] = \"x\", 1 : 2; return n; }\n", ("strinit",)))
      and bool(check_slice.check("int f(char *p[2]) { int n = (0, p[1] = \"x\", 1); return n; }\n", ("strinit",)))
      and bool(check_slice.check("int f(int x) { return (signed char)x; }\n", ("strinit",)))
      and not any(check_slice.check(x, ("strinit",)) for x in (
          "extern char a[] = \"a\", b[] = \"b\";\n", "signed char a[] = \"a\";\n",
          "char a[0100000000000000000000] = \"a\";\n")))
    t("lexical slice check: a run of adjacent literals is checked in linear time",
      not check_slice.check("char a[] = " + " ".join(["\"a\""] * 20000) + ";\n", ("strinit",)))
    t("lexical slice check: digraphs are refused, `%:` as the `#` of a directive (round 11)",
      bool(check_slice.check("%:define A *a\nchar A[1] = {\"a\"};\n", ("strinit",)))
      and all(bool(check_slice.check(x, ())) for x in (
          "int a<:2:>;\n", "int f(void) <% return 0; %>\n", "%:%:\n")))
    t("lexical slice check: later declarators after a function or a block, and after a braced initialiser (round 11)",
      not any(check_slice.check(x, ("strinit",)) for x in (
          "int f(void) { return 0; }\nchar a[] = \"a\", b[] = \"b\";\n",
          "int f(int x) { if (x) { x = 1; } char a[] = \"a\", b[] = \"b\"; return a[0] + b[0] + x; }\n",
          "char r[3] = {\"ab\"}, b[] = \"b\";\n"))
      and bool(check_slice.check("int f(void) { return 0; }\nint x, b[] = \"b\";\n", ("strinit",))))
    t("lexical slice check: a declaration of many string arrays is walked once",
      not check_slice.check("char " + ", ".join(f"a{i}[] = \"x\"" for i in range(20000)) + ";\n", ("strinit",)))
    t("lexical slice check: char specifiers in any order, const later declarators, completed conditionals, for clauses, sizeof(char) (round 12)",
      not any(check_slice.check(x, ("strinit",)) for x in (
          "char unsigned a[] = \"ab\";\n", "unsigned static char z[] = \"q\";\n",
          "int f(int n) { char c = n ? 1 : 2, a[] = \"x\"; return a[0] + c; }\n",
          "int f(void) { int s = 0; for (char a[] = \"a\", b[] = \"b\"; a[0]; a[0] = 0) s += b[0]; return s; }\n",
          "int f(void) { return sizeof(char); }\n"))
      and not check_slice.check("const char a[] = \"ab\", b[] = \"cd\";\n", ("strinit", "const"))
      and all(bool(check_slice.check(x, ("strinit",))) for x in (
          "unsigned a[] = \"x\";\n", "unsigned signed char a[] = \"x\";\n", "char *const a[1] = {\"x\"};\n",
          "int f(char *p[1]) { int i; for (i = 0, p[0] = \"x\"; i; ) ; return 0; }\n",
          "int f(int x) { return (char)x; }\n")))
    t("lexical slice check: --allow strinit refuses block-scope static and extern arrays, keeps file-scope ones (round 13)",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int f(void) { static char a[2] = \"a\"; return a[0]; }\n",
          "int f(void) { char b[] = \"b\"; static unsigned char a[] = \"a\", c[] = \"c\"; return a[0] + b[0] + c[0]; }\n",
          "int f(void) { extern char a[2] = \"a\"; return a[0]; }\n"))
      and not check_slice.check("static char a[2] = \"a\";\nextern char e[] = \"e\", g[] = \"g\";\n"
                                "int f(void) { char b[] = \"b\", d[] = \"d\"; return b[0] + d[0] + a[0]; }\n", ("strinit",)))
    t("lexical slice check: physical lines counted without splices, comments spanning lines",
      [ln for ln, _ in check_slice.check("/* x\n y */\n\nint f(void) { return 1.5; }\n", ())] == [4]
      and [ln for ln, _ in check_slice.check("int a;\\\nint b; int c = 1.5;\n", ())] == [2])
    t("lexical slice check: the declarator's own brackets, one storage class, sizeof in nested parentheses (round 14)",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int f(char *p[1]) { p[({ char s[] = \"a\"; sizeof s - 2; })] = \"x\"; return 0; }\n",
          "static extern char a[] = \"x\";\n"))
      and not any(check_slice.check(x, ("strinit",)) for x in (
          "int f(void) { return sizeof ((\"ab\")) + sizeof (((\"c\"))); }\n",
          "static char a[] = \"x\"; extern char b[] = \"y\";\n")))
    t("lexical slice check: malformed `] = \"x\";` lines and repeated const specifiers in linear time",
      bool(check_slice.check("] = \"x\";\n" * 20000, ("strinit",)))
      and not check_slice.check("const " * 20000 + "char " + ", ".join(f"a{i}[] = \"x\"" for i in range(20000)) + ";\n",
                                ("strinit", "const")))
    t("lexical slice check: array compound literals and casts to array types refused, scalar ones kept; conflicting type specifiers refused (round 15)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(void) { return ((char[2]){0})[0]; }\n", ("strinit",)),
          ("int f(void) { return ((int[2]){0})[0]; }\n", ()),
          ("int f(void) { return ((int[2]){0})[0]; }\n", ("ints",)),
          ("int char s[] = \"hi\";\n", ("strinit",)),
          ("char int a, b[] = \"b\";\n", ("strinit",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(int a[2]) { return a[0]; }\n", ()),
          ("int f(void) { return sizeof(char[2]); }\n", ("strinit",)),
          ("int g(int (*p)[2]) { return (*p)[0]; }\n", ()),
          ("int f(void) { int x = (int){3}; return x; }\n", ("ints",)))))
    t("lexical slice check: GNU whole-object array compound literal initialisers kept, compound literal initialisers before later declarators, keyword names refused (round 16)",
      not any(check_slice.check(x, a) for x, a in (
          ("static int a[2] = (int[2]){3, 4};\n", ()),
          ("int a[2] = (int[2]){3, 4}, b = 1;\n", ()),
          ("int f(void) { int a[2] = (int[2]){3, 4}; return a[1]; }\n", ()),
          ("int f(void) { char c = (char){1}, s[] = \"x\"; return c + s[0]; }\n", ("ints", "strinit"))))
      and all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(void) { int x = (int[2]){3, 4}[0]; return x; }\n", ()),
          ("char return[] = \"x\";\n", ("strinit",)))))
    t("lexical slice check: compound literals only as a declarator's whole initialiser or under sizeof (round 17)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(void) { char *p = (char[2]){1, 2}; return p[0]; }\n", ("strinit",)),
          ("int f(void) { return 1 + (int){1}; }\n", ("ints",)),
          ("int f(void) { return (int){1}; }\n", ("ints",)),
          ("int f(void) { int x; x = (int){1}; return x; }\n", ("ints",)),
          ("int f(void) { char a = 1 + (char){1}, b[] = \"x\"; return a + b[0]; }\n", ("ints", "strinit"))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(void) { int x = (int){1}; return x; }\n", ("ints",)),
          ("int x = (int){1};\n", ("ints",)),
          ("int f(void) { return sizeof (int){1}; }\n", ("ints",)),
          ("int f(void) { char a = sizeof (char){1}, b[] = \"x\"; return a + b[0]; }\n", ("strinit",)),
          ("int f(int x) { if (x) { x = 1; } char a[] = \"a\", b[] = \"b\"; return a[0]; }\n", ("strinit",)))))
    t("lexical slice check: array compound literals only after a declarator, no variable-length or incomplete arrays under sizeof (round 18)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(char **p) { p[0] = (char[2]){65, 0}; return 0; }\n", ("strinit",)),
          ("int f(int n) { return sizeof(char[n]); }\n", ("strinit",)),
          ("int f(int n) { return sizeof(int[n + 1]); }\n", ("ints",)),
          ("int f(void) { return sizeof(char[]); }\n", ("strinit",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("unsigned char s[3] = (unsigned char[3]){1, 2, 3};\n", ("strinit",)),
          ("int f(void) { return sizeof(char[2]); }\n", ("strinit",)),
          ("int f(void) { return sizeof(int (*)[3]); }\n", ("ints",)))))
    t("lexical slice check: array compound literal initialisers of the declarator's own type only, no variable-length declarators (round 19)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("char a[2] = (unsigned char[2]){1, 2};\n", ("strinit",)),
          ("int a[2] = (int[3]){3, 4};\n", ()),
          ("int f(int n) { char a[n]; return sizeof a; }\n", ("strinit",)),
          ("int f(int n, int a[n]) { return a[0]; }\n", ())))
      and not any(check_slice.check(x, a) for x, a in (
          ("char unsigned s[3] = (unsigned char[3]){1, 2, 3};\n", ("strinit",)),
          ("static int a[2] = (int[2]){3, 4};\n", ()),
          ("int f(void) { char b[2]; char a[sizeof b]; return sizeof a; }\n", ("strinit",)),
          ("int g(int x, int y) { return x + y; } int f(int *p, int i) { int a[2]; a[i] = p[i]; return g(1, a[i]) * a[i]; }\n", ()))))
    t("lexical slice check: later variable-length declarators, qualified and block-scope static compound initialisers, statement expressions refused (round 20)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(int n) { char a[] = \"a\", b[n]; return a[0]; }\n", ("strinit",)),
          ("int f(int n) { int x, b[n]; return x; }\n", ()),
          ("char a[2] = (const char[2]){65, 0};\n", ("strinit", "const")),
          ("int f(void) { static char a[2] = (char[2]){65, 0}; return a[0]; }\n", ("strinit",)),
          ("int f(void) { return ({ char a[] = \"a\"; a[0]; }); }\n", ("strinit",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("const char a[2] = (const char[2]){65, 0};\n", ("strinit", "const")),
          ("static char a[2] = (char[2]){65, 0};\n", ("strinit",)),
          ("int g(int x, int y) { return x; } int f(int *a, int i) { return g(1, a[i]); }\n", ()))))
    t("lexical slice check: VLAs through pointer and parenthesised declarators; sizeof(x) bounds, constant and pointer-to-array type names, compound literal bounds by value (round 21)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(int n) { char s[] = \"a\", *b[n]; return s[0]; }\n", ("strinit",)),
          ("int f(int n) { char s[] = \"a\", (b)[n]; return s[0]; }\n", ("strinit",)),
          ("int f(int n) { return sizeof(int[n]); }\n", ("ints",)),
          ("int a[2] = (int[]){3, 4, 5};\n", ()),
          ("int a[3] = (int[]){[2] = 1};\n", ())))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(int x) { int a[sizeof(x)]; return sizeof a; }\n", ("ints",)),
          ("int f(int x) { int a[sizeof x]; return sizeof a; }\n", ("ints",)),
          ("int f(void) { return sizeof(int[1 + 1]) + sizeof(int (*)[]); }\n", ("ints",)),
          ("int a[02] = (int[2]){3, 4};\n", ()),
          ("int a[2] = (int[]){3, 4};\n", ()),
          ("int a[2] = (int[]){3, 4,};\n", ()),
          ("int g(int x, int y) { return x; } int f(int *a, int i, int x) { x = (a)[i] + 2 * a[i] + g(1, a[i]); return *a; }\n", ()))))
    t("lexical slice check: cached operator commas, later VLA suffixes, [*], sizeof unary operands, sizeof of compound literals (round 22)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(int n) { char s[] = \"a\", (*p[2])[n]; return s[0]; }\n", ("strinit",)),
          ("int f(int n, char a[*]);\n", ("strinit",)),
          ("int f(int n) { int a[sizeof n + n]; return 0; }\n", ("ints",)),
          ("int f(void) { return sizeof(int[]); }\n", ("ints",)),
          ("int f(int n) { return sizeof (int[n]){1}; }\n", ("ints",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(int c) { char a[1]; char x = c ? 0, a[0] : 1, s[] = \"a\"; return x + s[0]; }\n", ("strinit",)),
          ("int f(int *p) { int a[sizeof *p]; return sizeof a; }\n", ("ints",)),
          ("int f(int *b, int i) { int a[sizeof b[i]]; return sizeof a; }\n", ("ints",)),
          ("int f(void) { return sizeof (int[]){1, 2}; }\n", ("ints",)))))
    t("lexical slice check: unknown bounds from compound literals, non-constant bounds without names, sizeof of compound literals, later-declarator compound initialisers (round 23)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("char a[] = (char[2]){1, 2};\n", ("strinit",)),
          ("int f(void) { char s[] = \"x\", a[(1, 2)]; return 0; }\n", ("strinit",)),
          ("int f(int x) { int a[2]; x = 0, a[0] = (int){1}; return x; }\n", ("ints",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(int n) { int a[sizeof (int){n}]; return sizeof a; }\n", ("ints",)),
          ("int a = 0, b = (int){1};\n", ("ints",)),
          ("char c, a[2] = (char[2]){1, 2};\n", ("strinit",)),
          ("int a[2 == 2];\n", ()))))
    t("lexical slice check: unevaluated comma operators in bounds, conditional commas in compound literal lists (round 24)",
      not any(check_slice.check(x, a) for x, a in (
          ("int a[1 ? 2 : (1, 1)] = {1, 2};\n", ()),
          ("int a[0 ? (1, 1) : 2];\n", ()),
          ("int a[1 || (1, 1)];\n", ()),
          ("int a[1] = (int[]){0 ? 3, 4 : 5};\n", ())))
      and all(bool(check_slice.check(x, a)) for x, a in (
          ("int a[1 ? (1, 1) : 2];\n", ()),
          ("int a[1 && (1, 1)];\n", ()),
          ("int a[2] = (int[]){0 ? 3, 4 : 5};\n", ()))))
    t("lexical slice check: short-circuit results, values beyond int unknown, deep nesting gives a verdict, adjacent literals under sizeof, equivalent type spellings (round 25)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(void) { int a[1 || 0 ? (1, 2) : 3]; return 0; }\n", ()),
          ("int f(void) { int a[0xffffffffu + 1u ? 2 : (1, 3)]; return 0; }\n", ("ints",)),
          ("int a[7 / 2 ? 2 : (1, 1)];\n", ()),
          ("int a[" + "(" * 400 + "1 ? 2 : (1, 1)" + ")" * 400 + "];\n", ()),
          ("signed char a[2] = (char[2]){1, 2};\n", ("ints", "strinit")),
          # Arithmetic on a literal's size in a bound is refused since round 37.
          ("int a[sizeof \"a\" \"b\" + (0 && (1, 2))];\n", ("strinit",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int a[1 || 0 || (1, 2)];\n", ()),
          ("int a[sizeof (\"a\" \"b\")];\n", ("strinit",)),
          ("int a[2] = (signed int[2]){1, 2};\n", ("ints",)),
          ("long int a[2] = (long[2]){1, 2};\n", ("ints",)))))
    t("lexical slice check: unnamed VLA parameters, excess compound literal elements, incomplete arrays of pointers refused; repeated qualifiers kept (round 26)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(int n, char [n]);\n", ("strinit",)),
          ("int f(int n, char [*]);\n", ("strinit",)),
          ("int f(int n, char *[n]);\n", ("strinit",)),
          ("char a[2] = (char[2]){1, 2, 3};\n", ("strinit",)),
          ("int f(void) { return sizeof(char (*[])[2]); }\n", ("strinit",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(char [2]);\n", ("strinit",)),
          ("char a[2] = (char[2]){1};\n", ("strinit",)),
          ("const char a[2] = (const const char[2]){65, 0};\n", ("ints", "const")),
          ("int f(void) { return sizeof(char (*)[]) + sizeof(char (*[2])[]); }\n", ("strinit",)))))
    t("lexical slice check: postfix operators on a sizeof literal refused, subscripts kept; GNU escape \\e (round 27)",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int f(void) { return sizeof (\"x\")++; }\n", "int f(void) { return sizeof \"x\"--; }\n"))
      and not any(check_slice.check(x, ("strinit",)) for x in (
          "int f(void) { return sizeof (\"ab\")[0] + sizeof \"ab\"[0]++; }\n",
          "char s[1] = \"\\e\";\nchar t[1] = \"\\E\";\n")))
    t("lexical slice check: suffixed string-array bounds with strinit alone; size limits by storage (round 28)",
      not any(check_slice.check(x, ("strinit",)) for x in (
          "static unsigned char s[2U] = \"ab\";\n", "char s[3UL] = {\"ab\"};\n",
          "void f(void) { char s[0x4000000000000000] = \"x\"; }\n",
          "void f(void) { char s[0x7fffffffffffffff] = \"x\"; }\n"))
      and all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int a[2U];\n", "char s[1u] = \"ab\";\n", "char s[0x4000000000000000] = \"x\";\n",
          "void f(void) { char s[0x8000000000000000] = \"x\"; }\n")))
    t("lexical slice check: one subscript of a sizeof literal, then only ++ or -- (round 29)",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int f(void) { return sizeof \"x\"[0][0]; }\n", "int f(void) { return sizeof \"x\"[0](); }\n"))
      and not check_slice.check("int f(void) { return sizeof \"x\"[0]++ + sizeof (\"ab\")[0]; }\n", ("strinit",)))
    t("lexical slice check: one postfix operator after a sizeof literal's subscript; array compound literals under sizeof that fit (round 30)",
      all(bool(check_slice.check(x, a)) for x, a in (
          ("int f(void) { return sizeof \"x\"[0]++++; }\n", ("strinit",)),
          ("int f(void) { return sizeof (char[2]){1, 2, 3}; }\n", ("strinit",)),
          ("int f(void) { return sizeof (int[2]){[1] = 1}; }\n", ("ints",))))
      and not any(check_slice.check(x, a) for x, a in (
          ("int f(void) { return sizeof \"x\"[0]++; }\n", ("strinit",)),
          ("int f(void) { return sizeof (char[2]){1, 2}; }\n", ("strinit",)),
          ("int f(void) { return sizeof (int[]){1, 2}; }\n", ("ints",)))))
    noarr = [gen_slice.generate(s, gen_slice.parse_features("-arrays,+strinit"), "medium") for s in range(10)]
    t("generator: -arrays,+strinit still defines dt_idx for string subscripts, and gcc accepts the programs",
      all(re.search(r"\bs[0-9]+\[dt_idx\(", x) and "static int dt_idx(int i, int n) {" in x for x in noarr)
      and all(harness.run(["gcc", "-std=gnu17", "-fsyntax-only", "-w", write(os.path.join(d, f"noarr{k}.c"), x)])[0] == 0
              for k, x in enumerate(noarr)))
    t("lexical slice check: array compound literals under sizeof with a bound it cannot evaluate refused (round 31)",
      bool(check_slice.check("int f(void) { return sizeof (char[1+1]){1,2,3}; }\n", ("strinit",)))
      and not check_slice.check("int f(void) { return sizeof (char[]){1,2,3} + sizeof (char[2]){1}; }\n", ("strinit",)))
    t("lexical slice check: a bound of many sizeof terms is evaluated in linear time",
      not check_slice.check("int f(void) { int a[" + " + ".join(["sizeof(0,1)"] * 20000) + " + (0 && (1, 2))]; return 0; }\n", ("ints",)))
    t("lexical slice check: a nested list in an array compound literal under sizeof is refused (round 38)",
      bool(check_slice.check("int f(void) { return sizeof (char[1]){{1, 2}}; }\n", ("strinit",)))
      and not check_slice.check("int f(void) { return sizeof (char[2]){1, 2}; }\n", ("strinit",)))
    t("lexical slice check: deeply parenthesised string-size bounds are checked in linear time (round 38)",
      (lambda t0: not check_slice.check("char a[" + "(" * 20000 + "sizeof \"x\"" + ")" * 20000 + "];\n", ("strinit",))
       and bool(check_slice.check("char a[" + "(" * 20000 + "sizeof \"x\") - (1" + ")" * 20000 + "];\n", ("strinit",)))
       and time.time() - t0 < 5)(time.time()))
    t("lexical slice check: a bound on a string literal's size is taken only as the whole bound (round 37)",
      all(bool(check_slice.check(x, ("strinit",))) for x in (
          "int main(void) { char a[sizeof \"x\" - 2]; return sizeof a; }\n",
          "char a[sizeof \"x\" + 1];\n", "char a[sizeof L\"x\"];\n"))
      and not any(check_slice.check(x, ("strinit",)) for x in (
          "char a[sizeof \"x\"];\n", "char a[sizeof (\"x\" \"y\")];\n",
          "int main(void) { char a[(sizeof \"ab\")]; return sizeof a; }\n")))
    t("lexical slice check: a braced string initialiser must end the declarator (round 37)",
      bool(check_slice.check("char a[] = {\"x\"}[0];\n", ("strinit",)))
      and bool(check_slice.check("char a[] = {\"x\",}[0];\n", ("strinit",)))
      and not check_slice.check("char a[] = {\"x\"}, b[] = {\"y\",};\n", ("strinit",)))
    t("lexical slice check: a compound literal under sizeof with a pointer or group beside an array suffix is refused (round 36)",
      all(bool(check_slice.check(f"int f(void) {{ return sizeof {c}; }}\n", ("strinit",)))
          for c in ("(char *[2][2]){{0}}", "(char *[1]){0, 0}", "(char (*)[2]){0}", "(char *[2]){0, 0}"))
      and not check_slice.check("int f(void) { return sizeof (char[2]){1, 2}; }\n", ("strinit",)))
    t("lexical slice check: a multidimensional array compound literal under sizeof is refused (round 35)",
      bool(check_slice.check("int f(void) { return sizeof (char[1][1]){{1}}; }\n", ("strinit",)))
      and not check_slice.check("int f(void) { return sizeof (char[2]){1, 2}; }\n", ("strinit",)))
    t("lexical slice check: an integer constant beyond 2^64 - 1 is refused, the largest one taken (round 35)",
      all(bool(check_slice.check(f"int f(void) {{ return sizeof \"x\"[{v}]; }}\n", ("strinit",)))
          for v in ("18446744073709551616", "02000000000000000000000", "0x10000000000000000"))
      and not any(check_slice.check(f"int f(void) {{ return sizeof \"x\"[{v}]; }}\n", ("strinit",))
                  for v in ("18446744073709551615", "01777777777777777777777", "0xffffffffffffffff")))
    t("lexical slice check: an unevaluated arm keeps the unknown type of arithmetic on a sizeof (round 34)",
      bool(check_slice.check("int f(void) { char a[((1 ? -1 : (sizeof \"x\" + 0)) < 0) ? 1 : (1, 2)]; return 0; }\n", ("strinit",)))
      and not check_slice.check("int a[1 ? 2 : (3 + 4)] = {1, 2};\n", ()))
    t("lexical slice check: a string literal subscripted by anything but an integer constant under sizeof is refused (round 33)",
      bool(check_slice.check("char s[] = \"a\";\nint f(void) { return sizeof \"x\"[s]; }\n", ("strinit",)))
      and bool(check_slice.check("int f(int i) { return sizeof \"x\"[i]; }\n", ("strinit",)))
      and not check_slice.check("int f(void) { return sizeof \"x\"[0x1]; }\n", ("strinit",)))
    t("lexical slice check: a conditional with an arm of unknown type has an unknown value (round 32)",
      bool(check_slice.check("int f(void) { char a[((1 ? -1 : sizeof \"x\") < 0) ? 1 : (1, 2)]; return 0; }\n", ("strinit",)))
      and not check_slice.check("int a[1 ? 2 : (1, 1)] = {1, 2};\n", ()))
    t("lexical slice check: --allow strinit still refuses character literals",
      bool(check_slice.check("int f(void) { return 'a'; }\n", ("strinit",))))
    t("difftest: +strinit allows string literals in the lexical check",
      difftest.Config(["gcc"], gen_slice.parse_features("+strinit"), "small", 10, [], None, d).lexical_allow() == ("strinit",))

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
