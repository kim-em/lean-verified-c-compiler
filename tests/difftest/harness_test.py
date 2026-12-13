# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Unit tests of the differential and ABI harnesses' building blocks
(docs/TESTING.md, *Self-tests*): each test is a regression for a way the
harnesses could pass without testing anything. Run by quick.sh; prints
one PASS/FAIL line per test and exits non-zero if any fails.

Usage: python3 -I harness_test.py
"""

import os
import re
import shlex
import stat
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "abi"))
import difftest  # noqa: E402
import gen_abi  # noqa: E402
import gen_slice1  # noqa: E402
import harness  # noqa: E402
import reduce as reducer  # noqa: E402

fails = 0


def t(name, cond):
    global fails
    print(("PASS" if cond else "FAIL") + " difftest unit: " + name)
    if not cond:
        fails += 1


def script(d, name, body):
    p = os.path.join(d, name)
    with open(p, "w") as f:
        f.write("#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\n" + body)
    os.chmod(p, os.stat(p).st_mode | stat.S_IEXEC)
    return p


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
    t("detect_sanitizers rejects a build that traps without a diagnostic", harness.detect_sanitizers(trap) == [])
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
        f.write(gen_slice1.generate(1, size="small"))
    cfg = difftest.Config(["gcc"], gen_slice1.parse_features(""), "small", 10, [], None, d, deliver=False)
    saved = difftest.observe
    difftest.observe = lambda exe, timeout, env=None: {"status": harness.LAUNCH_ERROR, "stdout": b"",
                                                       "stderr": b"Permission denied"}
    try:
        c = difftest.classify(src, cfg, os.path.join(d, "w-launch"))["class"]
    finally:
        difftest.observe = saved
    t("classify: executables that cannot be started are launch-fail, not agree", c == "launch-fail")
    t("classify: the same program, run normally, agrees",
      difftest.classify(src, cfg, os.path.join(d, "w-ok"))["class"] == "agree")

    # --- The reducer's interestingness script quotes its paths.
    meta = os.path.join(d, "a dir; with $pace", "meta.json")
    line = [ln for ln in reducer.interestingness_script(meta).splitlines() if ln.startswith("exec ")][0]
    t("reducer script: paths with spaces and metacharacters stay single arguments",
      shlex.split(line)[1:] == [sys.executable, "-I", reducer.DIFFTEST, "check", "--meta", meta, "prog.c"])

    # --- The generator: the slice's features, no function pointers, and
    #     a fresh budget for every top-level call.
    texts = [gen_slice1.generate(s, size=z) for s in range(40) for z in ("small", "medium")]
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
