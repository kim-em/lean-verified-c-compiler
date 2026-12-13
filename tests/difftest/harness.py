# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""Shared helpers of the differential (tests/difftest) and ABI (tests/abi)
harnesses: finding the compiler under test, running commands with a
timeout, and detecting the sanitizer builds used to validate generated
programs. See docs/TESTING.md."""

import os
import shlex
import subprocess
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_CC = os.path.join(REPO, ".lake", "build", "bin", "lean-cc")

# The diagnostic lean-cc gives for C input until it can compile C
# (Driver/Main.lean). Only this exact refusal makes the harnesses skip
# lean-cc; any other failure to compile is a failure.
NOT_YET_C = "compiling C requires lean-c-frontend, which is not yet available"

# The reference compiler of PLAN.md, Testing item 1.
REFERENCE = ["gcc", "-O0"]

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


def run(argv, timeout=None, cwd=None, stdin=subprocess.DEVNULL, env=None):
    """Run argv; return (status, stdout, stderr). status is the exit code,
    -N for death by signal N, or "timeout". Output is bytes."""
    try:
        p = subprocess.run(argv, cwd=cwd, stdin=stdin, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=timeout, env=env)
    except subprocess.TimeoutExpired as e:
        return "timeout", e.stdout or b"", e.stderr or b""
    except OSError as e:
        return 127, b"", str(e).encode()
    return p.returncode, p.stdout, p.stderr


def probe_cut(cut, scratch):
    """Can the compiler under test compile C yet? Returns ("ready", ""),
    ("not-yet", message) for lean-cc's documented refusal of C input, or
    ("broken", message) for anything else."""
    src = os.path.join(scratch, "probe.c")
    with open(src, "w") as f:
        f.write("int probe(int x) { return x + 1; }\n")
    st, out, err = run(cut + ["-c", src, "-o", os.path.join(scratch, "probe.o")], timeout=120)
    if st == 0 and os.path.exists(os.path.join(scratch, "probe.o")):
        return "ready", ""
    msg = err.decode(errors="replace").strip()
    if NOT_YET_C in msg:
        return "not-yet", msg
    return "broken", f"status {st}: {msg[:400]}"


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


def detect_sanitizers():
    """The sanitizer builds that compile, link and run a small program
    (with one deliberate error, which each must report) on this host. At
    most one ASan+UBSan build is kept."""
    found = []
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
        for name, argv in SANITIZER_CANDIDATES:
            if name.endswith("asan-ubsan") and any(n.endswith("asan-ubsan") for n, _ in found):
                continue
            exe = os.path.join(d, name)
            st, _, _ = run(argv + [good, "-o", exe], timeout=120)
            if st != 0:
                continue
            st, _, _ = run([exe], timeout=60)
            if st != 0:
                continue
            bad = bad_msan if "msan" in name else bad_ub
            st, _, _ = run(argv + [bad, "-o", exe + "-bad"], timeout=120)
            if st != 0 or run([exe + "-bad"], timeout=60)[0] in (0, 3):
                continue
            found.append((name, argv))
    return found


def decode(b, limit=4000):
    s = b.decode(errors="replace")
    return s if len(s) <= limit else s[:limit] + "\n...[truncated]"
