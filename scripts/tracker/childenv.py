# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/childenv.py: the environments of the programs the
tracker's checks launch, and bench/fetch.sh --verify-only as they run it.

Each child gets an environment built from nothing (child_env): PATH and
HOME from the caller's, LC_ALL=C, and only the variables that child
needs, given by its caller. So no other variable of the caller's reaches
it: a shell's (BASH_ENV, ENV, SHELLOPTS, BASHOPTS), an
archiver's (TAR_OPTIONS, UNZIP, UNZIPOPT, ZIPINFO, ZIPINFOOPT), GCC's
(CPATH, GCC_EXEC_PREFIX, COMPILER_PATH, DEPENDENCIES_OUTPUT,
GCC_COMPARE_DEBUG, ...) or any other. Which programs PATH selects stays
the host's premise (docs/TRUST.md).

verify_records runs bench/fetch.sh --verify-only on named records in
such an environment and accepts only its output on success: for each
record in turn its heading and its `ok:` line, then the final line. An
exit status 0 without them (a shell that ran nothing) is a failure.
scripts/tracker/collect.py (its two verifications) and
scripts/tracker/theorem-ast.py (verify_record) both use it.
"""

import os
import re
import subprocess

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FETCH = os.path.join(REPO, "bench", "fetch.sh")

# The caller's variables every child gets: where its programs are found
# (PATH) and the user's home (HOME: the frontend's header cache when no
# XDG_CACHE_HOME is given).
INHERITED = ("PATH", "HOME")


def child_env(**extra):
    """An environment built from nothing: INHERITED from the caller's (those
    set), LC_ALL=C, then `extra` (a None value omitted)."""
    env = {k: os.environ[k] for k in INHERITED if k in os.environ}
    env["LC_ALL"] = "C"
    env.update({k: v for k, v in extra.items() if v is not None})
    return env


# bench/fetch.sh's lines on success: per record "[NAME]" and its ok line,
# then the last line (bench/fetch.sh's process_record, and its end).
OK_LINE = re.compile(r"  ok: [0-9]+ fetched, [0-9]+ unpacked trees and [0-9]+ selected files verified")
DONE_LINE = "fetch.sh: all checksums verified"
LAUNCH_FAILED = "bench/fetch.sh --verify-only cannot be run"


def verified_output(out, records):
    """Whether `out` is exactly bench/fetch.sh --verify-only's output on
    success for `records`, in order."""
    lines = out.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if len(lines) != 2 * len(records) + 1 or lines[-1] != DONE_LINE:
        return False
    return all(lines[2 * k] == f"[{r}]" and OK_LINE.fullmatch(lines[2 * k + 1]) for k, r in enumerate(records))


def verify_records(records, cache=None, manifest=None, tmpdir=None):
    """(ok, output) of `bash bench/fetch.sh --verify-only -- RECORDS`, run
    from the repository's root in child_env with BENCH_CACHE, BENCH_MANIFEST
    and TMPDIR as given (None: unset, fetch.sh's default; each absolute,
    resolved by the caller in its own working directory). ok only if it
    exits 0 and its standard output is its success output for these
    records (verified_output); its standard error (a tool's warning) is
    kept for the diagnostic, after the output. A launch that fails is
    (False, why)."""
    try:
        p = subprocess.run(["bash", FETCH, "--verify-only", "--", *records], cwd=REPO, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, text=True, errors="replace",
                           env=child_env(BENCH_CACHE=cache, BENCH_MANIFEST=manifest, TMPDIR=tmpdir))
    except OSError as e:
        return False, f"{LAUNCH_FAILED}: {e}"
    return p.returncode == 0 and verified_output(p.stdout, list(records)), p.stdout + p.stderr
