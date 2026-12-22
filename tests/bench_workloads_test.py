# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""tests/bench_workloads_test.py SCRATCH: the library workloads' table
(bench/run.py LIBRARIES), the classics timed as they are
(CLASSIC_WORKLOADS) and bench-sized (CLASSIC_SIZED), the include guards, and the results files' source
(bench/run.py source_info), without a compiler or the network
(--host-note and bench/run-all.sh are tested in tests/bench-smoke.sh). Run by
tests/bench-smoke.sh, which turns each "PASS: ..." or "FAIL: ..." line
into one result."""
import argparse as _ap
import hashlib as _hl
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "bench"))
import run  # noqa: E402

SCRATCH = sys.argv[1]
REPO = "o/r"


def check(name, ok):
    print(("PASS: " if ok else "FAIL: ") + name, flush=True)


def raises_failure(f):
    try:
        f()
    except run.Failure:
        return True
    return False


def git_head(path):
    return subprocess.run(["git", "-C", path, "rev-parse", "HEAD"], capture_output=True, text=True,
                          check=True).stdout.strip()


# --- The library workloads: each a driver of ours, fingerprinted, with an
# expected value, outside the targets, from a bench record.
libs = [w for w in run.WORKLOADS if w["suite"] == "Libraries"]
exp = run.load_expected()
programs = open(os.path.join(ROOT, "scripts", "tracker", "programs.toml"), encoding="utf-8").read()
manifest = open(os.path.join(ROOT, "tests", "MANIFEST"), encoding="utf-8").read()
# Each library workload's translation units from its record, by name.
LIB_TUS = {
    "bcon-md5": ["md5.c"], "bcon-sha1": ["sha1.c"], "bcon-sha256": ["sha256.c"], "bcon-md2": ["md2.c"],
    "bcon-arcfour": ["arcfour.c"], "bcon-base64": ["base64.c"], "bcon-rot13": ["rot-13.c"], "bcon-aes": ["aes.c"],
    "bcon-blowfish": ["blowfish.c"], "wjcrypt-aes": ["WjCryptLib_Aes.c"],
    "wjcrypt-aes-modes": ["WjCryptLib_Aes.c", "WjCryptLib_AesCbc.c", "WjCryptLib_AesCtr.c", "WjCryptLib_AesOfb.c"],
    "wjcrypt-md5": ["WjCryptLib_Md5.c"], "wjcrypt-rc4": ["WjCryptLib_Rc4.c"], "wjcrypt-sha256": ["WjCryptLib_Sha256.c"],
    "wjcrypt-sha512": ["WjCryptLib_Sha512.c"], "tiny-aes": ["aes.c"], "amosnier-sha256": ["sha-256.c"],
    "branchless-utf8": [],  # header-only: the driver includes utf8.h
    "zlib-adler32": ["adler32.c"],
}
check("library workloads: the translation units of each library, as listed here, then the driver",
      {w["name"]: [os.path.basename(s[1]) for s in w["srcs"][:-1]] for w in libs} == LIB_TUS
      and all(s[0] == "cache" and s[1].startswith(w["record"] + "/") for w in libs for s in w["srcs"][:-1]))
check("library workloads: nineteen, each named after its row, outside the targets, its driver bench/libs/<name>.c "
      "last among its sources and a repository input, with an expected value, from a record of kind bench",
      len(libs) == 19 == len(run.LIBRARIES)
      and all(w["targets"] is False and not run.in_targets(w["name"])
              and w["srcs"][-1] == ("repo", f"bench/libs/{w['name']}.c")
              and f"bench/libs/{w['name']}.c" in run.REPO_INPUTS
              and os.path.isfile(os.path.join(ROOT, "bench", "libs", w["name"] + ".c"))
              and w["name"] in exp and re.fullmatch(r"[0-9a-f]{64}", exp[w["name"]])
              and any(d.startswith("-DBENCH_PASSES=") for d in w["defs"])
              and re.search(rf"(?ms)^\[{re.escape(w['record'])}\]\nkind: bench$", manifest)
              for w in libs)
      and "bench/libs/bench_lib.h" in run.REPO_INPUTS
      and sorted(os.listdir(os.path.join(ROOT, "bench", "libs")))
      == sorted([w["name"] + ".c" for w in libs] + ["bench_lib.h"]))
# The quote-search directories hold only fingerprinted headers.
qs = os.path.join(SCRATCH, "qs")
for d in sorted({os.path.dirname(p) for w in run.WORKLOADS for r, p in w["srcs"] + w.get("incs", []) if r == "repo"}
                | {w_[1] for w in run.WORKLOADS for w_ in w.get("incs", []) if w_[0] == "repo"}):
    os.makedirs(os.path.join(qs, d), exist_ok=True)
for p in run.REPO_INPUTS:
    os.makedirs(os.path.join(qs, os.path.dirname(p)), exist_ok=True)
    open(os.path.join(qs, p), "w").close()
qs_ok = not raises_failure(lambda: run.check_repo_include_dirs(qs))
open(os.path.join(qs, "scripts", "tracker", "classics", "other.c"), "w").close()
qs_ok2 = not raises_failure(lambda: run.check_repo_include_dirs(qs))
open(os.path.join(qs, "bench", "libs", "utf8.h"), "w").close()
qs_hdr = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.remove(os.path.join(qs, "bench", "libs", "utf8.h"))
os.makedirs(os.path.join(qs, "bench", "libs", "sub"))
qs_dir = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.rmdir(os.path.join(qs, "bench", "libs", "sub"))
open(os.path.join(qs, "scripts", "tracker", "classics", "x.h"), "w").close()
qs_cls = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.remove(os.path.join(qs, "scripts", "tracker", "classics", "x.h"))
open(os.path.join(qs, "bench", "libs", "utf8.h.gch"), "w").close()
qs_gch = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.remove(os.path.join(qs, "bench", "libs", "utf8.h.gch"))
# Quoted includes: resolved beside the including file, each must be an
# input the workload is compared on.
def qi(text):
    with open(os.path.join(qs, "bench", "libs", "bcon-aes.c"), "w") as f:
        f.write(text)
    return not raises_failure(lambda: run.check_quoted_includes(qs))


check("run.py: a quoted #include of a repository file beside the source must be one the workload is compared on "
      "(a header of its directory: yes; another directory's, or a .c file: no; one not beside it: not checked)",
      qi('#include "bench_lib.h"\n#include "aes.h"\n') and not qi(' #  include "../embench/support.h"\n')
      and not qi('#include "bcon-md5.c"\n') and qi('#include <stdio.h>\n'))
with open(os.path.join(qs, "bench", "libs", "bcon-aes.c"), "w") as f:
    f.write("")


def qh(text):
    with open(os.path.join(qs, "bench", "libs", "bench_lib.h"), "w") as f:
        f.write(text)
    return not raises_failure(lambda: run.check_quoted_includes(qs))


check("run.py: a quoted #include inside a repository header the workload is compared on is checked too "
      "(another directory's header: refused; a system header: not checked)",
      not qh('#include "../embench/support.h"\n') and qh("#include <stdint.h>\n"))
with open(os.path.join(qs, "bench", "libs", "bench_lib.h"), "w") as f:
    f.write("")
check("run.py: a header or directory beside a repository source that is not fingerprinted is refused (a quoted "
      "#include searches there first); other files there are not",
      qs_ok and qs_ok2 and qs_hdr and qs_dir and qs_cls and qs_gch)
out_ok = "kat: ok (3 checks)\npasses 3000 result 00ff buffer 0123abcd\n"
# Each library workload's registered check (Bench.check with its own
# spec), against an expected digest of OUT_OK.
chk = object.__new__(run.Bench)
chk.a = _ap.Namespace(update_expected=False)
chk.log = lambda m: None
out_mut = out_ok.replace("result 00ff", "result 00fe")


def lib_check(w, text):
    path = os.path.join(SCRATCH, "lib-check.out")
    with open(path, "w") as f:
        f.write(text)
    chk.expected = {w["name"]: _hl.sha256(out_ok.encode()).hexdigest()}
    try:
        return chk.check(w, w["check"], path)
    except run.Failure as e:
        return "WRONG OUTPUT" if "WRONG OUTPUT" in str(e) else "malformed"


lib_res = {w["name"]: [lib_check(w, t) for t in (out_ok, "kat md5: FAILED\n" + out_ok, out_mut)] for w in libs}
check("library workloads: each one's registered check passes its expected output, and refuses a malformed output "
      "and a same-shape output of another digest",
      all(v == ["ok", "malformed", "WRONG OUTPUT"] for v in lib_res.values()) and len(lib_res) == 19)
check("library workloads: the output check takes the drivers' whole output and nothing else",
      re.search(run.LIB_OUTPUT, out_ok) is not None
      and not re.search(run.LIB_OUTPUT, "kat md5: FAILED\n" + out_ok)
      and not re.search(run.LIB_OUTPUT, out_ok + "extra\n")
      and not re.search(run.LIB_OUTPUT, out_ok.replace("buffer 0123abcd", "buffer 0123")))

# --- The classics timed as they are: each the tracker's row, unchanged.
cls = [w for w in run.WORKLOADS if w["name"] in run.CLASSIC_WORKLOADS]
check("classic workloads: collatz, isqrt, gcdkr, listsort and bytes, each its classic's source alone, no defines or "
      "arguments, outside the targets, fingerprinted, with an expected value, and the tracker's row its build",
      run.CLASSIC_WORKLOADS == ["collatz", "isqrt", "gcdkr", "listsort", "bytes"]
      and [w["name"] for w in cls] == run.CLASSIC_WORKLOADS
      and all(w["suite"] == "Classics" and w["record"] == "repo" and w["targets"] is False
              and w["srcs"] == [("repo", f"scripts/tracker/classics/{w['name']}.c")]
              and not w.get("defs") and w["args"] == [] and w["check"] == dict(value="sha256")
              and f"scripts/tracker/classics/{w['name']}.c" in run.REPO_INPUTS
              and re.fullmatch(r"[0-9a-f]{64}", exp.get(w["name"], ""))
              and re.search(rf'(?m)^name = "{w["name"]}"\ntitle = [^\n]*\nkind = "classic"\nbench = \["{w["name"]}"\]\n'
                            r"run = true\n", programs)
              for w in cls))
# Where the tracker has an expected output, the recorded value is its sha256.
tracked = {n: _hl.sha256(open(os.path.join(ROOT, "scripts", "tracker", "classics", n + ".expected"), "rb").read())
           .hexdigest() for n in run.CLASSIC_WORKLOADS
           if os.path.isfile(os.path.join(ROOT, "scripts", "tracker", "classics", n + ".expected"))}
check("classic workloads: the expected value is the sha256 of the tracker's expected output where it has one",
      sorted(tracked) == ["bytes", "gcdkr", "isqrt"] and all(exp[n] == v for n, v in tracked.items()))

# --- The bench-sized classics (CLASSIC_SIZED): a build of the tracker's
# source with the defines its size or repeat parameter takes, the row's own
# build left as it was (programs.toml bench_sized; docs/BENCHMARKS.md).
szd = [w for w in run.WORKLOADS if w["name"] in run.CLASSIC_SIZED]
CL = "scripts/tracker/classics"


def guarded(name, d):
    """Whether the source of NAME tests the macro of define D with #ifndef
    (a default it overrides) or #ifdef (code only the bench build has)."""
    macro = d[2:].split("=")[0]
    text = open(os.path.join(ROOT, CL, name + ".c"), encoding="utf-8").read()
    return re.search(rf"(?m)^#if(?:n)?def {re.escape(macro)}$", text) is not None


check("bench-sized classics: each its classic's source alone with its defines, outside the targets, fingerprinted "
      "(with any input), with an expected value, its macros guarded in the source, and its row linked as "
      "bench_sized with no bench",
      len(szd) == len(run.CLASSIC_SIZED) == 24 and [w["name"] for w in szd] == list(run.CLASSIC_SIZED)
      and not set(run.CLASSIC_SIZED) & set(run.CLASSIC_WORKLOADS)
      and all(w["suite"] == "Classics" and w["record"] == "repo" and w["targets"] is False
              and w["srcs"] == [("repo", f"{CL}/{w['name']}.c")] and w["defs"] == run.CLASSIC_SIZED[w["name"]]
              and (w["defs"] or "stdin" in w) and all(guarded(w["name"], d) for d in w["defs"])
              and w["args"] == run.CLASSIC_SIZED_ARGS.get(w["name"], []) and w["check"] == dict(value="sha256")
              and f"{CL}/{w['name']}.c" in run.REPO_INPUTS
              and all(w["stdin"]["file"][1] in run.REPO_INPUTS for _ in [0] if "stdin" in w)
              and re.fullmatch(r"[0-9a-f]{64}", exp.get(w["name"], ""))
              and re.search(rf'(?ms)^name = "{re.escape(w["name"])}"\n(?:(?!^\[\[program\]\]).)*?^bench_sized = '
                            rf'\["{re.escape(w["name"])}"\]$', programs)
              for w in szd)
      and run.CLASSIC_STDIN == {"wc": dict(file=("repo", f"{CL}/wc.input"), repeat=90000)})
# A guard that names no macro the source tests is refused.
check("bench-sized classics: the guard check refuses a define the source does not test",
      not guarded("sieve", "-DSIEVE_M=1") and guarded("sieve", "-DSIEVE_N=1"))
# compared_inputs: a repository standard input is an input the tracker
# compares two files on.
check("bench-sized classics: wc's standard input is among the inputs its results are compared on",
      f"{CL}/wc.input" in run.compared_inputs([w for w in szd if w["name"] == "wc"][0])
      and f"{CL}/wc.input" not in run.compared_inputs(dict([w for w in szd if w["name"] == "wc"][0],
                                                               stdin=dict(file=("repo", f"{CL}/other"), repeat=1))))

# --- source_info: the checkout's commit and the workflow run.
repo = os.path.join(SCRATCH, "src-repo")
os.makedirs(repo)
env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
subprocess.run(["git", "init", "-q", repo], check=True)
with open(os.path.join(repo, "f"), "w") as f:
    f.write("1\n")
subprocess.run(["git", "-C", repo, "add", "f"], check=True)
subprocess.run(["git", "-C", repo, "commit", "-qm", "1"], check=True, env=env)
saved_repo, saved_env = run.REPO, dict(os.environ)
try:
    run.REPO = repo
    os.environ.update(GITHUB_ACTIONS="true", GITHUB_SERVER_URL="https://github.com", GITHUB_REPOSITORY=REPO,
                      GITHUB_RUN_ID="42")
    si = run.source_info()
    with open(os.path.join(repo, "f"), "w") as f:
        f.write("2\n")
    os.environ.pop("GITHUB_ACTIONS")
    si2 = run.source_info()
    run.REPO = os.path.join(SCRATCH, "not-a-checkout")  # (git looks no higher than SCRATCH)
    os.makedirs(run.REPO)
    os.environ["GIT_CEILING_DIRECTORIES"] = SCRATCH
    si3 = run.source_info()
    run.REPO = os.path.join(repo, "nested")  # inside another checkout: not that checkout's commit
    os.makedirs(run.REPO)
    si4 = run.source_info()
finally:
    run.REPO = saved_repo
    os.environ.clear()
    os.environ.update(saved_env)
check("run.py source: the commit, whether the tracked files were clean, and the workflow run under GitHub Actions",
      si == dict(commit=git_head(repo), clean=True, run="https://github.com/o/r/actions/runs/42")
      and si2 == dict(commit=git_head(repo), clean=False, run=None)
      and si3 == dict(commit=None, clean=None, run=None) and si4 == dict(commit=None, clean=None, run=None))
