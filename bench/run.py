# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/run.py: build and run the benchmark suite with one compiler and one
# set of flags, check every output, and write a machine-readable results
# file. Run it through bench/run.sh (which runs Python with -I). The
# measurement protocol it implements is docs/BENCHMARKS.md; the workload
# table below is part of that protocol, so changing a size or an argument
# is a protocol change.

import argparse
import datetime
import hashlib
import json
import math
import os
import platform
import re
import shlex
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# Absolute, because every compile and run happens in a build directory;
# and resolved once as the kernel resolves it (realpath: a symlinked
# directory is followed before a later `..` is applied), not collapsed
# lexically as os.path.abspath would (twenty-third review). This one path
# is used for every cached input, for the ownership checks, and is passed
# to bench/fetch.sh as its BENCH_CACHE, so all three name the same
# directory.
CACHE = os.path.realpath(os.environ.get("BENCH_CACHE", os.path.join(REPO, ".cache", "bench")))
EXPECTED = os.path.join(REPO, "bench", "expected.tsv")
SCHEMA = "lvcc-bench-results/1"
# The measurement protocol's version (docs/BENCHMARKS.md). compare.py
# --targets accepts only results recorded under this version in target mode.
PROTOCOL_VERSION = 5
# The idle rule (docs/BENCHMARKS.md, *Quiet host*): every load average at
# most IDLE_START_MAX when the run starts, and at most IDLE_END_MAX when it
# ends. The end allows for the benchmark's own pinned process, which by
# itself is a load of about 1 (protocol version 3, ledger decision 15).
IDLE_START_MAX = 1.0
IDLE_END_MAX = 2.0


def idle_problem(host):
    """Why HOST's recorded load averages break the idle rule (None if they don't)."""
    def readings(key):
        v = host.get(key)
        def reading(x):
            # An integer is checked without converting it to a float (a huge
            # one would overflow); no real load average exceeds 10^6.
            if isinstance(x, bool):
                return False
            if isinstance(x, int):
                return 0 <= x <= 10**6
            return isinstance(x, float) and math.isfinite(x) and 0 <= x <= 1e6
        ok = isinstance(v, list) and len(v) == 3 and all(reading(x) for x in v)
        return v if ok else None
    start, end = readings("loadavg_start"), readings("loadavg_end")
    if start is None or end is None:
        return "load averages not recorded as three finite numbers at the start and the end"
    if max(start) > IDLE_START_MAX:
        return f"load average up to {max(start):.2f} at the start (limit {IDLE_START_MAX:g})"
    if max(end) > IDLE_END_MAX:
        return f"load average up to {max(end):.2f} at the end (limit {IDLE_END_MAX:g})"
    return None

# ---------------------------------------------------------------------------
# The workload table (pinned; see docs/BENCHMARKS.md).
#
# Source paths are ("cache", path) for fetched inputs under $BENCH_CACHE, or
# ("repo", path) for this repository's own files. Every workload is built by
# compiling each source file to an object with the compiler under test, then
# linking the objects with the same compiler driver.
#
# check: how the output of every timed run is checked.
#   require: regexes that must all match stdout
#   forbid:  regexes that must not match stdout
#   value:   "sha256" (sha256 of stdout) or a regex whose group 1 is
#            extracted; the value must equal bench/expected.tsv's entry
# reference: an extra, untimed run at a small size whose stdout must equal
#   an upstream reference output byte for byte (Benchmarks Game).
# validate: an extra build and untimed run (CoreMark's validation run).

CM = "coremark"
CM_SRCS = [("cache", f"{CM}/{f}") for f in
           ["core_list_join.c", "core_main.c", "core_matrix.c",
            "core_state.c", "core_util.c", "posix/core_portme.c"]]
CM_INCS = [("cache", CM), ("cache", f"{CM}/posix")]
# Smoke mode: a short run. CoreMark reports it as too short for a valid
# result ("Must execute for at least 10 secs"), which is accepted here.
CM_ITERATIONS = 20000
CM_CHECK = {
    "require": [r"(?m)^CoreMark Size    : 666$",
                r"(?m)^\[0\]crclist       : 0x[0-9a-f]{4}$"],
    "forbid": [r"\]ERROR!", r"Cannot validate operation"],
}
# Target mode: CoreMark under its run rules (README.md "Run Rules"): the
# performance run and the validation run both last at least 10 s (CoreMark
# checks this itself), and both must end with CoreMark's own verdict
# "Correct operation validated." with no error of any kind.
CM_RULES_ITERATIONS = 400000
CM_RULES_CHECK = {
    "require": [r"(?m)^CoreMark Size    : 666$",
                r"(?m)^\[0\]crclist       : 0x[0-9a-f]{4}$",
                r"(?m)^Correct operation validated\."],
    "forbid": [r"ERROR!", r"Errors detected", r"Cannot validate operation"],
}
CM_CRCFINAL = r"(?m)^\[0\]crcfinal      : (0x[0-9a-f]{4})$"

EMB = "embench-iot/src"
EMB_HARNESS = [("repo", "bench/embench/harness.c")]
EMB_INCS = [("repo", "bench/embench")]

BG = "benchmarksgame/unpacked"
BG_REF = "benchmarksgame"

LUA_SRC = "lua/unpacked/lua-5.4.9/src"
LUA_FILES = ["lapi.c", "lcode.c", "lctype.c", "ldebug.c", "ldo.c", "ldump.c",
             "lfunc.c", "lgc.c", "llex.c", "lmem.c", "lobject.c",
             "lopcodes.c", "lparser.c", "lstate.c", "lstring.c", "ltable.c",
             "ltm.c", "lundump.c", "lvm.c", "lzio.c", "lauxlib.c",
             "lbaselib.c", "lcorolib.c", "ldblib.c", "liolib.c",
             "lmathlib.c", "loadlib.c", "loslib.c", "lstrlib.c",
             "ltablib.c", "lutf8lib.c", "linit.c", "lua.c"]
LUA = {
    "srcs": [("cache", f"{LUA_SRC}/{f}") for f in LUA_FILES],
    "incs": [("cache", LUA_SRC)],
    "defs": ["-DLUA_COMPAT_5_3", "-DLUA_USE_LINUX"],
    "libs": ["-Wl,-E", "-ldl", "-lm"],
}

# The tracker's classics that lean-cc compiles (scripts/tracker/classics,
# this repository's own sources, docs/TRACKER.md): no manifest record
# ("repo"), so nothing is fetched or verified for them; their sources are
# fingerprinted in REPO_INPUTS instead.
CLASSICS = "scripts/tracker/classics"
# Classics timed as they are (no size parameter): those whose run at
# gcc -O1 takes over 1 ms on the tracker's host, more than twice a
# process's start-up (hello's 0.43 ms). The tracker's other compiling
# classics run for about that start-up alone, so a ratio of theirs would
# time the loader, not the code (docs/BENCHMARKS.md, *Classics*).
CLASSIC_WORKLOADS = ["collatz", "isqrt", "gcdkr", "listsort", "bytes"]
# The tracker's other compiling classics, each a bench-sized build of its
# source: the defines that set the size or repeat parameter it has for this
# (without them the source is the tracker's program, unchanged), chosen so
# that a run takes 25 to 45 ms at gcc -O1 on the tracker's host (#1266;
# docs/BENCHMARKS.md, *Classics*). wc reads standard input: its bench-sized
# run reads its row's input repeated (CLASSIC_STDIN).
CLASSIC_SIZED = {
    "hello": ["-DHELLO_REPEAT=1000000"], "sieve": ["-DSIEVE_N=12000000"],
    "wc": [], "strrev": ["-DSTRREV_REPEAT=600000"], "times": ["-DTIMES_REPEAT=10000"],
    "fizzbuzz": ["-DFIZZBUZZ_LIMIT=1000000"], "roman": ["-DROMAN_REPEAT=550"],
    "cells": ["-DCELLS_N=24000"], "mandel": ["-DMANDEL_WIDTH=702", "-DMANDEL_HEIGHT=288"],
    "dsum": ["-DDSUM_REPEAT=1600000"], "dnorm": ["-DDNORM_REPEAT=1200000"],
    "dprint": ["-DDPRINT_REPEAT=28000"], "arena": ["-DARENA_REPEAT=66000"],
    "heapsort": ["-DHEAPSORT_N=450000"], "lcg": ["-DLCG_COUNT=20000000"],
    "endian": ["-DECNT=5000000"], "digits": ["-DDIGITS_COUNT=120000000"],
    "ptrdiff": ["-DPTRDIFF_REPEAT=150000"], "revcast": ["-DREVCAST_REPEAT=200000"],
    "rgb": ["-DRGB_REPEAT=33000"], "words": ["-DWORDS_REPEAT=700000"],
    "records": ["-DRECORDS_REPEAT=700000"], "crc32": ["-DCRC32_BYTES=12000000"],
    "trace-va": ["-DTRACE_VA_REPEAT=250000"],
}
# The arguments of a bench-sized classic's run: its row's (programs.toml).
CLASSIC_SIZED_ARGS = {"strrev": ["hello", "lean-cc"]}
# The standard input of a bench-sized classic's runs: a repository file
# (fingerprinted in REPO_INPUTS), repeated; the tracker labels wc's ratios
# with it, as it labels the others' with their defines and arguments.
CLASSIC_STDIN = {"wc": dict(file=("repo", f"{CLASSICS}/wc.input"), repeat=90000)}

# The library workloads' drivers (bench/libs/, ours) and the libraries they
# drive: (workload, record, the library's directory in the cache, its
# sources there, extra defines, passes). The workload is named after the
# tracker row it is the build of (scripts/tracker/programs.toml). The
# passes are chosen so that each runs for about 0.4 s at gcc -O1 on the
# pinned machine (measured on a host with the same CPU model).
LIBS = "bench/libs"
BCON = "b-con-crypto/unpacked/crypto-algorithms-cfbde48414baacf51fc7c74f275190881f037d32"
WJ = "wjcryptlib/unpacked/WjCryptLib-ea5d1887671b69a0d2c8673b0cdb74572acb94ec/lib"
LIBRARIES = [
    ("bcon-md5", "b-con-crypto", BCON, ["md5.c"], [], 3000),
    ("bcon-sha1", "b-con-crypto", BCON, ["sha1.c"], [], 1700),
    ("bcon-sha256", "b-con-crypto", BCON, ["sha256.c"], [], 1400),
    ("bcon-md2", "b-con-crypto", BCON, ["md2.c"], [], 60),
    ("bcon-arcfour", "b-con-crypto", BCON, ["arcfour.c"], [], 2000),
    ("bcon-base64", "b-con-crypto", BCON, ["base64.c"], [], 650),
    ("bcon-rot13", "b-con-crypto", BCON, ["rot-13.c"], [], 2000),
    ("bcon-aes", "b-con-crypto", BCON, ["aes.c"], [], 320),
    ("bcon-blowfish", "b-con-crypto", BCON, ["blowfish.c"], [], 850),
    ("wjcrypt-aes", "wjcryptlib", WJ, ["WjCryptLib_Aes.c"], [], 1800),
    ("wjcrypt-aes-modes", "wjcryptlib", WJ,
     ["WjCryptLib_Aes.c", "WjCryptLib_AesCbc.c", "WjCryptLib_AesCtr.c", "WjCryptLib_AesOfb.c"], [], 600),
    ("wjcrypt-md5", "wjcryptlib", WJ, ["WjCryptLib_Md5.c"], [], 4000),
    ("wjcrypt-rc4", "wjcryptlib", WJ, ["WjCryptLib_Rc4.c"], [], 2000),
    ("wjcrypt-sha256", "wjcryptlib", WJ, ["WjCryptLib_Sha256.c"], [], 1500),
    ("wjcrypt-sha512", "wjcryptlib", WJ, ["WjCryptLib_Sha512.c"], [], 2500),
    ("tiny-aes", "tiny-aes", "tiny-aes/unpacked/tiny-AES-c-23856752fbd139da0b8ca6e471a13d5bcc99a08d",
     ["aes.c"], [], 150),
    ("amosnier-sha256", "sha-2", "sha-2/unpacked/sha-2-565f65009bdd98267361b17d50cddd7c9beb3e6c",
     ["sha-256.c"], [], 1500),
    # Header-only: the driver is the one unit.
    ("branchless-utf8", "branchless-utf8",
     "branchless-utf8/unpacked/branchless-utf8-e4d82fd5ddae98658f8c129006e3bc5acd0ae9f1", [], [], 3000),
    ("zlib-adler32", "zlib", "zlib/unpacked/zlib-1.3.1", ["adler32.c"],
     ["-DHAVE_UNISTD_H", "-D_LARGEFILE64_SOURCE=1"], 21000),
]
# A library driver's whole output: the known-answer verdict, then the
# pass count, the final value and the buffer's hash.
LIB_OUTPUT = r"\Akat: ok \([0-9]+ checks\)\npasses [0-9]+ result [0-9a-f]+ buffer [0-9a-f]{8}\n\Z"

SQ_AMALG = "sqlite/unpacked/sqlite-amalgamation-3550000"
SQ_DEFS = ["-DSQLITE_THREADSAFE=0", "-DSQLITE_OMIT_LOAD_EXTENSION"]

WORKLOADS = [
    dict(name="coremark", suite="CoreMark", record="coremark",
         srcs=CM_SRCS, incs=CM_INCS, defs=["-DPERFORMANCE_RUN=1"],
         flags_str=True, libs=["-lrt"],
         args=["0x0", "0x0", "0x66", str(CM_ITERATIONS), "7", "1", "2000"],
         check=dict(CM_CHECK, value=CM_CRCFINAL),
         validate=dict(defs=["-DVALIDATION_RUN=1"],
                       args=["0x3415", "0x3415", "0x66", "2000", "7", "1", "2000"],
                       check=CM_CHECK)),
    dict(name="embench-md5sum", suite="Embench-IoT", record="embench-iot",
         srcs=[("cache", f"{EMB}/md5sum/md5.c")] + EMB_HARNESS, incs=EMB_INCS,
         defs=["-DGLOBAL_SCALE_FACTOR=3000"], args=[],
         check=dict(require=[r"(?m)^embench: verified "], value=r"(?m)^(embench: .*)$")),
    dict(name="embench-tarfind", suite="Embench-IoT", record="embench-iot",
         srcs=[("cache", f"{EMB}/tarfind/tarfind.c")] + EMB_HARNESS, incs=EMB_INCS,
         defs=["-DGLOBAL_SCALE_FACTOR=3000"], args=[],
         check=dict(require=[r"(?m)^embench: verified "], value=r"(?m)^(embench: .*)$")),
    dict(name="embench-depthconv", suite="Embench-IoT", record="embench-iot",
         srcs=[("cache", f"{EMB}/depthconv/depthconv.c")] + EMB_HARNESS, incs=EMB_INCS,
         defs=["-DGLOBAL_SCALE_FACTOR=500"], args=[],
         check=dict(require=[r"(?m)^embench: verified "], value=r"(?m)^(embench: .*)$")),
    dict(name="bg-nbody", suite="Benchmarks Game", record="benchmarksgame",
         srcs=[("cache", f"{BG}/nbody/nbody.gcc")], libs=["-lm"],
         args=["7000000"], check=dict(value="sha256"),
         reference=dict(args=["1000"], file=f"{BG_REF}/nbody-output.txt")),
    dict(name="bg-fannkuchredux", suite="Benchmarks Game", record="benchmarksgame",
         srcs=[("cache", f"{BG}/fannkuchredux/fannkuchredux.gcc")],
         args=["10"], check=dict(value="sha256"),
         reference=dict(args=["7"], file=f"{BG_REF}/fannkuchredux-output.txt")),
    dict(name="bg-spectralnorm", suite="Benchmarks Game", record="benchmarksgame",
         srcs=[("cache", f"{BG}/spectralnorm/spectralnorm.gcc-8.gcc")], libs=["-lm"],
         args=["1800"], check=dict(value="sha256"),
         reference=dict(args=["100"], file=f"{BG_REF}/spectralnorm-output.txt")),
    dict(name="bg-mandelbrot", suite="Benchmarks Game", record="benchmarksgame",
         srcs=[("cache", f"{BG}/mandelbrot/mandelbrot.gcc-8.gcc")],
         args=["2800"], check=dict(value="sha256"),
         reference=dict(args=["200"], file=f"{BG_REF}/mandelbrot-output.txt")),
    dict(name="bg-fasta", suite="Benchmarks Game", record="benchmarksgame",
         srcs=[("cache", f"{BG}/fasta/fasta.gcc")],
         args=["2500000"], check=dict(value="sha256"),
         reference=dict(args=["1000"], file=f"{BG_REF}/fasta-output.txt")),
    dict(name="bg-binarytrees", suite="Benchmarks Game", record="benchmarksgame",
         srcs=[("cache", f"{BG}/binarytrees/binarytrees.gcc")], libs=["-lm"],
         args=["16"], check=dict(value="sha256"),
         reference=dict(args=["10"], file=f"{BG_REF}/binarytrees-output.txt")),
    dict(name="sqlite-speedtest1", suite="SQLite", record="sqlite",
         srcs=[("cache", f"{SQ_AMALG}/sqlite3.c"),
               ("cache", "sqlite/unpacked/sqlite-src-3550000/test/speedtest1.c")],
         incs=[("cache", SQ_AMALG)], defs=SQ_DEFS, libs=["-lm"],
         args=["--verify", "--memdb", "--size", "25"],
         check=dict(require=[r"(?m)^\s+TOTAL\.+"],
                    value=r"(?m)^Verification Hash: (.*\S)\s*$")),
    dict(name="lua-tables", suite="Lua", record="lua", **LUA,
         args=[("repo", "bench/lua/tables.lua"), "4"], check=dict(value="sha256")),
    dict(name="lua-objects", suite="Lua", record="lua", **LUA,
         args=[("repo", "bench/lua/objects.lua"), "2"], check=dict(value="sha256")),
    # fib(0) to fib(38), one per line: the last is fib(38) = 39088169.
    dict(name="fib", suite="Classics", record="repo", targets=False,
         srcs=[("repo", f"{CLASSICS}/fib.c")], defs=["-DFIB_MAX=38"], args=[],
         check=dict(require=[r"\A0\n1\n1\n2\n3\n5\n", r"\n24157817\n39088169\n\Z"],
                    value="sha256")),
    # 27 discs: 2^27 - 1 = 134217727 moves, then the checksum of the moves.
    dict(name="hanoi", suite="Classics", record="repo", targets=False,
         srcs=[("repo", f"{CLASSICS}/hanoi.c")], defs=["-DDISCS=27"], args=[],
         check=dict(require=[r"\A134217727 [0-9]+\n\Z"], value="sha256")),
] + [
    # The other classics lean-cc compiles whose run is more than process
    # start-up (CLASSIC_WORKLOADS): each as the tracker builds and runs it,
    # unchanged, its whole output checked (sha256).
    dict(name=name, suite="Classics", record="repo", targets=False,
         srcs=[("repo", f"{CLASSICS}/{name}.c")], args=[], check=dict(value="sha256"))
    for name in CLASSIC_WORKLOADS
] + [
    # The bench-sized classics (CLASSIC_SIZED): the tracker's row links its
    # workload as bench_sized (docs/TRACKER.md), its ratios labelled with
    # these defines; the row's own build is the source without them.
    dict(name=name, suite="Classics", record="repo", targets=False,
         srcs=[("repo", f"{CLASSICS}/{name}.c")], defs=defs, args=CLASSIC_SIZED_ARGS.get(name, []),
         check=dict(value="sha256"), **({"stdin": CLASSIC_STDIN[name]} if name in CLASSIC_STDIN else {}))
    for name, defs in CLASSIC_SIZED.items()
] + [
    # The library workloads (suite Libraries, docs/BENCHMARKS.md): one of
    # the tracker's library rows each, run through its driver in
    # bench/libs/ (ours), BENCH_PASSES passes over a 64 KiB buffer after
    # the known-answer checks. Not in the targets' suite.
    dict(name=name, suite="Libraries", record=record, targets=False,
         srcs=[("cache", f"{root}/{s}") for s in srcs] + [("repo", f"{LIBS}/{name}.c")],
         incs=[("cache", root)], defs=[f"-DBENCH_PASSES={passes}"] + defs, args=[],
         check=dict(require=[LIB_OUTPUT], value="sha256"))
    for name, record, root, srcs, defs, passes in LIBRARIES
]

# The record name of a workload whose inputs are all this repository's own.
REPO_RECORD = "repo"


def in_targets(name):
    """Whether workload NAME is in the suite the PLAN's targets are over
    (PLAN.md, *Testing* item 9: CoreMark, Embench-IoT, Benchmarks Game,
    SQLite, Lua). A workload with targets=False (the classics) is measured
    and reported like any other, but takes no part in the targets' geometric
    means, worst ratio or exclusions (docs/BENCHMARKS.md, *Targets*). A
    name this table does not have counts as in the suite, so that it is
    never left out of a summary unnoticed."""
    return not any(w["name"] == name and w.get("targets", True) is False for w in WORKLOADS)


def target_mode(w):
    """The workload as measured in target mode (only CoreMark differs)."""
    if w["name"] != "coremark":
        return w
    it = str(CM_RULES_ITERATIONS)
    return dict(w, expected_key="coremark@target",
                args=["0x0", "0x0", "0x66", it, "7", "1", "2000"],
                check=dict(CM_RULES_CHECK, value=CM_CRCFINAL),
                validate=dict(defs=["-DVALIDATION_RUN=1"],
                              args=["0x3415", "0x3415", "0x66", it, "7", "1", "2000"],
                              check=CM_RULES_CHECK))


def build_id(w):
    key = json.dumps([w["srcs"], w.get("incs", []), w.get("defs", []), w.get("libs", [])])
    return hashlib.sha256(key.encode()).hexdigest()[:16]


def recorded_args(w):
    return [x if isinstance(x, str) else x[1] for x in w["args"]]


def canonical_target():
    """{workload: {args, build_id}} of a target-mode run of the full suite.
    compare.py --targets checks results files against this."""
    return {w["name"]: dict(args=recorded_args(t), build_id=build_id(t))
            for w in WORKLOADS for t in [target_mode(w)]}


# Repository-owned inputs of the workloads. Each directory listed here that
# is passed to the compiler with -I must contain exactly these files (so
# that no stray header can shadow a system or workload header), and their
# contents are fingerprinted into every results file.
REPO_INPUTS = ["bench/embench/harness.c", "bench/embench/support.h",
               "bench/lua/objects.lua", "bench/lua/tables.lua",
               f"{CLASSICS}/fib.c", f"{CLASSICS}/hanoi.c", f"{LIBS}/bench_lib.h"] + \
    [f"{CLASSICS}/{c}.c" for c in CLASSIC_WORKLOADS + list(CLASSIC_SIZED)] + \
    [v["file"][1] for v in CLASSIC_STDIN.values()] + \
    [f"{LIBS}/{lib[0]}.c" for lib in LIBRARIES]


def manifest_path():
    return os.path.abspath(os.environ.get("BENCH_MANIFEST", os.path.join(REPO, "tests", "MANIFEST")))


def input_fingerprints(manifest=None):
    """sha256 of the manifest the inputs were verified against (which pins
    every fetched file) and of every repository-owned workload input."""
    return dict(manifest_sha256=sha256_file(manifest or manifest_path()),
                repo={p: sha256_file(os.path.join(REPO, p)) for p in REPO_INPUTS})


def check_record_paths():
    """Every cached file a workload or the compile-time experiment uses
    lies in its own manifest record's directory, so verifying the records
    named by "record" covers every cached input."""
    for w in WORKLOADS + [target_mode(w) for w in WORKLOADS] + [COMPILE_TIME]:
        paths = list(w.get("srcs", [])) + list(w.get("incs", [])) + ([w["src"]] if "src" in w else [])
        paths += [x for x in w.get("args", []) if not isinstance(x, str)]
        for k in ("reference", "validate"):
            if k in w and "file" in w[k]:
                paths.append(("cache", w[k]["file"]))
        for root, rel in paths:
            if root == "cache" and rel.split("/")[0] != w["record"]:
                raise Failure(f"{w['name']}: cached input {rel} is outside its record "
                              f"[{w['record']}]")


def verify_inputs(records):
    """Run bench/fetch.sh --verify-only --kind=bench on exactly these
    manifest records; its diagnostics go to stderr. True if all verify."""
    cmd = [os.path.join(REPO, "bench", "fetch.sh"), "--verify-only", "--kind=bench", "--", *records]
    r = subprocess.run(cmd, stdout=subprocess.DEVNULL, env=dict(os.environ, BENCH_CACHE=CACHE))
    return r.returncode == 0


def within(path, root):
    return os.path.commonpath([path, root]) == root


def fs_path(p, base=None):
    """P (relative to BASE, by default the current directory) made absolute
    as the kernel resolves it when opening it: every directory component is
    followed, symlinks included, before a later `..` is applied, and only
    the last component is kept as named (unless it is `.` or `..`).
    os.path.abspath instead collapses `link/..` lexically, which names
    another file than the one opened when `link` is a symlink to a
    directory elsewhere."""
    p = os.path.join(base or os.getcwd(), p)
    head, tail = os.path.split(p)
    if tail in ("", ".", ".."):
        return os.path.realpath(p)
    return os.path.join(os.path.realpath(head), tail)


def kernel_names(p, _depth=0):
    """The absolute names the kernel passes through when it opens the
    absolute path P, and the path it ends at: each component in turn, as
    named below the directory reached so far, before a symlink there is
    followed (its target then walked the same way, relative to that
    directory). So a file named through a symlinked directory of the
    cache (e.g. $BENCH_CACHE/sqlite -> /elsewhere) passes through its
    name in the cache, though it resolves outside."""
    if _depth > 40:
        raise OSError(f"too many levels of symbolic links: {p}")
    names, cur = [], os.sep
    for comp in p.split(os.sep):
        if comp in ("", "."):
            continue
        if comp == "..":
            cur = os.path.dirname(cur)
            continue
        nxt = os.path.join(cur, comp)
        names.append(nxt)
        if os.path.islink(nxt):
            sub, cur = kernel_names(os.path.join(cur, os.readlink(nxt)), _depth + 1)
            names += sub
        else:
            cur = nxt
    return names, cur


def compile_input_arg(arg):
    """The argument the compiler receives for --compile-input=ARG. The
    compiler runs in its own build directory, so an ARG that is not an
    option (does not start with "-") is always passed absolute, resolved
    from the caller's directory as the kernel resolves it (fs_path),
    whether or not it exists there: the compiler then opens exactly the
    file compile_input_records checked, never one relative to the build
    directory (twenty-fifth review: on a fresh tag that directory does
    not exist when the check runs). An option is passed unchanged."""
    if arg and not arg.startswith("-"):
        return fs_path(arg)
    return arg


def manifest_records(manifest=None):
    """The record names of the manifest (its `[name]` lines)."""
    with open(manifest or manifest_path()) as f:
        return [m.group(1) for m in (re.match(r"^\[([a-z0-9-]+)\]\s*$", l) for l in f) if m]


class InputRefused(Exception):
    pass


def compile_input_records(arg, bdir):
    """The manifest records owning the cached files that the compiler
    argument --compile-input=ARG names; raises InputRefused for an input
    the rules below refuse. An argument that is not an option names one
    path, from the caller's directory only: compile_input_arg passes it to
    the compiler absolute, so the build directory plays no part. It is
    never split at "=": a filename may contain one. Only an option
    (starting with "-") with a "=" is read as OPTION=VALUE, and VALUE is
    read as a path from the caller's directory and from the build
    directory bdir, where the compiler runs and the value is passed
    unchanged; bdir must exist when this runs (main creates it first), or
    a bdir-relative VALUE would be skipped as missing.

    Each candidate is checked as named (joined to its base, nothing
    resolved) and, for the argument the compiler receives, as resolved by
    compile_input_arg; under every name the kernel passes through when it
    opens it (kernel_names) and the path it ends at. Two conservative
    rules (twenty-fourth review), no attempt at resolution:
    - a name inside the bench cache (below $BENCH_CACHE) that is a
      symlink is refused: fetch.sh never creates one (archives hold no
      symlinks, and record directories must be real directories), so a
      file reached through one is not a verified file;
    - a name inside the resolved target of a manifest record directory
      that is a symlink is refused (fetch.sh refuses such a record too).
      Only manifest record names count: another symlink below the cache
      (e.g. $BENCH_CACHE/results) confers no ownership.
    Otherwise a name or end inside the cache belongs to the record named
    by its first component below the cache (fetch.sh keeps record R in
    $BENCH_CACHE/R) and must verify like any other used record; one the
    manifest does not have (e.g. build/) is refused by fetch.sh, so a
    file in the cache that is not a listed, verified file of a record is
    never compiled. Paths outside the cache (fixture overrides,
    repository files) need no cache at all."""
    cache_real = CACHE  # already resolved
    if not arg:
        return []
    if arg.startswith("-"):
        value = arg.split("=", 1)[1] if "=" in arg else ""
        paths = [os.path.join(base, value) for base in (os.getcwd(), bdir)] if value else []
    else:
        paths = [os.path.join(os.getcwd(), arg), compile_input_arg(arg)]
    # Manifest record directories that are symlinks, with their targets.
    linked = []
    if os.path.isdir(cache_real):
        for r in manifest_records():
            rp = os.path.join(cache_real, r)
            if os.path.islink(rp):
                linked.append((os.path.realpath(rp), r))
    recs = []
    for p in paths:
        if not os.path.lexists(p):
            continue
        try:
            names, end = kernel_names(p)
        except OSError:
            names, end = [p], os.path.realpath(p)
        for n in names:
            if n != cache_real and within(n, cache_real) and os.path.islink(n):
                raise InputRefused(f"{p} passes through {n}, a symlink inside the bench cache "
                                   "(no verified file is reached through one)")
        for k, path in enumerate(names + [end]):
            for root, rec in linked:
                if within(path, root):
                    raise InputRefused(f"{p} lies in {root}, the target of record directory "
                                       f"{os.path.join(cache_real, rec)}, which is a symlink "
                                       "(record directories must be real directories)")
            if within(path, cache_real):
                rel = os.path.relpath(path, cache_real)
                if rel != ".":
                    recs.append(rel.split(os.sep)[0])
                elif k == len(names) or (names and path == names[-1]):
                    # The cache directory itself (passed through on
                    # the way to a file is fine) is no record's file.
                    recs.append(".")
    return list(dict.fromkeys(recs))


def compared_inputs(w):
    """The REPO_INPUTS that workload W's build and run read, as far as this
    table says, on which the tracker compares two results files
    (scripts/tracker/generate.py workload_repo_inputs): W's repository
    sources, arguments and standard input, the REPO_INPUTS in a repository include
    directory of W, the headers among them beside a repository source
    (which it can include as "..."), and the REPO_INPUTS beside a
    repository argument (a Lua script may load its siblings)."""
    repo = lambda xs: [x[1] for x in xs if isinstance(x, (list, tuple)) and x[0] == "repo"]
    used = repo(w["srcs"]) + repo(w.get("args", [])) + repo([w["stdin"]["file"]] if "stdin" in w else [])
    incs = set(repo(w.get("incs", [])))
    srcdirs = {os.path.dirname(x) for x in repo(w["srcs"])}
    argdirs = {os.path.dirname(x) for x in repo(w.get("args", []))}
    return sorted(set(used) | {x for x in REPO_INPUTS if os.path.dirname(x) in incs | argdirs
                               or (x.endswith(".h") and os.path.dirname(x) in srcdirs)})


QUOTED_INCLUDE = re.compile(r'^[ \t]*#[ \t]*include[ \t]*"([^"\n]+)"', re.M)


def check_quoted_includes(repo=None):
    """Each `#include "..."` of a repository source, or of a repository
    header the workload is compared on, that names a file beside it
    (relative to the including file, where GCC and Clang look first)
    names one of the inputs the tracker compares (compared_inputs).
    Else Failure."""
    repo = repo or REPO
    for w in WORKLOADS:
        ok = set(compared_inputs(target_mode(w)))
        files = [src for root, src in w["srcs"] if root == "repo"] + sorted(x for x in ok if x.endswith(".h"))
        for src in files:
            with open(os.path.join(repo, src), encoding="utf-8", errors="replace") as f:
                names = QUOTED_INCLUDE.findall(f.read())
            for n in names:
                rel = os.path.normpath(os.path.join(os.path.dirname(src), n))
                if os.path.exists(os.path.join(repo, rel)) and rel not in ok:
                    raise Failure(f"{src} includes \"{n}\" ({rel}), which workload {w['name']} is not "
                                  f"compared on (bench/run.py compared_inputs)")


def check_repo_include_dirs(repo=None):
    """The repository directories a quoted #include can search hold only
    fingerprinted files (REPO_INPUTS): an explicit -I directory exactly its
    REPO_INPUTS, and the directory of a repository source (searched first
    for "...", C17 6.10.2p3 as GCC and Clang implement it) no header (.h),
    precompiled header (.gch, which GCC reads in place of its .h) or
    subdirectory that is not one. Else Failure."""
    repo = repo or REPO
    for w in WORKLOADS:
        for root, d in w.get("incs", []):
            if root != "repo":
                continue
            want = {os.path.basename(p) for p in REPO_INPUTS if os.path.dirname(p) == d}
            have = set(os.listdir(os.path.join(repo, d)))
            if have != want:
                raise Failure(f"include directory {d} must contain exactly {sorted(want)}; "
                              f"unexpected: {sorted(have - want)}, missing: {sorted(want - have)}")
    for d in sorted({os.path.dirname(p) for w in WORKLOADS for r, p in w["srcs"] if r == "repo"}):
        bad = sorted(e for e in os.listdir(os.path.join(repo, d))
                     if f"{d}/{e}" not in REPO_INPUTS
                     and (e.endswith((".h", ".gch")) or os.path.isdir(os.path.join(repo, d, e))))
        if bad:
            raise Failure(f"source directory {d} holds headers or directories a quoted #include could read "
                          f"that are not fingerprinted (bench/run.py REPO_INPUTS): {bad}")


TAG_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9.+_-]*")


# The compile-time measurement (PLAN Testing 9): sqlite3.c to an object.
COMPILE_TIME = dict(name="sqlite3.c", record="sqlite", src=("cache", f"{SQ_AMALG}/sqlite3.c"),
                    incs=[("cache", SQ_AMALG)], defs=SQ_DEFS)


# ---------------------------------------------------------------------------
# ELF size metrics (equivalent to reading `readelf -SW` and `readelf -lW`).

SHF_WRITE, SHF_ALLOC, SHF_EXECINSTR = 0x1, 0x2, 0x4
SHT_NOBITS = 8
PT_LOAD = 1


def elf_sizes(path):
    with open(path, "rb") as f:
        data = f.read()
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        raise ValueError(f"{path}: not a little-endian ELF64 file")
    (phoff, shoff) = struct.unpack_from("<QQ", data, 0x20)
    (phentsize, phnum, shentsize, shnum, shstrndx) = struct.unpack_from("<HHHHH", data, 0x36)
    secs = []
    for i in range(shnum):
        name, typ, flags, _addr, off, size = struct.unpack_from("<IIQQQQ", data, shoff + i * shentsize)
        secs.append((name, typ, flags, off, size))
    stroff = secs[shstrndx][3] if shnum else 0

    def secname(n):
        end = data.index(b"\0", stroff + n)
        return data[stroff + n:end].decode("ascii", "replace")

    out = dict(text=0, rodata=0, eh_frame=0, data=0, bss=0)
    for name, typ, flags, _off, size in secs:
        if not flags & SHF_ALLOC:
            continue
        n = secname(name)
        if flags & SHF_EXECINSTR:
            out["text"] += size
        elif typ == SHT_NOBITS:
            out["bss"] += size
        elif flags & SHF_WRITE:
            out["data"] += size
        elif n == ".rodata" or n.startswith(".rodata."):
            out["rodata"] += size
        elif n in (".eh_frame", ".eh_frame_hdr"):
            out["eh_frame"] += size
    load_mem = load_file = 0
    for i in range(phnum):
        typ, _fl, _off, _va, _pa, filesz, memsz = struct.unpack_from("<IIQQQQQ", data, phoff + i * phentsize)
        if typ == PT_LOAD:
            load_mem += memsz
            load_file += filesz
    if phnum:
        out["load_memsz"] = load_mem
        out["load_filesz"] = load_file
    return out


# ---------------------------------------------------------------------------

def resolve(p):
    if isinstance(p, tuple):
        root, rel = p
        return os.path.join(CACHE if root == "cache" else REPO, rel)
    return p


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_expected():
    exp = {}
    if os.path.exists(EXPECTED):
        with open(EXPECTED, encoding="utf-8") as f:
            for line in f:
                if line.startswith("#") or not line.strip():
                    continue
                k, v = line.rstrip("\n").split("\t", 1)
                exp[k] = v
    return exp


def save_expected(exp):
    lines = ["# bench/expected.tsv: expected check values for bench/run.py, one per",
             "# workload: <workload> TAB <value>. The value is the sha256 of stdout or the",
             "# string extracted by the workload's check regex (the key is the workload, or",
             "# workload@mode where a mode changes the run). Each was recorded with gcc -O0",
             "# or -O1 and confirmed identical under the other (see docs/BENCHMARKS.md).",
             "# SPDX-License-Identifier: Apache-2.0"]
    lines += [f"{k}\t{v}" for k, v in sorted(exp.items())]
    with open(EXPECTED, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


class Failure(Exception):
    pass


def run_timed(cmd, stdout_path, stderr_path, cwd, stdin_path=None):
    """Run cmd, its standard input stdin_path (or none), return (wall
    seconds, user+sys seconds, max RSS KiB, status)."""
    with open(stdout_path, "wb") as out, open(stderr_path, "wb") as err, \
            open(stdin_path or os.devnull, "rb") as inp:
        t0 = time.perf_counter_ns()
        p = subprocess.Popen(cmd, stdout=out, stderr=err, stdin=inp, cwd=cwd)
        _, status, ru = os.wait4(p.pid, 0)
        t1 = time.perf_counter_ns()
        p.returncode = os.waitstatus_to_exitcode(status)
    return (t1 - t0) / 1e9, ru.ru_utime + ru.ru_stime, ru.ru_maxrss, p.returncode


def tail(path, n=20):
    try:
        with open(path, "rb") as f:
            return b"\n".join(f.read().splitlines()[-n:]).decode("utf-8", "replace")
    except OSError:
        return ""


class Bench:
    def __init__(self, a):
        self.a = a
        self.cc = shlex.split(a.cc)
        # Builds run in their own directories, so a compiler given by a
        # relative path is resolved against the caller's directory now.
        if "/" in self.cc[0]:
            self.cc[0] = os.path.abspath(self.cc[0])
        self.cflags = a.cflags
        self.ldflags = shlex.split(a.ldflags)
        self.build_root = os.path.join(CACHE, "build", a.tag)
        self.expected = load_expected()
        self.expected_dirty = False
        shm = "/dev/shm" if os.path.isdir("/dev/shm") else None
        self.outdir = tempfile.mkdtemp(prefix="lvcc-bench-", dir=shm)

    def log(self, msg):
        print(msg, flush=True)

    def compile_cmd(self, src, obj, w, extra_defs=()):
        cmd = self.cc + self.cflags
        for i in w.get("incs", []):
            cmd.append("-I" + resolve(i))
        cmd += list(w.get("defs", [])) + list(extra_defs)
        if w.get("flags_str"):
            fs = " ".join(self.cflags).replace("\\", "\\\\").replace('"', '\\"')
            cmd.append(f'-DFLAGS_STR="{fs}"')
        # -x c: the Benchmarks Game sources are named *.gcc.
        cmd += ["-c", "-x", "c", resolve(src), "-o", obj]
        return cmd

    def build(self, w, subdir, extra_defs=()):
        bdir = os.path.join(self.build_root, w["name"], subdir)
        shutil.rmtree(bdir, ignore_errors=True)
        os.makedirs(bdir)
        objs, ctimes = [], {}
        for k, src in enumerate(w["srcs"]):
            path = resolve(src)
            if not os.path.isfile(path):
                raise Failure(f"missing source {path}; run bench/fetch.sh")
            obj = os.path.join(bdir, f"{k:02d}-{os.path.basename(path)}.o")
            cmd = self.compile_cmd(src, obj, w, extra_defs)
            log = os.path.join(bdir, f"{k:02d}.compile.log")
            wall, _, rss, rc = run_timed(cmd, log, log, bdir)
            if rc != 0:
                raise Failure(f"compile failed ({rc}): {shlex.join(cmd)}\n{tail(log)}")
            objs.append(obj)
            ctimes[os.path.basename(path)] = dict(seconds=round(wall, 4), max_rss_kib=rss)
        exe = os.path.join(bdir, w["name"])
        cmd = self.cc + self.cflags + self.ldflags + objs + ["-o", exe] + list(w.get("libs", []))
        log = os.path.join(bdir, "link.log")
        wall, _, _, rc = run_timed(cmd, log, log, bdir)
        if rc != 0:
            raise Failure(f"link failed ({rc}): {shlex.join(cmd)}\n{tail(log)}")
        size = dict(exe=elf_sizes(exe))
        osum = dict(text=0, rodata=0, eh_frame=0, data=0, bss=0)
        for o in objs:
            for k2, v in elf_sizes(o).items():
                osum[k2] += v
        size["obj"] = osum
        return exe, bdir, size, ctimes, round(wall, 4)

    def content_failure(self, path, msg, detail=""):
        """A Failure for output that failed a content check, saying so when
        the output file's file system is full after the run. A program's
        write past ENOSPC fails, and so can the flush of its buffered
        output at exit (C17 7.21.6.3p3, 7.21.7.3p3, 7.22.4.4p4; ENOSPC, or
        a short write, under POSIX); a program that ignores those errors
        and returns 0 reports success with its output cut short or empty,
        which a check then judges as if the program had printed that. This
        is a diagnostic only: the content checks decide (an output that
        fills the last block exactly is still accepted), and when the file
        system cannot be read the failure is reported without it. The
        outputs are on /dev/shm where it exists, else the default temporary
        directory; Docker's default /dev/shm is 64 MiB, which nightly.yml's
        long job's container has."""
        try:
            st = os.statvfs(path)
        except OSError:
            st = None
        if st is not None and st.f_bavail == 0:
            msg += (f" (the file system of {path} was full after the run, "
                    f"{st.f_blocks * st.f_frsize} bytes: the output may have been cut short)")
        return Failure(msg + (f"\n{detail}" if detail else ""))

    def check(self, w, spec, stdout_path, record_value=True):
        with open(stdout_path, "rb") as f:
            raw = f.read()
        text = raw.decode("utf-8", "replace")
        for r in spec.get("require", []):
            if not re.search(r, text):
                raise self.content_failure(stdout_path, f"{w['name']}: output lacks /{r}/", tail(stdout_path))
        for r in spec.get("forbid", []):
            if re.search(r, text):
                raise self.content_failure(stdout_path, f"{w['name']}: output matches forbidden /{r}/", tail(stdout_path))
        v = spec.get("value")
        if v is None or not record_value:
            return None
        if v == "sha256":
            got = hashlib.sha256(raw).hexdigest()
        else:
            m = re.search(v, text)
            if not m:
                raise self.content_failure(stdout_path, f"{w['name']}: output lacks /{v}/", tail(stdout_path))
            got = m.group(1)
        key = w.get("expected_key", w["name"])
        want = self.expected.get(key)
        if want is None:
            if self.a.update_expected:
                self.expected[key] = got
                self.expected_dirty = True
                self.log(f"  recorded expected value {got}")
                return "recorded"
            raise Failure(f"{w['name']}: no expected value {key} in bench/expected.tsv (observed {got}); "
                          "rerun with --update-expected to record it")
        if got != want:
            raise self.content_failure(stdout_path, f"{w['name']}: WRONG OUTPUT: check value {got}, expected {want}")
        return "ok"

    def argv(self, exe, args):
        return [exe] + [resolve(x) for x in args]

    def run_workload(self, w):
        name = w["name"]
        self.log(f"== {name}")
        exe, bdir, size, ctimes, ltime = self.build(w, "main")
        res = dict(suite=w["suite"], manifest_record=w["record"],
                   build_id=build_id(w), args=recorded_args(w),
                   size=size, compile=ctimes, link_seconds=ltime)
        if self.a.size_only:
            # Sizes come from the build alone; no workload binary is run, so
            # a size measurement cannot fail on a runtime check.
            res["check"] = "not run (--size-only)"
            return res
        out = os.path.join(self.outdir, name + ".out")
        err = os.path.join(bdir, "stderr.log")
        inp = None
        if "stdin" in w:
            # The standard input: the file, repeated, written once before
            # any run and read by every one (reference, validation, warm-up
            # and timed runs alike).
            inp = os.path.join(self.outdir, name + ".in")
            with open(resolve(w["stdin"]["file"]), "rb") as f:
                data = f.read()
            with open(inp, "wb") as f:
                f.write(data * w["stdin"]["repeat"])
            res["stdin"] = dict(file=w["stdin"]["file"][1], repeat=w["stdin"]["repeat"])
        if "reference" in w:
            ref = w["reference"]
            wall, _, _, rc = run_timed(self.argv(exe, ref["args"]), out, err, bdir, inp)
            if rc != 0:
                raise Failure(f"{name}: reference run exited {rc}\n{tail(err)}")
            with open(out, "rb") as f1, open(resolve(("cache", ref["file"])), "rb") as f2:
                if f1.read() != f2.read():
                    raise self.content_failure(out, f"{name}: output at {ref['args']} differs from upstream {ref['file']}")
            res["reference_check"] = dict(args=ref["args"], file=ref["file"], status="ok")
        if "validate" in w:
            v = w["validate"]
            # The validation build replaces the workload's defines (for
            # CoreMark, -DPERFORMANCE_RUN=1 becomes -DVALIDATION_RUN=1).
            vexe, vdir, _, _, _ = self.build(dict(w, defs=v["defs"]), "validate")
            wall, _, _, rc = run_timed(self.argv(vexe, v["args"]), out, err, vdir, inp)
            if rc != 0:
                raise Failure(f"{name}: validation run exited {rc}\n{tail(err)}")
            self.check(w, v["check"], out, record_value=False)
            res["validation_run"] = dict(args=v["args"], status="ok")
        walls, cpus, rsss, status = [], [], [], None
        for i in range(self.a.warmup + self.a.reps):
            wall, cpu, rss, rc = run_timed(self.argv(exe, w["args"]), out, err, bdir, inp)
            if rc != 0:
                raise Failure(f"{name}: run exited {rc}\n{tail(err)}")
            st = self.check(w, w["check"], out)
            status = status or st
            if i >= self.a.warmup:
                walls.append(wall)
                cpus.append(cpu)
                rsss.append(rss)
        med = statistics.median(walls)
        res["check"] = status or "ok"
        res["runtime"] = dict(
            median=round(med, 6), min=round(min(walls), 6), max=round(max(walls), 6),
            mean=round(statistics.fmean(walls), 6),
            stdev=round(statistics.stdev(walls), 6) if len(walls) > 1 else 0.0,
            rel_spread=round((max(walls) - min(walls)) / med, 4),
            cpu_median=round(statistics.median(cpus), 6),
            max_rss_kib=max(rsss), samples=[round(x, 6) for x in walls])
        self.log(f"  median {med:.4f}s  spread {res['runtime']['rel_spread']*100:.1f}%  "
                 f"exe load {size['exe']['load_memsz']}  obj text {size['obj']['text']}")
        return res

    def time_report_supported(self):
        """Whether the compiler writes lean-cc's --time-report JSON lines."""
        rep = os.path.join(self.outdir, "probe.jsonl")
        try:
            subprocess.run(self.cc + [f"--time-report={rep}", "--version"],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                           stdin=subprocess.DEVNULL, timeout=60)
            with open(rep, encoding="utf-8") as f:
                return isinstance(json.loads(f.readline()).get("passes"), list)
        except (OSError, ValueError, subprocess.TimeoutExpired, AttributeError):
            return False
        finally:
            if os.path.exists(rep):
                os.unlink(rep)

    def compile_time(self):
        c = COMPILE_TIME
        name = self.a.compile_input or c["name"]
        self.log(f"== compile time: {name} x{self.a.compile_reps}")
        bdir = os.path.join(self.build_root, "compile-time")
        shutil.rmtree(bdir, ignore_errors=True)
        os.makedirs(bdir)
        obj = os.path.join(bdir, "sqlite3.o" if not self.a.compile_input else "input.o")
        if self.a.compile_input:
            # Testing only (--compile-input): one compiler argument instead
            # of sqlite3.c and its includes and defines.
            cmd = self.cc + self.cflags + ["-c", self.a.compile_input_arg, "-o", obj]
        else:
            cmd = self.compile_cmd(c["src"], obj, c)
        log = os.path.join(bdir, "compile.log")
        report = os.path.join(bdir, "time-report.jsonl")
        per_pass = self.time_report_supported()
        walls, rsss, records = [], [], []
        for _ in range(self.a.compile_reps):
            for f in (obj, report):
                if os.path.exists(f):
                    os.unlink(f)
            wall, _, rss, rc = run_timed(cmd + ([f"--time-report={report}"] if per_pass else []),
                                         log, log, bdir)
            if rc != 0:
                raise Failure(f"compile failed ({rc}): {shlex.join(cmd)}\n{tail(log)}")
            walls.append(wall)
            rsss.append(rss)
            if per_pass:
                try:
                    with open(report, encoding="utf-8") as f:
                        lines = f.read().splitlines()
                    r = json.loads(lines[-1])
                    records.append(dict(passes=[dict(name=p["pass"], ns=int(p["ns"]))
                                                for p in r["passes"]],
                                        peak_rss_kb=int(r["peak_rss_kb"])))
                except (OSError, ValueError, IndexError, KeyError, TypeError) as e:
                    raise Failure(f"compile time: unreadable --time-report output {report}: {e}")
        med = statistics.median(walls)
        self.log(f"  median {med:.3f}s  peak rss {max(rsss)} KiB")
        if per_pass:
            order = list(dict.fromkeys(p["name"] for r in records for p in r["passes"]))
            pp = dict(source="--time-report", reps=records,
                      median_ns={n: int(statistics.median(
                          [sum(p["ns"] for p in r["passes"] if p["name"] == n) for r in records]))
                          for n in order},
                      peak_rss_kb=max(r["peak_rss_kb"] for r in records))
        else:
            pp = None
        res = dict(command=[os.path.basename(x) if x.startswith(CACHE)
                            else x.replace(CACHE, "$BENCH_CACHE").replace(REPO, "<repo>")
                            for x in cmd],
                   median=round(med, 4), min=round(min(walls), 4),
                   max=round(max(walls), 4), samples=[round(x, 4) for x in walls],
                   max_rss_kib=max(rsss), per_pass=pp)
        if pp is None:
            res["per_pass_note"] = "the compiler does not support --time-report"
        return {name: res}


def host_info(cpu):
    info = dict(machine=platform.machine(), kernel=platform.release())
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            m = re.search(r"(?m)^model name\s*:\s*(.*)$", f.read())
            info["cpu_model"] = m.group(1) if m else "unknown"
    except OSError:
        pass
    try:
        with open("/etc/os-release", encoding="utf-8") as f:
            m = re.search(r'(?m)^PRETTY_NAME="?(.*?)"?$', f.read())
            info["os"] = m.group(1) if m else "unknown"
    except OSError:
        pass
    try:
        info["libc"] = " ".join(platform.libc_ver())
    except Exception:
        pass
    # The exact C library package (the version alone, "2.34", does not
    # change with a distribution update).
    try:
        r = subprocess.run(["rpm", "-q", "--queryformat", "%{NAME}-%{VERSION}-%{RELEASE}.%{ARCH}\\n", "glibc.x86_64"], capture_output=True, text=True, timeout=30)
        info["libc_release"] = r.stdout.strip() if r.returncode == 0 else None
    except (OSError, subprocess.SubprocessError):
        info["libc_release"] = None
    # Machine identity: a salted hash of /etc/machine-id (systemd's
    # advice is never to publish the id itself). compare.py --targets
    # requires BASE and NEW to come from the same machine.
    try:
        with open("/etc/machine-id", encoding="ascii") as f:
            mid = f.read().strip()
        info["machine_id"] = hashlib.sha256(f"lvcc-bench:{mid}".encode()).hexdigest()[:32] if mid else None
    except OSError:
        info["machine_id"] = None
    info["pinned_cpu"] = cpu
    info["online_cpus"] = os.cpu_count()
    info["loadavg_start"] = list(os.getloadavg())
    return info


# Environment variables that change a compiler's options behind its
# command line (Clang's CCC_OVERRIDE_OPTIONS can rewrite -O0 to -O3; in
# its CL mode, as clang-cl, it also reads CL, whose options come first,
# and _CL_, whose options come last, and either may select another driver
# mode and level), so
# that the recorded flags would not be the flags used: removed from the
# environment before any compiler runs, and recorded as removed
# (protocol.unset_env), so a results file shows the check was applied.
UNSET_ENV = ["CCC_OVERRIDE_OPTIONS", "CL", "_CL_"]
# Inputs of a workload's run that the environment can name: the Lua
# interpreter's startup code (LUA_INIT_5_4, else LUA_INIT, a chunk or an
# @file it runs first). Removed and recorded the same way.
RUN_UNSET_ENV = ["LUA_INIT", "LUA_INIT_5_4"]
# GCC's variables that add to its search paths (headers, libraries, its own
# programs) or make it write dependency files: inputs and effects a
# results file does not record (C17 6.10.2's search is the
# implementation's). Removed and recorded the same way.
SEARCH_UNSET_ENV = ["CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "LIBRARY_PATH",
                    "GCC_EXEC_PREFIX", "COMPILER_PATH", "DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES"]


def source_info():
    """Where the run comes from: the checkout's commit (None if REPO is not
    the top of a git checkout), whether its tracked files had local changes, and,
    under GitHub Actions, the workflow run's URL (else None). The tracker
    shows them beside the numbers (docs/TRACKER.md)."""
    def git(*args):
        try:
            p = subprocess.run(["git", "-C", REPO, *args], capture_output=True, text=True, timeout=60)
        except (OSError, subprocess.TimeoutExpired):
            return None
        return p.stdout if p.returncode == 0 else None
    # Only REPO's own checkout: not one that encloses it.
    top = (git("rev-parse", "--show-toplevel") or "").strip()
    own = bool(top) and os.path.realpath(top) == os.path.realpath(REPO)
    head = (git("rev-parse", "--verify", "HEAD^{commit}") or "").strip() if own else ""
    commit = head if re.fullmatch(r"[0-9a-f]{40}", head) else None
    status = git("status", "--porcelain", "--untracked-files=no") if commit else None
    run = None
    env = os.environ
    if env.get("GITHUB_ACTIONS") == "true" and all(env.get(k) for k in
                                                   ("GITHUB_SERVER_URL", "GITHUB_REPOSITORY", "GITHUB_RUN_ID")):
        run = f"{env['GITHUB_SERVER_URL']}/{env['GITHUB_REPOSITORY']}/actions/runs/{env['GITHUB_RUN_ID']}"
    return dict(commit=commit, clean=None if status is None else status == "", run=run)


def main():
    for v in UNSET_ENV + RUN_UNSET_ENV + SEARCH_UNSET_ENV:
        os.environ.pop(v, None)
    ap = argparse.ArgumentParser(
        prog="bench/run.sh", allow_abbrev=False,
        description="Build, run and check the benchmark suite with one compiler. "
                    "Unrecognised arguments (e.g. -O1, -Os) are compiler flags.")
    ap.add_argument("--cc", help="compiler driver (also used to link); required except with --list")
    ap.add_argument("--ldflags", default="", help="extra link flags")
    ap.add_argument("--tag", help="name for this configuration (default: from cc and flags)")
    ap.add_argument("--out", help="results file (default: .cache/bench/results/<tag>.json)")
    ap.add_argument("--reps", type=int, default=5, help="timed runs per workload (default 5)")
    ap.add_argument("--warmup", type=int, default=1, help="untimed runs first (default 1)")
    ap.add_argument("--cpu", type=int, default=8, help="CPU to pin to (default 8; -1: no pinning)")
    ap.add_argument("--workloads", help="comma-separated subset (default: all)")
    ap.add_argument("--host-note", metavar="TEXT",
                    help="what the host is, recorded as host.note (bench/run-all.sh: the shared "
                         "development host, not the pinned machine); the tracker shows it")
    ap.add_argument("--mode", choices=["target", "smoke"], default="target",
                    help="target (default): the protocol, with CoreMark under its run rules "
                         "(at least 10 s per run); smoke: a short CoreMark run, for checking "
                         "the harness only. compare.py --targets accepts only target mode")
    ap.add_argument("--size-only", action="store_true",
                    help="build and measure size; do not time (skips the compile-time experiment)")
    ap.add_argument("--compile-reps", type=int, default=3,
                    help="repetitions of the sqlite3.c compile-time measurement (0: skip)")
    ap.add_argument("--compile-time-only", action="store_true",
                    help="run only the compile-time experiment, no workloads")
    ap.add_argument("--compile-input",
                    help="testing: in the compile-time experiment, compile this one compiler "
                         "argument (e.g. --compile-input=tests/fixtures/two-unit/a.c) "
                         "instead of sqlite3.c; the result is not protocol-grade")
    ap.add_argument("--update-expected", action="store_true",
                    help="record missing entries of bench/expected.tsv from this run")
    ap.add_argument("--list", action="store_true", help="list workloads and exit")
    a, extra = ap.parse_known_args()
    a.cflags = extra
    if a.list:
        for w in WORKLOADS:
            print(f"{w['name']:20} {w['suite']}")
        return 0
    if not a.cc:
        ap.error("the following arguments are required: --cc")
    if a.reps < 1:
        ap.error("--reps must be at least 1")
    if not a.tag:
        a.tag = re.sub(r"[^A-Za-z0-9.+-]+", "_",
                       os.path.basename(shlex.split(a.cc)[0]) + "".join(extra)).lstrip(".") or "cc"
    # The tag names the build directory under $BENCH_CACHE/build, which is
    # deleted and recreated: it must be one plain path component.
    if not TAG_RE.fullmatch(a.tag):
        ap.error(f"--tag {a.tag!r}: must be one path component of letters, digits and . + _ - "
                 "(starting with a letter or digit)")
    if a.compile_time_only and a.workloads:
        ap.error("--compile-time-only and --workloads are exclusive")
    if a.compile_time_only and (a.size_only or a.compile_reps < 1):
        ap.error("--compile-time-only needs the compile-time experiment "
                 "(not --size-only or --compile-reps 0)")
    if a.cpu >= 0:
        os.sched_setaffinity(0, {a.cpu})
    sel = [target_mode(w) for w in WORKLOADS] if a.mode == "target" else WORKLOADS
    if a.compile_time_only:
        sel = []
    elif a.workloads:
        names = a.workloads.split(",")
        unknown = set(names) - {w["name"] for w in WORKLOADS}
        if unknown:
            ap.error(f"unknown workloads: {', '.join(sorted(unknown))}")
        sel = [w for w in sel if w["name"] in names]

    # The compile-time experiment belongs to a full run; --size-only and a
    # --workloads subset skip it.
    do_compile_time = (a.compile_reps > 0 and not a.size_only
                       and (a.compile_time_only or not a.workloads))
    # Verify exactly the manifest records whose cached files this run
    # compiles or reads, and require each to be of kind "bench", before
    # anything is built. A --compile-input naming a file in the cache must
    # verify against its owning record; one outside the cache needs none.
    ci_records = []
    # A GCC response file (@FILE, also as an option's value) would make the
    # compiler read arguments, and so inputs, that are not checked here.
    if a.compile_input and (a.compile_input.startswith("@") or (
            a.compile_input.startswith("-") and "=" in a.compile_input
            and a.compile_input.split("=", 1)[1].startswith("@"))):
        ap.error(f"--compile-input {a.compile_input!r}: response files (@FILE) are not accepted")
    if do_compile_time and a.compile_input:
        # The compile directory must exist for an option VALUE relative to
        # it to be checked (twenty-fifth review: on a fresh tag it did not,
        # so such a VALUE was skipped, then opened unverified by the
        # compiler). compile_time() recreates it at the same path.
        ci_bdir = os.path.join(CACHE, "build", a.tag, "compile-time")
        try:
            os.makedirs(ci_bdir, exist_ok=True)
        except OSError as e:
            print(f"run.sh: cannot create {ci_bdir}: {e}", file=sys.stderr)
            return 2
        try:
            ci_records = compile_input_records(a.compile_input, ci_bdir)
        except InputRefused as e:
            print(f"run.sh: --compile-input {a.compile_input!r} refused: {e}", file=sys.stderr)
            return 1
        if "." in ci_records:
            print(f"run.sh: --compile-input {a.compile_input!r} names the bench cache "
                  "directory itself, not a file of a manifest record", file=sys.stderr)
            return 1
    records = list(dict.fromkeys(
        [w["record"] for w in sel if w["record"] != REPO_RECORD]
        + ([COMPILE_TIME["record"]] if do_compile_time and not a.compile_input else [])
        + ci_records))
    try:
        check_record_paths()
    except Failure as e:
        print(f"run.sh: {e}", file=sys.stderr)
        return 2
    if records and not verify_inputs(records):
        print("run.sh: benchmark inputs missing or corrupt, or a used record is not "
              f"kind: bench (records {', '.join(records)}); run bench/fetch.sh", file=sys.stderr)
        return 1
    # The compiler runs in its own directory: a --compile-input that is not
    # an option is passed absolute, resolved from the caller's directory as
    # the kernel resolves it (fs_path), so that it names the file
    # compile_input_records checked.
    a.compile_input_arg = compile_input_arg(a.compile_input)

    b = Bench(a)
    try:
        # With the run's --no-default-config, if it has one: Clang 16 and
        # later load their default configuration file for --version too,
        # and one that adds an option such as -dumpmachine would replace
        # the version banner the results are labelled by.
        probe = b.cc + [f for f in a.cflags if f == "--no-default-config"] + ["--version"]
        ver = subprocess.run(probe, capture_output=True, text=True).stdout.splitlines()
    except OSError as e:
        print(f"run.sh: cannot run {a.cc}: {e}", file=sys.stderr)
        return 2
    results = dict(
        schema=SCHEMA, tag=a.tag,
        date=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        cc=a.cc, cc_argv=b.cc, cc_resolved=b.cc[0], cc_version=ver[0] if ver else "unknown",
        cflags=a.cflags, ldflags=b.ldflags,
        host=dict(host_info(a.cpu if a.cpu >= 0 else None), **({"note": a.host_note} if a.host_note else {})),
        source=source_info(),
        protocol=dict(version=PROTOCOL_VERSION, mode=a.mode,
                      metric="wall-clock seconds of the whole process", statistic="median",
                      reps=a.reps, warmup=a.warmup, size_only=a.size_only,
                      workloads="all" if not (a.workloads or a.compile_time_only)
                      else [w["name"] for w in sel],
                      compile_reps=a.compile_reps, compile_input=a.compile_input,
                      # run.sh verified the inputs against this manifest
                      # (BENCH_MANIFEST overrides it only in the tests).
                      manifest=os.environ.get("BENCH_MANIFEST", "tests/MANIFEST"),
                      inputs=input_fingerprints(),
                      unset_env=UNSET_ENV + RUN_UNSET_ENV + SEARCH_UNSET_ENV,
                      doc="docs/BENCHMARKS.md"),
        workloads={}, failures={})
    try:
        check_repo_include_dirs()
        check_quoted_includes()
    except Failure as e:
        print(f"run.sh: {e}", file=sys.stderr)
        return 2
    failed = False
    cleanup_failed = False
    for w in sel:
        if cleanup_failed:
            break
        try:
            results["workloads"][w["name"]] = b.run_workload(w)
        except Failure as e:
            failed = True
            results["failures"][w["name"]] = str(e).splitlines()[0]
            print(f"  FAILED: {e}", file=sys.stderr, flush=True)
        finally:
            # The workload's scratch output and standard input, removed
            # when its attempt ends, failed or not, so the workloads'
            # outputs do not pile up in the scratch directory (bg-fasta's
            # alone is 25 MB; all of them, 120 MB, overflowed the 64 MiB
            # /dev/shm of nightly.yml's container from dsum on).
            # A removal that fails stops the run (the scratch space is not
            # freed), with the results so far written.
            for ext in (".out", ".in"):
                f = os.path.join(b.outdir, w["name"] + ext)
                try:
                    os.unlink(f)
                except FileNotFoundError:
                    pass
                except OSError as e:
                    failed = cleanup_failed = True
                    results["failures"]["scratch-cleanup"] = f"cannot remove {f}: {e}"
                    print(f"  FAILED: cannot remove {f}: {e}; no further workload runs",
                          file=sys.stderr, flush=True)
    if do_compile_time:
        try:
            results["compile_time"] = b.compile_time()
        except Failure as e:
            failed = True
            results["failures"]["compile-time"] = str(e).splitlines()[0]
            print(f"  FAILED: {e}", file=sys.stderr)
    results["host"]["loadavg_end"] = list(os.getloadavg())
    idle = idle_problem(results["host"])
    if idle:
        print(f"warning: the host was not idle ({idle}); "
              "these numbers are not protocol-grade (docs/BENCHMARKS.md)", file=sys.stderr)
    if b.expected_dirty:
        save_expected(b.expected)
    shutil.rmtree(b.outdir, ignore_errors=True)
    out = a.out or os.path.join(CACHE, "results", a.tag + ".json")
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    with open(out, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=1, sort_keys=False)
        f.write("\n")
    print(f"results: {out}")
    if failed:
        print(f"FAILURES: {', '.join(results['failures'])}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
