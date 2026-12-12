#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) the lean-verified-c-compiler contributors
#
# tests/bench-smoke.sh: offline tests of the benchmark scripts (bench/).
# Invoked by tests/run.sh; needs no network and no fetched input. The
# entry points are run as docs/BENCHMARKS.md documents them (bench/fetch.sh,
# bench/run.sh, from the repository root), against a small local manifest
# and a fake cache whose files stand in for the real inputs.
# Prints one PASS/FAIL line per test; exits non-zero if any test fails.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
rel=tests/out/bench-smoke          # relative to $root, on purpose
t="$root/$rel"
rm -rf "$t"; mkdir -p "$t"
fails=0; passes=0
pass() { passes=$((passes+1)); echo "PASS bench: $1"; }
fail() { fails=$((fails+1)); echo "FAIL bench: $1"; }
py() { python3 -I "$@"; }
json_has() { # file python-expression-over-d
  py -c 'import json,sys
d = json.load(open(sys.argv[1]))
sys.exit(0 if eval(sys.argv[2]) else 1)' "$1" "$2"
}

# --- Entry points are executable (in the checkout and in git's index).
for f in bench/fetch.sh bench/run.sh tests/run.sh tests/bench-smoke.sh \
         scripts/audit.sh scripts/audit-selftest.sh scripts/check-axioms.sh; do
  mode=$(git ls-files -s -- "$f" 2>/dev/null | cut -d' ' -f1)
  if [ -x "$f" ] && { [ -z "$mode" ] || [ "$mode" == 100755 ]; }; then pass "$f is executable"
  else fail "$f is not executable (mode ${mode:-?})"; fi
done

# --- A local manifest and cache: one record with a plain file and an
#     archive, already in the cache with the right checksums, so fetch.sh
#     never downloads (the URLs are unreachable on purpose).
mkdir -p "$t/src/pkg" "$t/cache/demo"
printf 'int demo(void) { return 1; }\n' > "$t/src/pkg/a.c"
printf '#define DEMO 1\n' > "$t/src/pkg/b.h"
tar -czf "$t/cache/demo/demo.tar.gz" -C "$t/src" pkg
printf 'plain\n' > "$t/cache/demo/plain.txt"
sha() { sha256sum "$1" | cut -c1-64; }
cat > "$t/MANIFEST" <<EOF
[demo]
upstream: https://example.invalid/
fetch: $(sha "$t/cache/demo/plain.txt") plain.txt https://example.invalid/plain.txt
fetch: $(sha "$t/cache/demo/demo.tar.gz") demo.tar.gz https://example.invalid/demo.tar.gz
unpack: demo.tar.gz
select: $(sha "$t/src/pkg/a.c") pkg/a.c
EOF
export BENCH_MANIFEST="$t/MANIFEST" BENCH_CACHE="$rel/cache"

bench/fetch.sh --help | grep -q "verify-only" && pass "fetch.sh --help" || fail "fetch.sh --help"
bench/fetch.sh > "$t/fetch.log" 2>&1 && pass "fetch.sh unpacks a cached record offline" \
  || { fail "fetch.sh (offline)"; cat "$t/fetch.log"; }
bench/fetch.sh --verify-only > /dev/null 2>&1 && pass "fetch.sh --verify-only on a good cache" \
  || fail "fetch.sh --verify-only on a good cache"
u="$t/cache/demo/unpacked/pkg"
expect_refused() { # description
  if bench/fetch.sh --verify-only > "$t/v.log" 2>&1; then fail "$1 not detected"
  elif grep -q "differs from its verified archives\|checksum mismatch\|missing or corrupt" "$t/v.log"; then pass "$1 detected"
  else fail "$1: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
  bench/fetch.sh > /dev/null 2>&1   # repair from the (verified) archive
}
# An unpacked file that no select line names: only re-verification
# against the archive can notice the edit.
printf '#define DEMO 2\n' > "$u/b.h";     expect_refused "edited extracted header (archive unchanged)"
printf 'x\n' >> "$u/a.c";                 expect_refused "edited extracted source (archive unchanged)"
printf 'int x;\n' > "$u/planted.h";       expect_refused "file added to an extracted tree"
rm -f "$u/b.h";                           expect_refused "file removed from an extracted tree"
bench/fetch.sh --verify-only > /dev/null 2>&1 && grep -q "DEMO 1" "$u/b.h" \
  && pass "fetch.sh re-extracts a modified tree" || fail "fetch.sh repair"
cp "$t/cache/demo/demo.tar.gz" "$t/good.tar.gz"; printf 'x' >> "$t/cache/demo/demo.tar.gz"
expect_refused "corrupted archive"
cp "$t/good.tar.gz" "$t/cache/demo/demo.tar.gz"

# --- run.sh as documented. It verifies the inputs with fetch.sh first.
bench/run.sh --cc gcc --help > "$t/help.txt" 2>&1 && grep -q -- "--size-only" "$t/help.txt" \
  && pass "run.sh --cc gcc --help" || fail "run.sh --help: $(tail -3 "$t/help.txt")"
bench/run.sh --cc gcc --list > "$t/list.txt" 2>&1 && grep -q "^coremark " "$t/list.txt" \
  && pass "run.sh --cc gcc --list" || fail "run.sh --list: $(tail -3 "$t/list.txt")"
if BENCH_CACHE="$t/empty" bench/run.sh --cc gcc --list > "$t/e.log" 2>&1; then fail "run.sh with an empty cache must refuse"
else grep -q "inputs missing or corrupt" "$t/e.log" && pass "run.sh refuses unverified inputs" || fail "run.sh empty cache: wrong diagnostic"; fi
bench/run.sh --cc gcc --workloads coremark --compile-time-only > /dev/null 2>&1 \
  && fail "run.sh: --workloads with --compile-time-only must be rejected" || pass "run.sh rejects contradictory options"

# Fake inputs at the real paths: a one-line "sqlite3.c" for the
# compile-time experiment, and an "nbody" program with its "reference
# output". The real workloads' other inputs are missing and fail.
sq="$t/cache/sqlite/unpacked/sqlite-amalgamation-3550000"
mkdir -p "$sq" "$t/cache/benchmarksgame/unpacked/nbody" "$t/bin"
printf 'int sqlite3_fake(void) { return 3; }\n' > "$sq/sqlite3.c"
printf '#include <stdio.h>\nint main(void) { puts("nbody"); return 0; }\n' \
  > "$t/cache/benchmarksgame/unpacked/nbody/nbody.gcc"
printf 'nbody\n' > "$t/cache/benchmarksgame/nbody-output.txt"
# A compiler named by a relative path (a wrapper around gcc).
printf '#!/bin/sh\nexec gcc "$@"\n' > "$t/bin/mycc"; chmod +x "$t/bin/mycc"

# --- Relative paths: the build runs in its own directory, so a relative
#     compiler path and a relative BENCH_CACHE must be resolved first.
bench/run.sh --cc "$rel/bin/mycc" -O1 --compile-time-only --compile-reps 1 --cpu -1 \
    --out "$rel/relcc.json" > "$t/relcc.log" 2>&1 \
  && json_has "$t/relcc.json" '"sqlite3.c" in d["compile_time"]' \
  && pass "relative --cc path" || fail "relative --cc path: $(tail -3 "$t/relcc.log")"
bench/run.sh --cc gcc -O1 --compile-time-only --compile-reps 1 --cpu -1 \
    --out "$rel/relcache.json" > "$t/relcache.log" 2>&1 \
  && json_has "$t/relcache.json" '"sqlite3.c" in d["compile_time"]' \
  && pass "relative BENCH_CACHE" || fail "relative BENCH_CACHE: $(tail -3 "$t/relcache.log")"

# --- --size-only measures sizes and skips the compile-time experiment.
bench/run.sh --cc gcc -O0 --size-only --cpu -1 --out "$rel/size.json" > /dev/null 2>&1
if json_has "$t/size.json" '"exe" in d["workloads"]["bg-nbody"]["size"] and "compile_time" not in d and "compile-time" not in d["failures"] and d["protocol"]["size_only"]'; then
  pass "--size-only: sizes, no compile-time experiment"
else fail "--size-only"; fi
bench/run.sh --cc gcc -O0 --cpu -1 --reps 1 --warmup 0 --compile-reps 1 --out "$rel/full.json" > /dev/null 2>&1
json_has "$t/full.json" '"compile_time" in d and d["compile_time"]["sqlite3.c"]["per_pass"] is None' \
  && pass "a full run includes the compile-time experiment" || fail "full run: compile time"

# --- Per-pass timings from the driver's --time-report, on the fixture.
cc="$root/.lake/build/bin/lean-cc"
if [ -x "$cc" ]; then
  bench/run.sh --cc .lake/build/bin/lean-cc -O1 --compile-time-only --compile-reps 2 --cpu -1 \
      --compile-input=--fixture=two-unit/a --out "$rel/perpass.json" > "$t/perpass.log" 2>&1
  if json_has "$t/perpass.json" 'len(d["compile_time"]["--fixture=two-unit/a"]["per_pass"]["reps"]) == 2 and all(any(p["name"] == "placeholder-backend:two-unit/a" and p["ns"] > 0 for p in r["passes"]) and r["peak_rss_kb"] > 0 for r in d["compile_time"]["--fixture=two-unit/a"]["per_pass"]["reps"]) and "placeholder-backend:two-unit/a" in d["compile_time"]["--fixture=two-unit/a"]["per_pass"]["median_ns"]'; then
    pass "compile time records lean-cc's per-pass --time-report"
  else fail "per-pass compile time: $(tail -3 "$t/perpass.log")"; fi
else
  echo "SKIP bench: per-pass compile time (lean-cc not built)"
fi

# --- compare.py.
res="$root/bench/results"
# Size-only comparisons have no runtime summary: strict JSON (null, not NaN).
py bench/compare.py "$res/gcc-O1.json" "$res/gcc-Os-size.json" --json "$t/cmp-size.json" > /dev/null \
  && py -c 'import json,sys
def bad(c): raise ValueError("non-standard JSON constant " + c)
d = json.loads(open(sys.argv[1]).read(), parse_constant=bad)
assert d["runtime_geomean"] is None and d["size"], d["runtime_geomean"]' "$t/cmp-size.json" \
  && pass "compare.py --json is strict JSON for a size-only comparison" || fail "compare.py strict JSON"
# Protocol-grade inputs: the checked-in gcc -O1 results with the metadata of
# a protocol run (synthesised here; the real one needs the pinned machine).
py -c 'import json,sys
d = json.load(open(sys.argv[1]))
d["protocol"].update(version=2, mode="target", reps=5, warmup=1, size_only=False,
                     workloads="all", compile_reps=3, compile_input=None, manifest="tests/MANIFEST")
d["cc_version"] = "gcc (GCC) 11.5.0 20240719 (Red Hat 11.5.0-5)"
d["host"].update(cpu_model="AMD EPYC 9R14", pinned_cpu=8, loadavg_start=[0.1]*3, loadavg_end=[0.2]*3)
for w in d["workloads"].values():
    if "runtime" in w: w["runtime"]["rel_spread"] = 0.01
json.dump(d, open(sys.argv[2], "w"))
d["cflags"] = ["-O0"]
json.dump(d, open(sys.argv[3], "w"))' "$res/gcc-O1.json" "$t/proto-O1.json" "$t/proto-O0.json"
py bench/compare.py "$t/proto-O1.json" "$t/proto-O1.json" --targets > "$t/c1.txt"; rc=$?
[ $rc -eq 0 ] && grep -q "PASS  runtime geomean" "$t/c1.txt" && pass "compare.py --targets: PASS on protocol-grade inputs" \
  || fail "compare.py --targets on protocol-grade inputs (rc=$rc)"
py bench/compare.py "$t/proto-O0.json" "$t/proto-O0.json" --targets --json "$t/c0.json" > "$t/c0.txt"; rc=$?
if [ $rc -eq 2 ] && ! grep -q "PASS" "$t/c0.txt" && grep -q "BASE: flags.*not exactly -O1" "$t/c0.txt" \
   && json_has "$t/c0.json" 'd["targets_verdict"].startswith("no verdict")'; then
  pass "compare.py --targets: no PASS with a gcc -O0 base"
else fail "compare.py --targets with a gcc -O0 base (rc=$rc)"; fi
py bench/compare.py "$res/gcc-O0.json" "$res/gcc-O0.json" --targets > "$t/c00.txt"; rc=$?
[ $rc -eq 2 ] && ! grep -q "PASS" "$t/c00.txt" && pass "compare.py --targets: checked-in -O0 against itself gets no verdict" \
  || fail "compare.py --targets: checked-in -O0 (rc=$rc)"
py bench/compare.py "$res/gcc-O1.json" "$res/gcc-O0.json" > /dev/null \
  && pass "compare.py: informal ratios without --targets" || fail "compare.py informal"

echo "bench: $passes passed, $fails failed"
[ "$fails" -eq 0 ]
