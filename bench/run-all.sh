#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# bench/run-all.sh [--out DIR] [--cpu N]
#   Measures the whole results set the tracker reads (bench/results/,
#   docs/BENCHMARKS.md, *Re-running the results set*) on this host, one
#   configuration after another: gcc14-gcc and clang-20
#   --no-default-config at -O0 to -O3, lean-cc -O1 (this checkout's, built
#   first), and gcc14-gcc -Os sizes only; then the compare.py reports.
#   Each run.sh runs under a memory cap (systemd-run, MemoryMax=32G, no
#   swap), pinned to the one CPU N (default 8), with --host-note recording
#   that the host is the shared development host, not the pinned machine.
#   Run one at a time, on a checkout with no local changes (it refuses
#   one with changes); the baselines must be the pinned versions. The
#   files are written to a staging directory inside DIR (default
#   bench/results) and checked; only then do they replace every .json and
#   .txt file of DIR (other files stay). Run bench/fetch.sh first;
#   BENCH_CACHE is passed on.
set -euo pipefail
unset CDPATH
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd -- "$here/.." && pwd)
out="$repo/bench/results"
cpu=8
note="the shared development host, not the pinned machine (bench/run-all.sh)"
while [ $# -gt 0 ]; do
  case $1 in
    --out) [ $# -ge 2 ] || { echo "run-all.sh: --out needs a directory" >&2; exit 2; }; out=$2; shift 2 ;;
    --cpu) [[ ${2-} =~ ^[0-9]+$ ]] || { echo "run-all.sh: --cpu needs a CPU number" >&2; exit 2; }; cpu=$2; shift 2 ;;
    -h|--help) sed -n '5,19p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "run-all.sh: unknown argument '$1' (see --help)" >&2; exit 2 ;;
  esac
done
die() { echo "run-all.sh: $*" >&2; exit 1; }
mkdir -p -- "$out"
out=$(cd -- "$out" && pwd)
command -v systemd-run > /dev/null || { echo "run-all.sh: systemd-run not found (the memory cap needs it)" >&2; exit 2; }
capped() { systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 "$@"; }

# The baselines: exactly the pinned toolchain's version banners
# (bench/compare.py PINNED_GCC, PINNED_CLANG), probed as run.py probes them.
# run.py removes UNSET_ENV from the compilers' environment; so does the probe.
pins=$(python3 -I -c 'import sys; sys.path.insert(0, sys.argv[1]); import compare, run
print(compare.PINNED_GCC); print(compare.PINNED_CLANG); print(" ".join("-u " + v for v in run.UNSET_ENV))' "$here")
pin_gcc=$(sed -n 1p <<< "$pins"); pin_clang=$(sed -n 2p <<< "$pins"); unset_args=$(sed -n 3p <<< "$pins")
# shellcheck disable=SC2086
banner() { env $unset_args "$@" --version 2> /dev/null | head -n 1 || true; }
[ "$(banner gcc14-gcc)" = "$pin_gcc" ] || die "gcc14-gcc is not the pinned '$pin_gcc' (docs/BENCHMARKS.md, *The baseline compilers and flags*)"
[ "$(banner clang-20 --no-default-config)" = "$pin_clang" ] || die "clang-20 is not the pinned '$pin_clang' (docs/BENCHMARKS.md, *The baseline compilers and flags*)"

# The checkout measured: its commit, with no local changes; every file must
# record it.
head=$(git -C "$repo" rev-parse --verify 'HEAD^{commit}') || die "$repo is not a git checkout"
[ -z "$(git -C "$repo" status --porcelain --untracked-files=no)" ] || die "the checkout has local changes; commit them first"

# lean-cc from this checkout, found on PATH as lean-cc (the name the
# tracker keys its results by). Lake's parallelism is capped on the shared host.
(cd -- "$repo" && LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-16} capped lake build lean-cc)
export PATH="$repo/.lake/build/bin:$PATH"

# The checkout's own tests/MANIFEST (BENCH_MANIFEST is the tests' override).
unset BENCH_MANIFEST
new=$(mktemp -d "$out/.run-all.XXXXXX")
trap 'rm -rf -- "$new"' EXIT
# NAME, then run.sh's arguments.
configs=(
  "gcc-O0 --cc gcc14-gcc -O0"
  "gcc-O1 --cc gcc14-gcc -O1"
  "gcc-O2 --cc gcc14-gcc -O2"
  "gcc-O3 --cc gcc14-gcc -O3"
  "clang-O0 --cc clang-20 --no-default-config -O0"
  "clang-O1 --cc clang-20 --no-default-config -O1"
  "clang-O2 --cc clang-20 --no-default-config -O2"
  "clang-O3 --cc clang-20 --no-default-config -O3"
  "lean-cc-O1 --cc lean-cc -O1"
  "gcc-Os-size --cc gcc14-gcc -Os --size-only"
)
for c in "${configs[@]}"; do
  read -r name args <<< "$c"
  echo "== $name ($(date -u +%H:%M:%SZ))" >&2
  rc=0
  # shellcheck disable=SC2086 # ARGS is a list of words
  capped "$here/run.sh" $args --cpu "$cpu" --host-note "$note" --tag "run-all-$name" \
    --out "$new/$name.json" || rc=$?
  # lean-cc refuses what it does not compile yet: those workloads are
  # recorded as failures (exit 1), checked below to be refusals only. A
  # baseline must measure everything.
  if [ ! -s "$new/$name.json" ] || { [ $rc -ne 0 ] && [ "$name" != lean-cc-O1 ]; } || [ $rc -gt 1 ]; then
    die "$name failed (exit $rc); $out is unchanged"
  fi
done
# Every file: this commit, clean, the host note, the checkout's input
# fingerprints; a baseline with no failure; lean-cc's failures only its
# compile refusals (exit 1), never a failed run, output check or link.
python3 -I -c 'import glob, json, os, sys
d, head, note, here = sys.argv[1:]
sys.path.insert(0, here)
import run
fps = run.input_fingerprints()
bad = []
for p in sorted(glob.glob(os.path.join(d, "*.json"))):
    n, b = os.path.basename(p)[:-5], json.load(open(p))
    src, host = b.get("source") or {}, b.get("host") or {}
    if src.get("commit") != head or src.get("clean") is not True or host.get("note") != note:
        bad.append(f"{n}: not measured at {head[:12]} with no local changes and the host note")
    if (b.get("protocol") or {}).get("inputs") != fps:
        bad.append(f"{n}: input fingerprints are not the checkout'"'"'s")
    fails = b.get("failures") or {}
    if n != "lean-cc-O1" and fails:
        bad.append(f"{n}: failures: {sorted(fails)}")
    other = sorted(k for k, v in fails.items() if not str(v).startswith("compile failed (1): "))
    if n == "lean-cc-O1" and other:
        bad.append(f"{n}: failures other than compile refusals: {other}")
sys.exit("\n".join(bad) if bad else 0)' "$new" "$head" "$note" "$here" || die "the staged files are not one clean run; $out is unchanged"

# The reports: the informal ones must succeed; the targets one gives a
# verdict or, on this host, none (exit 2), and must say which.
python3 -I "$here/compare.py" "$new/gcc-O1.json" "$new/gcc-O0.json" > "$new/gcc-O0-vs-O1.txt" || die "compare.py failed"
python3 -I "$here/compare.py" "$new/gcc-O1.json" "$new/gcc-Os-size.json" > "$new/gcc-Os-vs-O1-size.txt" || die "compare.py failed"
rc=0; python3 -I "$here/compare.py" "$new/gcc-O1.json" "$new/lean-cc-O1.json" --targets > "$new/lean-cc-O1-vs-gcc-O1.txt" || rc=$?
{ [ $rc -le 2 ] && grep -q "^targets" "$new/lean-cc-O1-vs-gcc-O1.txt"; } || die "compare.py --targets failed (exit $rc)"

# Publication: the staged set replaces every .json and .txt file of OUT
# (git restores OUT if this is interrupted).
for f in "$out"/*.json "$out"/*.txt; do
  [ -e "$f" ] || continue
  rm -f -- "$f" || die "could not remove $f; restore $out from git (git checkout -- $out)"
done
for f in "$new"/*.json "$new"/*.txt; do
  mv -f -- "$f" "$out/" || die "could not move $f; restore $out from git (git checkout -- $out)"
done
echo "run-all.sh: wrote $(cd -- "$out" && ls ./*.json ./*.txt | wc -l) files to $out, measured at ${head:0:12}" >&2
