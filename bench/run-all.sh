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
#   The files are written to a new directory beside DIR (default
#   bench/results) and replace DIR's .json and .txt files only when every
#   configuration has produced its file. Run bench/fetch.sh first;
#   BENCH_CACHE is passed on.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(cd "$here/.." && pwd)
out="$repo/bench/results"
cpu=8
note="the shared development host, not the pinned machine (bench/run-all.sh)"
while [ $# -gt 0 ]; do
  case $1 in
    --out) [ $# -ge 2 ] || { echo "run-all.sh: --out needs a directory" >&2; exit 2; }; out=$2; shift 2 ;;
    --cpu) [[ ${2-} =~ ^[0-9]+$ ]] || { echo "run-all.sh: --cpu needs a CPU number" >&2; exit 2; }; cpu=$2; shift 2 ;;
    -h|--help) sed -n '5,17p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "run-all.sh: unknown argument '$1' (see --help)" >&2; exit 2 ;;
  esac
done
mkdir -p "$out"
out=$(cd "$out" && pwd)
command -v gcc14-gcc > /dev/null || { echo "run-all.sh: gcc14-gcc not found (docs/BENCHMARKS.md, *The baseline compilers and flags*)" >&2; exit 2; }
command -v clang-20 > /dev/null || { echo "run-all.sh: clang-20 not found (docs/BENCHMARKS.md, *The baseline compilers and flags*)" >&2; exit 2; }
command -v systemd-run > /dev/null || { echo "run-all.sh: systemd-run not found (the memory cap needs it)" >&2; exit 2; }
capped() { systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 "$@"; }

# lean-cc from this checkout, found on PATH as lean-cc (the name the
# tracker keys its results by).
(cd "$repo" && capped lake build lean-cc)
export PATH="$repo/.lake/build/bin:$PATH"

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
  # recorded as failures (exit 1), the rest measured. A baseline must
  # measure everything.
  if [ ! -s "$new/$name.json" ] || { [ $rc -ne 0 ] && [ "$name" != lean-cc-O1 ]; } || [ $rc -gt 1 ]; then
    echo "run-all.sh: $name failed (exit $rc); $out is unchanged" >&2
    exit 1
  fi
done
report() { python3 -I "$here/compare.py" "$@" || true; }
report "$new/gcc-O1.json" "$new/gcc-O0.json" > "$new/gcc-O0-vs-O1.txt"
report "$new/gcc-O1.json" "$new/gcc-Os-size.json" > "$new/gcc-Os-vs-O1-size.txt"
report "$new/gcc-O1.json" "$new/lean-cc-O1.json" --targets > "$new/lean-cc-O1-vs-gcc-O1.txt"
for f in "$new"/*.json "$new"/*.txt; do
  mv -f -- "$f" "$out/"
done
echo "run-all.sh: wrote $(cd "$out" && ls ./*.json ./*.txt | wc -l) files to $out" >&2
