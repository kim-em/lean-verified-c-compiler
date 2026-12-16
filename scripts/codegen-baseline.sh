#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# codegen-baseline.sh [--reps N] [--seeds N] [--cc PATH] [--out FILE]:
# code size and compile time of lean-cc on the test corpus
# (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*;
# docs/design/SSA.md, *The baseline*). Build the compiler first with
# `lake build lean-cc`: the script measures whatever binary is there.
#
# The corpus is every C source under tests/ that is not generated output
# (tests/out), not an intake rejection test (tests/intake/reject) and not
# a build-system fixture (tests/build-systems, whose `config.h` the build
# systems generate), plus
# the difftest generator's programs at seeds 1..N (default 50; 0 for
# none) with the default features and with `+loops,+switch,+goto`. Each
# file is compiled with `lean-cc -c` N times (default 3, at least 1).
# Code size is the object's `.text` size. Compile time is the median over
# the repetitions (the mean of the two middle readings for an even count)
# of the `compileUnit` pass of `--time-report` (the compiler proper,
# without the frontend and the assembler) and of the whole invocation's
# wall time.
#
# Output (TSV, one row per file, sorted by name): file, status, text
# bytes, compileUnit ns (median), wall ns (median). The status is `ok`,
# `rejected` (lean-cc exits 1 and its last diagnostic is the driver's
# rejection, `outside the slice (...)` or `rejected by lean-c-frontend`),
# or `failed` (anything else: a crash, an assembler failure, a missing
# include, a missing object, or a time report without a valid positive
# `compileUnit:` reading). A last row `TOTAL` sums the `ok` rows. Rejected files stay in
# the table, so that a later PR that accepts more is visible. If any file
# failed, the script prints its diagnostics and exits 1 after writing the
# table, so a failure cannot pass for a rejection.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cc="$root/.lake/build/bin/lean-cc"
reps=3
seeds=50
out=/dev/stdout
usage() { echo "usage: $0 [--reps N] [--seeds N] [--cc PATH] [--out FILE]" >&2; exit 2; }
while [ $# -gt 0 ]; do
  case "$1" in
    --reps|--seeds|--cc|--out) [ $# -ge 2 ] || usage ;;
  esac
  case "$1" in
    --reps) reps=$2; shift 2 ;;
    --seeds) seeds=$2; shift 2 ;;
    --cc) cc=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    *) usage ;;
  esac
done
case "$reps" in ''|*[!0-9]*) echo "--reps: not a number: $reps" >&2; exit 2 ;; esac
case "$seeds" in ''|*[!0-9]*) echo "--seeds: not a number: $seeds" >&2; exit 2 ;; esac
[ "$reps" -ge 1 ] || { echo "--reps: at least 1" >&2; exit 2; }
case "$cc" in /*) ;; *) cc="$PWD/$cc" ;; esac
[ -x "$cc" ] || { echo "$cc: not built; run lake build lean-cc" >&2; exit 1; }

work=$(mktemp -d "${TMPDIR:-/var/tmp}/codegen-baseline.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/gen"

# The corpus.
list="$work/list"
(cd "$root" && find tests -name '*.c' -not -path 'tests/out/*' -not -path 'tests/intake/reject/*' \
  -not -path 'tests/build-systems/*' | sort) > "$list"
s=1
while [ "$s" -le "$seeds" ]; do
  python3 -I "$root/tests/difftest/gen_slice.py" --seed "$s" > "$work/gen/slice-$s.c"
  python3 -I "$root/tests/difftest/gen_slice.py" --seed "$s" --features +loops,+switch,+goto > "$work/gen/ctl-$s.c"
  printf 'gen/slice-%s.c\ngen/ctl-%s.c\n' "$s" "$s" >> "$list"
  s=$((s + 1))
done

# `%.0f`, not `%d`: mawk's `%d` saturates at 2^31 - 1 (doubles are exact far beyond any total here).
median() { sort -n | awk '{a[NR]=$1} END {if (NR % 2) printf "%.0f\n", a[(NR+1)/2]; else printf "%.0f\n", int((a[NR/2] + a[NR/2+1]) / 2)}'; }

rows="$work/rows"
: > "$rows"
: > "$work/failures"
while IFS= read -r f; do
  case "$f" in
    gen/*) src="$work/$f" ;;
    *) src="$root/$f" ;;
  esac
  obj="$work/o.o"
  rep="$work/t.json"
  status=ok
  : > "$work/cu"; : > "$work/wall"
  r=0
  while [ "$r" -lt "$reps" ]; do
    r=$((r + 1))
    rm -f "$obj" "$rep"
    t0=$(date +%s%N)
    rc=0
    (cd "$(dirname "$src")" && "$cc" -c "$src" -o "$obj" --time-report="$rep") > /dev/null 2> "$work/err" || rc=$?
    t1=$(date +%s%N)
    if [ "$rc" -ne 0 ]; then
      last=$(tail -n 1 "$work/err")
      if [ "$rc" -eq 1 ] && ! grep -q '\[cpp\.include-not-found\]' "$work/err" \
         && grep -Eq '^lean-cc: .*: (outside the slice \(|rejected by lean-c-frontend)' <<< "$last"; then
        status=rejected
      else
        status=failed
        { echo "== $f: lean-cc exited $rc"; tail -n 20 "$work/err"; } >> "$work/failures"
      fi
      break
    fi
    if [ ! -s "$obj" ] || [ ! -s "$rep" ]; then
      status=failed
      echo "== $f: lean-cc exited 0 without an object or a time report" >> "$work/failures"
      break
    fi
    if ! python3 -I -c 'import json,sys
try:
    d = json.loads(open(sys.argv[1]).read().splitlines()[-1])
    ns = [p["ns"] for p in d["passes"] if p["pass"].startswith("compileUnit:")]
except (ValueError, KeyError, TypeError, IndexError) as e:
    sys.exit("malformed time report: %r" % e)
if not ns or not all(isinstance(n, int) and n > 0 for n in ns):
    sys.exit("no positive compileUnit: reading in the time report")
print(sum(ns))' "$rep" >> "$work/cu" 2> "$work/perr"; then
      status=failed
      echo "== $f: $(cat "$work/perr")" >> "$work/failures"
      break
    fi
    echo $((t1 - t0)) >> "$work/wall"
  done
  if [ "$status" = ok ]; then
    text=$(size -A "$obj" | awk '$1 == ".text" {print $2}')
    printf '%s\tok\t%s\t%s\t%s\n' "$f" "${text:-0}" "$(median < "$work/cu")" "$(median < "$work/wall")" >> "$rows"
  else
    printf '%s\t%s\t-\t-\t-\n' "$f" "$status" >> "$rows"
  fi
done < "$list"

{
  printf 'file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\n'
  sort "$rows"
  awk -F'\t' '$2 == "ok" {n++; t += $3; c += $4; w += $5} END {printf "TOTAL(%d ok)\t-\t%.0f\t%.0f\t%.0f\n", n, t, c, w}' "$rows"
} > "$out"
if [ -s "$work/failures" ]; then
  echo "codegen-baseline: $(grep -c '^== ' "$work/failures") file(s) failed:" >&2
  cat "$work/failures" >&2
  exit 1
fi
