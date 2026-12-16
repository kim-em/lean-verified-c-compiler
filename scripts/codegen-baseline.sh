#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# codegen-baseline.sh [--reps N] [--seeds N] [--out FILE]: code size and
# compile time of lean-cc on the test corpus (docs/BENCHMARKS.md, *Code
# size and compile time on the test corpus*; docs/design/SSA.md, *The
# baseline*).
#
# The corpus is every C source under tests/ that is not generated output
# (tests/out) and not an intake rejection test (tests/intake/reject), plus
# the difftest generator's programs at seeds 1..N (default 50) with the
# default features and with `+loops,+switch,+goto`. Each file is compiled
# with `lean-cc -c` N times (default 3). Code size is the object's `.text`
# size. Compile time is the
# median over the repetitions of the `compileUnit` pass of
# `--time-report` (the compiler proper, without the frontend and the
# assembler) and of the whole invocation's wall time.
#
# Output (TSV, one row per file, sorted by name): file, status (`ok` or
# `rejected`), text bytes, compileUnit ns (median), wall ns (median). A
# last row `TOTAL` sums the `ok` rows. Files lean-cc rejects stay in the
# table, so that a later PR that accepts more is visible.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cc="$root/.lake/build/bin/lean-cc"
reps=3
seeds=50
out=/dev/stdout
while [ $# -gt 0 ]; do
  case "$1" in
    --reps) reps=$2; shift 2 ;;
    --seeds) seeds=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    *) echo "usage: $0 [--reps N] [--seeds N] [--out FILE]" >&2; exit 2 ;;
  esac
done
[ -x "$cc" ] || { echo "lean-cc not built; run lake build" >&2; exit 1; }

work=$(mktemp -d "${TMPDIR:-/var/tmp}/codegen-baseline.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/gen"

# The corpus.
list="$work/list"
(cd "$root" && find tests -name '*.c' -not -path 'tests/out/*' -not -path 'tests/intake/reject/*' | sort) > "$list"
for s in $(seq 1 "$seeds"); do
  python3 -I "$root/tests/difftest/gen_slice.py" --seed "$s" > "$work/gen/slice-$s.c"
  python3 -I "$root/tests/difftest/gen_slice.py" --seed "$s" --features +loops,+switch,+goto > "$work/gen/ctl-$s.c"
  printf 'gen/slice-%s.c\ngen/ctl-%s.c\n' "$s" "$s" >> "$list"
done

median() { sort -n | awk '{a[NR]=$1} END {print a[int((NR+1)/2)]}'; }

rows="$work/rows"
: > "$rows"
while IFS= read -r f; do
  case "$f" in
    gen/*) src="$work/$f" ;;
    *) src="$root/$f" ;;
  esac
  obj="$work/o.o"
  rep="$work/t.json"
  status=ok
  : > "$work/cu"; : > "$work/wall"
  for _ in $(seq 1 "$reps"); do
    rm -f "$obj" "$rep"
    t0=$(date +%s%N)
    if ! (cd "$(dirname "$src")" && "$cc" -c "$src" -o "$obj" --time-report="$rep") > /dev/null 2>&1; then
      status=rejected; break
    fi
    t1=$(date +%s%N)
    echo $((t1 - t0)) >> "$work/wall"
    python3 -I -c 'import json,sys
d=json.loads(open(sys.argv[1]).read().splitlines()[-1])
print(sum(p["ns"] for p in d["passes"] if p["pass"].startswith("compileUnit:")))' "$rep" >> "$work/cu"
  done
  if [ "$status" = ok ]; then
    text=$(size -A "$obj" | awk '$1 == ".text" {print $2}')
    printf '%s\tok\t%s\t%s\t%s\n' "$f" "${text:-0}" "$(median < "$work/cu")" "$(median < "$work/wall")" >> "$rows"
  else
    printf '%s\trejected\t-\t-\t-\n' "$f" >> "$rows"
  fi
done < "$list"

{
  printf 'file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\n'
  sort "$rows"
  awk -F'\t' '$2 == "ok" {n++; t += $3; c += $4; w += $5} END {printf "TOTAL(%d ok)\t-\t%d\t%d\t%d\n", n, t, c, w}' "$rows"
} > "$out"
