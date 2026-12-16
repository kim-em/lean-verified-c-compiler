#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# codegen-baseline.sh [--reps N] [--seeds N] [--cc PATH] [--corpus DIR] [--out FILE]:
# code size and compile time of lean-cc on the test corpus
# (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*;
# docs/design/SSA.md, *The baseline*). Build the compiler first with
# `lake build lean-cc`: the script measures whatever binary is there.
#
# The corpus is every C source under DIR/tests (DIR is the repository by
# default; `--corpus` is for the smoke tests) that is not generated output
# (tests/out), not an intake rejection test (tests/intake/reject) and not
# a build-system fixture (tests/build-systems, whose `config.h` the build
# systems generate), plus the difftest generator's programs at seeds 1..N
# (default 50, at most 100000; 0 for none) with the default features and
# with `+loops,+switch,+goto`. Each file is compiled with `lean-cc -c` N
# times (default 3, from 1 to 1000). Code size is the object's `.text`
# size (all sections named `.text`, summed). Compile time is the median over the repetitions (the mean of the
# two middle readings, rounded down, for an even count) of the
# `compileUnit` pass of `--time-report` (the compiler proper, without the
# frontend and the assembler) and of the whole invocation's wall time on
# a monotonic clock.
#
# Output (TSV, one row per file, sorted by name): file, status, text
# bytes, compileUnit ns (median), wall ns (median). The status is `ok`,
# `rejected` (every repetition exits 1, with the driver's rejection,
# `outside the slice (...)`, `rejected by lean-c-frontend` or a
# deliberate refusal `... outside the verified subset`, as its last
# diagnostic and no missing include), or `failed` (anything else: a
# crash, a Lean panic (`PANIC at ...`) whatever the exit status, an assembler failure, a
# missing include, a missing or unreadable object or one that is not an
# ELF relocatable object, a time report without a valid positive integer `compileUnit:`
# reading, or repetitions that disagree on the outcome or on the size).
# A last row `TOTAL` sums the `ok` rows. Rejected files stay in the
# table, so that a later PR that accepts more is visible. If any file
# failed, the script prints its diagnostics and exits 1 after writing the
# table, so a failure cannot pass for a rejection. Without `--out` the
# table goes to the inherited standard output, which is not reopened
# (so `>>` appends).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
corpus=$root
cc="$root/.lake/build/bin/lean-cc"
reps=3
seeds=50
out=
usage() { echo "usage: $0 [--reps N] [--seeds N] [--cc PATH] [--corpus DIR] [--out FILE]" >&2; exit 2; }
while [ $# -gt 0 ]; do
  case "$1" in
    --reps|--seeds|--cc|--corpus|--out) [ $# -ge 2 ] || usage ;;
  esac
  case "$1" in
    --reps) reps=$2; shift 2 ;;
    --seeds) seeds=$2; shift 2 ;;
    --cc) cc=$2; shift 2 ;;
    --corpus) corpus=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    *) usage ;;
  esac
done
# Digits only, and at most 6 of them, so that Bash's arithmetic can hold them.
case "$reps" in ''|*[!0-9]*|???????*) echo "--reps: not a number from 1 to 1000: $reps" >&2; exit 2 ;; esac
case "$seeds" in ''|*[!0-9]*|???????*) echo "--seeds: not a number from 0 to 100000: $seeds" >&2; exit 2 ;; esac
[ "$((10#$reps))" -ge 1 ] && [ "$((10#$reps))" -le 1000 ] || { echo "--reps: not a number from 1 to 1000: $reps" >&2; exit 2; }
[ "$((10#$seeds))" -le 100000 ] || { echo "--seeds: not a number from 0 to 100000: $seeds" >&2; exit 2; }
reps=$((10#$reps)); seeds=$((10#$seeds))
case "$cc" in /*) ;; *) cc="$PWD/$cc" ;; esac
[ -x "$cc" ] || { echo "$cc: not built; run lake build lean-cc" >&2; exit 1; }
[ -d "$corpus/tests" ] || { echo "$corpus/tests: no such directory" >&2; exit 2; }
corpus=$(cd "$corpus" && pwd)   # absolute: each compilation runs in its source's directory

work=$(mktemp -d "${TMPDIR:-/var/tmp}/codegen-baseline.XXXXXX")
trap 'rm -rf "$work"' EXIT
work=$(cd "$work" && pwd)   # absolute (TMPDIR may be relative): compilations run elsewhere
mkdir -p "$work/gen"

# The corpus.
list="$work/list"
(cd "$corpus" && find tests -name '*.c' -not -path 'tests/out/*' -not -path 'tests/intake/reject/*' \
  -not -path 'tests/build-systems/*' | sort) > "$list"
s=1
while [ "$s" -le "$seeds" ]; do
  python3 -I "$root/tests/difftest/gen_slice.py" --seed "$s" > "$work/gen/slice-$s.c"
  python3 -I "$root/tests/difftest/gen_slice.py" --seed "$s" --features +loops,+switch,+goto > "$work/gen/ctl-$s.c"
  printf 'gen/slice-%s.c\ngen/ctl-%s.c\n' "$s" "$s" >> "$list"
  s=$((s + 1))
done

# run.py DIR ERR CMD...: runs CMD in DIR with stdout discarded and stderr
# to ERR, prints its wall time in ns on a monotonic clock, exits with its
# status (128 + the signal if killed).
cat > "$work/run.py" <<'PY'
import subprocess, sys, time
d, err, cmd = sys.argv[1], sys.argv[2], sys.argv[3:]
with open(err, "w") as e:
    t = time.perf_counter_ns()
    r = subprocess.call(cmd, cwd=d, stdout=subprocess.DEVNULL, stderr=e)
    print(time.perf_counter_ns() - t)
sys.exit(r if r >= 0 else 128 - r)
PY
# elf.py OBJ: OBJ is one ELF relocatable object (not an archive, not an
# executable), so that `size -A` reports exactly one section table.
cat > "$work/elf.py" <<'PY'
import sys
b = open(sys.argv[1], "rb").read(18)
if len(b) < 18 or b[:4] != b"\x7fELF":
    sys.exit("the object is not an ELF file")
if int.from_bytes(b[16:18], "little" if b[5] == 1 else "big") != 1:
    sys.exit("the object is not ELF relocatable (ET_REL)")
PY
# report.py REPORT: the sum of the `compileUnit:` passes' ns.
cat > "$work/report.py" <<'PY'
import json, sys
try:
    d = json.loads(open(sys.argv[1]).read().splitlines()[-1])
    ns = [p["ns"] for p in d["passes"] if p["pass"].startswith("compileUnit:")]
except (ValueError, KeyError, TypeError, IndexError, AttributeError) as e:
    sys.exit("malformed time report: %r" % e)
if not ns or not all(type(n) is int and n > 0 for n in ns):
    sys.exit("no positive integer compileUnit: reading in the time report")
print(sum(ns))
PY

# `%.0f`, not `%d`: mawk's `%d` saturates at 2^31 - 1 (doubles are exact far beyond any total here).
median() { sort -n | awk '{a[NR]=$1} END {if (NR % 2) printf "%.0f\n", a[(NR+1)/2]; else printf "%.0f\n", int((a[NR/2] + a[NR/2+1]) / 2)}'; }

rows="$work/rows"
: > "$rows"
: > "$work/failures"
fail() { status=failed; echo "== $f: $1" >> "$work/failures"; }
while IFS= read -r f; do
  case "$f" in
    gen/*) src="$work/$f" ;;
    *) src="$corpus/$f" ;;
  esac
  obj="$work/o.o"
  rep="$work/t.json"
  status=
  text=
  : > "$work/cu"; : > "$work/wall"
  r=0
  while [ "$r" -lt "$reps" ] && [ "$status" != failed ]; do
    r=$((r + 1))
    rm -f "$obj" "$rep"
    rc=0
    python3 -I "$work/run.py" "$(dirname "$src")" "$work/err" "$cc" -c "$src" -o "$obj" --time-report="$rep" \
      > "$work/ns" || rc=$?
    if grep -Eq '^(INTERNAL )?PANIC at ' "$work/err"; then
      # A Lean panic need not change the exit status.
      fail "lean-cc panicked (exit $rc)"; grep -E -m 5 '^(INTERNAL )?PANIC at ' "$work/err" >> "$work/failures"; break
    fi
    if [ "$rc" -ne 0 ]; then
      last=$(tail -n 1 "$work/err")
      if [ "$rc" -eq 1 ] && ! grep -q '\[cpp\.include-not-found\]' "$work/err" \
         && grep -Eq '^lean-cc: .*(: outside the slice \(|: rejected by lean-c-frontend|outside the verified subset)' <<< "$last"; then
        this=rejected
      else
        fail "lean-cc exited $rc"; tail -n 20 "$work/err" >> "$work/failures"; break
      fi
    else
      this=ok
      if ! python3 -I "$work/elf.py" "$obj" 2> "$work/perr"; then
        fail "$(cat "$work/perr")"; break
      fi
      # Every section named `.text` (an object may have several, COMDAT ones), summed.
      if ! t=$(size -A "$obj" 2> "$work/perr" | awk '$1 == ".text" {s += $2} END {printf "%.0f\n", s}'); then
        fail "unreadable object: $(head -n 3 "$work/perr")"; break
      fi
      if [ -n "$text" ] && [ "${t:-0}" != "$text" ]; then
        fail "the repetitions disagree on the .text size ($text, then ${t:-0})"; break
      fi
      text=${t:-0}
      if ! python3 -I "$work/report.py" "$rep" >> "$work/cu" 2> "$work/perr"; then
        fail "$(cat "$work/perr")"; break
      fi
      cat "$work/ns" >> "$work/wall"
    fi
    if [ -n "$status" ] && [ "$status" != "$this" ]; then
      fail "the repetitions disagree on the outcome ($status, then $this)"; break
    fi
    status=$this
  done
  case "$status" in
    ok) printf '%s\tok\t%s\t%s\t%s\n' "$f" "$text" "$(median < "$work/cu")" "$(median < "$work/wall")" >> "$rows" ;;
    *) printf '%s\t%s\t-\t-\t-\n' "$f" "$status" >> "$rows" ;;
  esac
done < "$list"

if [ -n "$out" ]; then exec 3> "$out"; else exec 3>&1; fi
{
  printf 'file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\n'
  sort "$rows"
  awk -F'\t' '$2 == "ok" {n++; t += $3; c += $4; w += $5} END {printf "TOTAL(%d ok)\t-\t%.0f\t%.0f\t%.0f\n", n, t, c, w}' "$rows"
} >&3
exec 3>&-
if [ -s "$work/failures" ]; then
  echo "codegen-baseline: $(grep -c '^== ' "$work/failures") file(s) failed:" >&2
  cat "$work/failures" >&2
  exit 1
fi
