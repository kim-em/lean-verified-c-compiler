#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# tests/difftest/quick.sh: the quick mode of the differential harness and
# its self-tests (docs/TESTING.md), run by tests/run.sh. Prints one
# PASS/FAIL/SKIP line per test; exits non-zero if any test fails.
#   - the generator is seed-reproducible and stays in the first slice;
#   - gcc-vs-gcc (and gcc -O2, clang when present) agree on every seed;
#   - each injected fault (tests/difftest/fault_cc.py) is detected;
#   - a disagreement is reduced to a smaller reproducer that still
#     fails with the faulty compiler and passes with gcc;
#   - a program with undefined behaviour is rejected as invalid;
#   - the compiler under test ($CC_UNDER_TEST, else lean-cc) passes the
#     quick seed range, or is skipped only while lean-cc gives its
#     documented refusal of C input.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
here="$root/tests/difftest"
out="$root/tests/out/difftest-quick"
rm -rf "$out"; mkdir -p "$out"
export TMPDIR=${TMPDIR:-/tmp}
fails=0
pass() { echo "PASS difftest: $1"; }
fail() { fails=$((fails+1)); echo "FAIL difftest: $1"; }
skip() { echo "SKIP difftest: $1"; }
py() { python3 -I "$@"; }
dt() { py "$here/difftest.py" "$@"; }
summary() { # dir python-expression-over-d
  py -c 'import json,sys
d = json.load(open(sys.argv[1] + "/summary.json"))
sys.exit(0 if eval(sys.argv[2]) else 1)' "$1" "$2"
}
SEEDS=${DIFFTEST_QUICK_SEEDS:-0:60}
nseeds=$(( ${SEEDS#*:} - ${SEEDS%:*} ))

# --- The generator.
py "$here/gen_slice1.py" --seed 7 > "$out/g1.c"; py "$here/gen_slice1.py" --seed 7 > "$out/g2.c"
py "$here/gen_slice1.py" --seed 8 > "$out/g3.c"
if cmp -s "$out/g1.c" "$out/g2.c" && ! cmp -s "$out/g1.c" "$out/g3.c"; then pass "generator is seed-reproducible"
else fail "generator is not seed-reproducible"; fi
mkdir -p "$out/slice"
for s in $(seq 0 39); do
  for size in small medium large; do py "$here/gen_slice1.py" --seed "$s" --size $size > "$out/slice/$s-$size.c"; done
done
if py "$here/check_slice1.py" "$out"/slice/*.c > "$out/slice.log"; then pass "120 generated programs stay in the first slice"
else fail "generated programs leave the first slice: $(head -3 "$out/slice.log")"; fi
py "$here/gen_slice1.py" --seed 3 --features +arrays,+compound,+incdec > "$out/ext.c"
if ! py "$here/check_slice1.py" "$out/ext.c" >/dev/null && py "$here/check_slice1.py" --allow arrays,compound,incdec "$out/ext.c" >/dev/null
then pass "slice checker rejects, and the feature flags allow, the extensions"; else fail "slice checker on extensions"; fi

# --- Self-tests against gcc. The first run also validates every program
#     with the sanitizers; later runs on the same seeds skip that.
san=
for cc in "gcc" "gcc -O2"; do
  d="$out/self-${cc// /}"
  if dt run --seeds "$SEEDS" --cc "$cc" --out "$d" $san > "$d.log" 2>&1 && summary "$d" "d['counts'].get('agree') == $nseeds"
  then pass "$cc vs gcc -O0: $nseeds seeds, zero disagreements"
  else fail "$cc vs gcc -O0: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -3)"; fi
  san="--sanitize off"
done
if command -v clang >/dev/null 2>&1; then
  d="$out/self-clang"
  if dt run --seeds "$SEEDS" --cc "clang -O1" --out "$d" $san > "$d.log" 2>&1; then pass "clang -O1 vs gcc -O0: zero disagreements"
  else fail "clang -O1 vs gcc -O0: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -3)"; fi
fi
grep -q "sanitizers: none" "$out/self-gcc.log" && skip "no sanitizer build works on this host; generated programs are not sanitizer-checked"

# --- Injected faults are detected.
fcc="python3 -I $here/fault_cc.py"
d="$out/fault-none"
if dt run --seeds "$SEEDS" --cc "$fcc --fault=none" --out "$d" $san > "$d.log" 2>&1; then pass "fault wrapper without a fault passes"
else fail "fault wrapper without a fault: $(grep -E '^FAIL' "$d.log" | head -2)"; fi
for m in sub-as-add xor-as-or sar-as-shr lt-as-le stack-arg-shift clobber-rbx misalign-stack; do
  d="$out/fault-$m"
  dt run --seeds "$SEEDS" --cc "$fcc --fault=$m" --out "$d" $san > "$d.log" 2>&1; rc=$?
  if [ "$rc" -eq 1 ] && summary "$d" "d['disagreements'] >= 1"; then
    pass "fault $m detected ($(py -c 'import json,sys; print(json.load(open(sys.argv[1]))["disagreements"])' "$d/summary.json") of $nseeds seeds disagree)"
  else fail "fault $m not detected (exit $rc)"; fi
done

# --- Reduction of a disagreement.
d="$out/reduce"
dt run --seeds 0:1 --size small --cc "$fcc --fault=sub-as-add" --out "$d" --reduce --reducer builtin > "$d.log" 2>&1
case_dir="$d/cases/seed-0"
if [ -f "$case_dir/reduced.c" ] && [ "$(wc -l < "$case_dir/reduced.c")" -lt "$(wc -l < "$case_dir/prog.c")" ] \
   && dt check --meta "$case_dir/meta.json" "$case_dir/reduced.c"; then
  py -c 'import json,sys; m=json.load(open(sys.argv[1])); m["config"]["cut"]=["gcc"]; json.dump(m, open(sys.argv[2],"w"))' \
    "$case_dir/meta.json" "$out/meta-gcc.json"
  if dt check --meta "$out/meta-gcc.json" "$case_dir/reduced.c"; then fail "reduced reproducer also 'fails' with gcc"
  else pass "disagreement reduced ($(wc -l < "$case_dir/prog.c") -> $(wc -l < "$case_dir/reduced.c") lines), still reproduces, passes with gcc"; fi
else fail "reduction: $(tail -3 "$d.log")"; fi

# --- A program with undefined behaviour is invalid, not a pass.
if grep -q "sanitizers: none" "$out/self-gcc.log"; then skip "undefined-behaviour rejection (no sanitizer)"
else
  cat > "$out/ub.c" <<'C'
int dt_out(int v);
int dt_finish(void);
int dt_unit_global = 1;
int f(int a) { return a + 2147483647; }
int main(void) { dt_out(f(dt_unit_global)); return dt_finish(); }
C
  py -c 'import json,sys; m=json.load(open(sys.argv[1])); m["config"]["cut"]=["gcc"]; m["result"]["class"]="agree"; json.dump(m, open(sys.argv[2],"w"))' \
    "$case_dir/meta.json" "$out/meta-agree.json"
  dt check -v --meta "$out/meta-agree.json" "$out/ub.c" > "$out/ub.log" 2>&1
  grep -q '"class": "invalid"' "$out/ub.log" && pass "program with signed overflow classified invalid" \
    || fail "program with signed overflow not classified invalid: $(head -5 "$out/ub.log")"
fi

# --- The compiler under test.
cut=${CC_UNDER_TEST:-$root/.lake/build/bin/lean-cc}
probe=$(dt probe --cc "$cut" 2>&1); prc=$?
if [ "$prc" -eq 3 ]; then skip "lean-cc does not compile C yet ($probe)"
elif [ "$prc" -ne 0 ]; then fail "compiler under test cannot compile a trivial program: $probe"
else
  d="$out/cut"
  if dt run --seeds "$SEEDS" --cc "$cut" --out "$d" --reduce --reduce-max 1 > "$d.log" 2>&1; then pass "$cut vs gcc -O0: $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
fi
[ "$fails" -eq 0 ]
