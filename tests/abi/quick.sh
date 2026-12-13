#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# tests/abi/quick.sh: the quick mode of the ABI interop harness and its
# self-tests (docs/TESTING.md), run by tests/run.sh. Prints one
# PASS/FAIL/SKIP line per test; exits non-zero if any test fails.
#   - the generator is seed-reproducible, stays in the first slice, and
#     always passes arguments on the stack and through callbacks;
#   - gcc against gcc passes in all four combinations;
#   - each injected ABI fault (tests/difftest/fault_cc.py) is detected;
#   - the compiler under test ($CC_UNDER_TEST, else lean-cc) passes the
#     quick seed range, or is skipped only while lean-cc gives its
#     documented refusal of C input.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
here="$root/tests/abi"
out="$root/tests/out/abi-quick"
rm -rf "$out"; mkdir -p "$out"
export TMPDIR=${TMPDIR:-/tmp}
fails=0
pass() { echo "PASS abi: $1"; }
fail() { fails=$((fails+1)); echo "FAIL abi: $1"; }
skip() { echo "SKIP abi: $1"; }
py() { python3 -I "$@"; }
abi() { py "$here/abi.py" "$@"; }
SEEDS=${ABI_QUICK_SEEDS:-0:100}
nseeds=$(( ${SEEDS#*:} - ${SEEDS%:*} ))

# --- The generator.
py "$here/gen_abi.py" --seed 5 --out "$out/g1"; py "$here/gen_abi.py" --seed 5 --out "$out/g2"
py "$here/gen_abi.py" --seed 6 --out "$out/g3"
if diff -r "$out/g1" "$out/g2" >/dev/null && ! diff -r "$out/g1" "$out/g3" >/dev/null; then pass "generator is seed-reproducible"
else fail "generator is not seed-reproducible"; fi
ok=1
for s in $(seq 0 49); do
  py "$here/gen_abi.py" --seed "$s" --out "$out/s$s"
  py "$root/tests/difftest/check_slice1.py" "$out/s$s/caller.c" "$out/s$s/callee.c" >> "$out/slice.log" || ok=0
  py -c 'import json,sys; m=json.load(open(sys.argv[1])); sys.exit(0 if m["max_params"] > 6 and m["callbacks"] >= 1 else 1)' \
    "$out/s$s/sites.json" || ok=0
done
[ "$ok" -eq 1 ] && pass "50 generated caller/callee pairs stay in the first slice, with stack arguments and callbacks" \
  || fail "generated pairs: $(head -3 "$out/slice.log")"

# --- gcc against gcc.
if abi run --seeds "$SEEDS" --cc gcc --out "$out/gcc" > "$out/gcc.log" 2>&1; then pass "gcc vs gcc: $nseeds seeds, all four combinations"
else fail "gcc vs gcc: $(grep -E '^(FAIL|abi: [0-9])' "$out/gcc.log" | head -3)"; fi

# --- Injected faults are detected.
fcc="python3 -I $root/tests/difftest/fault_cc.py"
if abi run --seeds "$SEEDS" --cc "$fcc --fault=none" --out "$out/none" > "$out/none.log" 2>&1; then pass "fault wrapper without a fault passes"
else fail "fault wrapper without a fault: $(grep -E '^FAIL' "$out/none.log" | head -2)"; fi
for m in clobber-rbx stack-arg-shift misalign-stack; do
  abi run --seeds "$SEEDS" --cc "$fcc --fault=$m" --out "$out/$m" > "$out/$m.log" 2>&1; rc=$?
  n=$(py -c 'import json,sys; d=json.load(open(sys.argv[1])); print(d["failed"] if d["invalid"] == 0 else -1)' "$out/$m/summary.json" 2>/dev/null || echo -1)
  if [ "$rc" -eq 1 ] && [ "$n" -ge 1 ]; then pass "fault $m detected ($n of $nseeds seeds fail)"
  else fail "fault $m not detected (exit $rc, $n failing seeds)"; fi
done

# --- The compiler under test.
cut=${CC_UNDER_TEST:-$root/.lake/build/bin/lean-cc}
probe=$(py "$root/tests/difftest/difftest.py" probe --cc "$cut" 2>&1); prc=$?
if [ "$prc" -eq 3 ]; then skip "lean-cc does not compile C yet ($probe)"
elif [ "$prc" -ne 0 ]; then fail "compiler under test cannot compile a trivial program: $probe"
else
  if abi run --seeds "$SEEDS" --cc "$cut" --out "$out/cut" > "$out/cut.log" 2>&1; then pass "$cut vs gcc: $nseeds seeds, all four combinations"
  else fail "$cut vs gcc: $(grep -E '^(FAIL|abi: [0-9])' "$out/cut.log" | head -5) (cases in $out/cut/cases)"; fi
fi
[ "$fails" -eq 0 ]
