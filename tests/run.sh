#!/usr/bin/env bash
# Run the whole test suite. Assumes `lake build` has been run.
# Usage: tests/run.sh
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cc="$root/.lake/build/bin/lean-cc"
out="$root/tests/out"
rm -rf "$out"; mkdir -p "$out"
fails=0; passes=0
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }

[ -x "$cc" ] || { echo "lean-cc not built; run lake build"; exit 1; }

# --- The two-translation-unit fixture, end to end, in all four
#     combinations of lean-cc and gcc for the two units.
fx="$root/tests/fixtures/two-unit"
exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")
check_run() { # name exe
  local got rc
  got=$("$2"); rc=$?
  if [ "$got" == "$(cat "$exp_out")" ] && [ "$rc" == "$exp_rc" ]; then pass "$1"
  else fail "$1 (stdout/exit differ: rc=$rc)"; fi
}
gcc -O0 -c "$fx/a.c" -o "$out/gcc-a.o" && gcc -O0 -c "$fx/b.c" -o "$out/gcc-b.o"
gcc "$out/gcc-a.o" "$out/gcc-b.o" -o "$out/gcc-gcc"
check_run "fixture: gcc -O0 reference matches expected" "$out/gcc-gcc"
"$cc" -c --fixture=two-unit/a -o "$out/lean-a.o" && "$cc" -c --fixture=two-unit/b -o "$out/lean-b.o" \
  || fail "fixture: lean-cc -c"
for combo in "lean lean" "lean gcc" "gcc lean"; do
  set -- $combo
  gcc "$out/$1-a.o" "$out/$2-b.o" -o "$out/$1-$2" || { fail "fixture: link $1-$2"; continue; }
  check_run "fixture: a by $1, b by $2" "$out/$1-$2"
done
"$cc" --fixture=two-unit/a --fixture=two-unit/b -o "$out/driver-link" || fail "fixture: driver link"
check_run "fixture: lean-cc compiles and links both units" "$out/driver-link"
# The link step accepts objects mixed with compiled units, in order.
"$cc" --fixture=two-unit/a "$out/gcc-b.o" -o "$out/driver-mixed" || fail "fixture: driver mixed link"
check_run "fixture: lean-cc links its unit with a gcc object" "$out/driver-mixed"

# --- Reproducibility: identical inputs give identical bytes.
"$cc" -S --fixture=two-unit/a -o "$out/r1.s"; (cd "$out" && "$cc" -S --fixture=two-unit/a -o r2.s)
cmp -s "$out/r1.s" "$out/r2.s" && pass "reproducible assembly output" || fail "reproducible assembly output"

# --- Per-pass compile-time report.
rm -f "$out/time.jsonl"
"$cc" -S --fixture=two-unit/b -o "$out/t.s" --time-report="$out/time.jsonl"
python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert r["passes"] and r["peak_rss_kb"]>0' \
  "$out/time.jsonl" && pass "time report is valid JSON with passes and peak memory" || fail "time report"

# --- Driver behaviour.
"$cc" --version | grep -q "^lean-cc " && pass "driver: --version" || fail "driver: --version"
[ "$("$cc" -dumpmachine)" == "x86_64-pc-linux-gnu" ] && pass "driver: -dumpmachine" || fail "driver: -dumpmachine"
[ -n "$("$cc" -dumpversion)" ] && pass "driver: -dumpversion" || fail "driver: -dumpversion"
[ "$("$cc" -print-prog-name=ld)" == "$(gcc -print-prog-name=ld)" ] && pass "driver: -print-prog-name" || fail "driver: -print-prog-name"
printf -- "--fixture=two-unit/a\n'--fixture=two-unit/b'\n-o %s\n" "$out/rsp-link" > "$out/args.rsp"
"$cc" @"$out/args.rsp" && check_run "driver: response file" "$out/rsp-link" || fail "driver: response file"
if "$cc" -c "$fx/a.c" -o "$out/x.o" 2>"$out/err.txt"; then fail "driver: C input without frontend must fail"
else grep -q "lean-c-frontend" "$out/err.txt" && pass "driver: C input rejected explicitly" || fail "driver: C rejection message"; fi
if "$cc" -ffast-math --fixture=two-unit/a -S -o "$out/y.s" 2>/dev/null; then fail "driver: -ffast-math must be rejected"
else pass "driver: semantics-changing flag rejected"; fi
"$cc" -E -DFOO=3 -x c - <<<"" >/dev/null 2>&1 && fail "driver: stdin must be rejected" || pass "driver: stdin rejected"
printf '#include "h.h"\nint x = FOO;\n' > "$out/p.c"; printf '#define FOO 41\n' > "$out/h.h"
"$cc" -E -I"$out" "$out/p.c" | grep -q "int x = 41;" && pass "driver: -E via the external preprocessor" || fail "driver: -E"
"$cc" -MM -I"$out" "$out/p.c" | grep -q "h.h" && pass "driver: -MM" || fail "driver: -MM"

echo "---"; echo "$passes passed, $fails failed"
[ "$fails" -eq 0 ]
