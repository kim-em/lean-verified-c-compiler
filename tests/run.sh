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

# --- The two-translation-unit fixtures, end to end, in all four
#     combinations of lean-cc and gcc for the two units.
check_run() { # name exe   (stdout compared byte for byte, and the exit status)
  local rc
  "$2" > "$out/stdout.txt"; rc=$?
  if cmp -s "$out/stdout.txt" "$exp_out" && [ "$rc" == "$exp_rc" ]; then pass "$1"
  else fail "$1 (stdout/exit differ: rc=$rc)"; fi
}
for dir in "$root"/tests/fixtures/*/; do
  name=$(basename "$dir"); fx="$dir"
  exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")
  o="$out/$name"; mkdir -p "$o"
  gcc -O0 -c "$fx/a.c" -o "$o/gcc-a.o" && gcc -O0 -c "$fx/b.c" -o "$o/gcc-b.o"
  gcc "$o/gcc-a.o" "$o/gcc-b.o" -o "$o/gcc-gcc"
  check_run "$name: gcc -O0 reference matches expected" "$o/gcc-gcc"
  "$cc" -c --fixture="$name/a" -o "$o/lean-a.o" && "$cc" -c --fixture="$name/b" -o "$o/lean-b.o" \
    || fail "$name: lean-cc -c"
  for combo in "lean lean" "lean gcc" "gcc lean"; do
    set -- $combo
    gcc "$o/$1-a.o" "$o/$2-b.o" -o "$o/$1-$2" || { fail "$name: link $1-$2"; continue; }
    check_run "$name: a by $1, b by $2" "$o/$1-$2"
  done
  "$cc" --fixture="$name/a" --fixture="$name/b" -o "$o/driver-link" || fail "$name: driver link"
  check_run "$name: lean-cc compiles and links both units" "$o/driver-link"
  "$cc" --fixture="$name/a" "$o/gcc-b.o" -o "$o/driver-mixed" || fail "$name: driver mixed link"
  check_run "$name: lean-cc links its unit with a gcc object" "$o/driver-mixed"
done
# The remaining tests use the two-unit fixture.
fx="$root/tests/fixtures/two-unit"
exp_out="$fx/expected.stdout"; exp_rc=$(cat "$fx/expected.exit")

# --- Reproducibility: identical inputs give identical bytes.
"$cc" -S --fixture=two-unit/a -o "$out/r1.s"; (cd "$out" && "$cc" -S --fixture=two-unit/a -o r2.s)
cmp -s "$out/r1.s" "$out/r2.s" && pass "reproducible assembly output" || fail "reproducible assembly output"

# --- Per-pass compile-time report.
rm -f "$out/time.jsonl"
"$cc" -S --fixture=two-unit/b -o "$out/t.s" --time-report="$out/time.jsonl"
python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); assert r["passes"] and r["peak_rss_kb"]>0' \
  "$out/time.jsonl" && pass "time report is valid JSON with passes and peak memory" || fail "time report"
rm -f "$out/time.jsonl"
"$cc" --fixture=two-unit/a --fixture=two-unit/b -o "$out/tl" --time-report="$out/time.jsonl"
python3 -I -c 'import json,sys; r=json.loads(open(sys.argv[1]).readline()); n=[p["pass"] for p in r["passes"]]; assert "host:assemble" in n and "host:link" in n, n' \
  "$out/time.jsonl" && pass "time report covers delegated stages" || fail "time report: delegated stages"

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
"$cc" -MM -I"$out" "$out/p.c" | tr -d '\\\n' | grep -Eq "^p\.o: *[^ ]*p\.c +[^ ]*h\.h *$" && pass "driver: -MM emits a make rule" || fail "driver: -MM"
"$cc" -MM -MF"$out/dep.d" -I"$out" "$out/p.c" && grep -q "h.h" "$out/dep.d" && pass "driver: joined -MF" || fail "driver: joined -MF"
# Mode precedence: -E wins over -c whatever the order.
"$cc" -E -c -I"$out" "$out/p.c" | grep -q "int x = 41;" && pass "driver: -E takes precedence over -c" || fail "driver: mode precedence"
# Flags that change predefined macros reach the host preprocessor.
printf '#ifdef __OPTIMIZE__\nopt\n#endif\n#ifdef __PIE__\npie\n#endif\n' > "$out/m.c"
"$cc" -E -O2 "$out/m.c" | grep -qx opt && pass "driver: -O2 defines __OPTIMIZE__" || fail "driver: -O2 macro"
if "$cc" -E -fpie "$out/m.c" > "$out/pie.i" && grep -qx pie "$out/pie.i" \
   && "$cc" -E -fno-pie "$out/m.c" > "$out/nopie.i" && ! grep -qx pie "$out/nopie.i"; then
  pass "driver: -fpie/-fno-pie reach the preprocessor"
else fail "driver: -fpie/-fno-pie"; fi
printf '#warning w\n' > "$out/w.c"
"$cc" -E -Werror "$out/w.c" >/dev/null 2>&1 && fail "driver: -Werror dropped" || pass "driver: -Werror reaches the preprocessor"
# Other source languages are rejected, never compiled by the host.
printf 'int main(){}\n' > "$out/x.cc"
"$cc" "$out/x.cc" -o "$out/xcc" 2>/dev/null && fail "driver: C++ source must be rejected" || pass "driver: foreign source rejected"
# A link whose only inputs are libraries.
gcc -c "$fx/a.c" -o "$out/la.o" && gcc -c "$fx/b.c" -o "$out/lb.o" && ar rcs "$out/libfx.a" "$out/la.o" "$out/lb.o"
"$cc" -L"$out" -lfx -o "$out/libonly" && check_run "driver: link with only -l inputs" "$out/libonly" || fail "driver: -l-only link"
# Response files: long acyclic chains work, cycles are rejected.
for i in $(seq 1 40); do echo "@$out/r$((i+1)).rsp" > "$out/r$i.rsp"; done; echo "--version" > "$out/r41.rsp"
"$cc" @"$out/r1.rsp" | grep -q "^lean-cc " && pass "driver: 40 nested response files" || fail "driver: nested response files"
echo "@$out/c2.rsp" > "$out/c1.rsp"; echo "@$out/c1.rsp" > "$out/c2.rsp"
if timeout 20 "$cc" @"$out/c1.rsp" >/dev/null 2>"$out/cyc.err"; then fail "driver: response-file cycle must fail"
elif grep -q "includes itself" "$out/cyc.err"; then pass "driver: response-file cycle rejected"
else fail "driver: response-file cycle: wrong diagnostic"; fi
# -S on assembly with preprocessing preprocesses it.
printf '#define N 7\n\t.long N\n' > "$out/k.S"
(cd "$out" && "$cc" -S k.S -o ignored.s > k.out) && grep -q "\.long 7" "$out/k.out" && [ ! -e "$out/ignored.s" ] \
  && pass "driver: -S preprocesses .S to stdout, as GCC does" || fail "driver: -S on .S"
# -MD in link mode names the dependency file after the output.
printf '#include "h.h"\n\t.text\n' > "$out/dl.S"
(cd "$out" && "$cc" -MD -I. dl.S --fixture=two-unit/a --fixture=two-unit/b -o 'dl main') \
  && grep -q '^dl\\ main: .*dl.S' "$out/dl main.d" && grep -q "h.h" "$out/dl main.d" \
  && pass "driver: -MD in link mode (file and quoted target from -o)" || fail "driver: -MD in link mode"
cp "$out/dl.S" "$out/dm.S"
(cd "$out" && rm -f a-*.d && "$cc" -MD -I. dl.S dm.S --fixture=two-unit/a --fixture=two-unit/b) \
  && grep -q '^dl.o:' "$out/a-dl.d" && grep -q '^dm.o:' "$out/a-dm.d" \
  && pass "driver: -MD in link mode without -o (a-STEM.d)" || fail "driver: -MD without -o"
(cd "$out" && "$cc" -MD -MF custom.d -I. dl.S --fixture=two-unit/a --fixture=two-unit/b -o dlapp) \
  && grep -q '^dlapp:' "$out/custom.d" && pass "driver: -MD -MF in link mode targets the output" || fail "driver: -MD -MF"
# The output may not be an input (it would overwrite the source).
cp "$out/k.S" "$out/alias.S"
"$cc" "$out/alias.S" -o "$out/alias.S" 2>/dev/null && fail "driver: output aliasing an input must fail" \
  || { grep -q "define N" "$out/alias.S" && pass "driver: output aliasing an input rejected, source intact" || fail "driver: alias source destroyed"; }
# Queries stop the driver: nothing is compiled.
"$cc" --version "$fx/a.c" | grep -q "^lean-cc " && pass "driver: --version with inputs only answers" || fail "driver: --version with inputs"
# -E ignores inputs that produce no preprocessor output.
"$cc" -E -I"$out" "$out/p.c" "$out/two-unit/gcc-a.o" -o "$out/p.i" 2>/dev/null && grep -q "int x = 41;" "$out/p.i" \
  && pass "driver: -E -o with an object input" || fail "driver: -E with object"
# -S -o - writes to standard output.
"$cc" -S --fixture=two-unit/b -o - | grep -q "bump:" && [ ! -e ./- ] && pass "driver: -S -o - to stdout" || fail "driver: -S -o -"

# --- The mutation harness's helpers (test spans, private scratch copies).
python3 -I "$root/tests/mutation_check_test.py" > "$out/mutation-check-test.log" 2>&1; mrc=$?
grep -E '^(PASS|FAIL) ' "$out/mutation-check-test.log"
passes=$((passes + $(grep -c '^PASS ' "$out/mutation-check-test.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/mutation-check-test.log")))
if [ "$mrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/mutation-check-test.log"; then
  fail "mutation-check unit tests exited $mrc: $(tail -3 "$out/mutation-check-test.log")"; fi

# --- The benchmark scripts (offline; tests/bench-smoke.sh).
"$root/tests/bench-smoke.sh" > "$out/bench-smoke.log" 2>&1; brc=$?
grep -E '^(PASS|FAIL|SKIP) ' "$out/bench-smoke.log"
passes=$((passes + $(grep -c '^PASS ' "$out/bench-smoke.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/bench-smoke.log")))
if [ "$brc" -ne 0 ] && ! grep -q '^FAIL ' "$out/bench-smoke.log"; then
  fail "bench smoke tests exited $brc: $(tail -3 "$out/bench-smoke.log")"; fi

# --- The workflows: no context GitHub rejects (which stops a workflow
#     from starting any job), and actionlint if it is installed.
python3 -I "$root/tests/workflow_check.py" "$root"/.github/workflows/*.yml \
  && pass "workflows: contexts allowed where used (and actionlint$([ "${REQUIRE_ACTIONLINT:-}" = 1 ] && echo ", required" || echo ", if installed"))" \
  || fail "workflows: tests/workflow_check.py"
printf 'on: push\njobs:\n  j:\n    runs-on: ubuntu-latest\n    env:\n      TMPDIR: ${{ runner.temp }}\n    steps:\n      - run: "true"\n' > "$out/bad-workflow.yml"
wc_out=$(python3 -I "$root/tests/workflow_check.py" --no-actionlint "$out/bad-workflow.yml"); wc_rc=$?
if [ "$wc_rc" -eq 1 ] && grep -q 'context "runner" is not available in job-level env' <<< "$wc_out"
then pass "workflows: the runner context in job-level env is rejected"
else fail "workflows: the runner context in job-level env is not rejected"; fi
# Each scope has its own allowlist: matrix exists for a job, not for the
# workflow-level env.
printf 'on: push\nenv:\n  X: ${{ matrix.foo }}\njobs:\n  j:\n    runs-on: ubuntu-latest\n    env:\n      Y: ${{ matrix.foo }}\n    steps:\n      - run: "true"\n' > "$out/bad-workflow-env.yml"
wc_out=$(python3 -I "$root/tests/workflow_check.py" --no-actionlint "$out/bad-workflow-env.yml"); wc_rc=$?
if [ "$wc_rc" -eq 1 ] && grep -q ':3: context "matrix" is not available in workflow-level env' <<< "$wc_out" \
   && ! grep -q ':8:' <<< "$wc_out"
then pass "workflows: matrix in workflow-level env is rejected, in job-level env accepted"
else fail "workflows: per-scope env contexts: $wc_out"; fi
# Where actionlint is required (CI), a missing one is an error.
wc_rc=0; ACTIONLINT= PATH=/nonexistent REQUIRE_ACTIONLINT=1 "$(command -v python3)" -I "$root/tests/workflow_check.py" "$root"/.github/workflows/ci.yml > /dev/null 2>&1 || wc_rc=$?
if [ "$wc_rc" -eq 1 ]; then pass "workflows: REQUIRE_ACTIONLINT=1 without actionlint fails"
else fail "workflows: REQUIRE_ACTIONLINT=1 without actionlint passes (exit $wc_rc)"; fi

# --- The differential and ABI harnesses, quick modes (docs/TESTING.md):
#     self-tests against gcc and injected faults, and the compiler under
#     test once it compiles C.
for h in difftest abi; do
  "$root/tests/$h/quick.sh" > "$out/$h-quick.log" 2>&1; hrc=$?
  grep -E '^(PASS|FAIL|SKIP) ' "$out/$h-quick.log"
  passes=$((passes + $(grep -c '^PASS ' "$out/$h-quick.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/$h-quick.log")))
  if [ "$hrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/$h-quick.log"; then
    fail "$h quick mode exited $hrc: $(tail -3 "$out/$h-quick.log")"; fi
done

echo "---"; echo "$passes passed, $fails failed"
[ "$fails" -eq 0 ]
