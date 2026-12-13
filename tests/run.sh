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
# A stale lean-cc (left over from an earlier build, when the current
# sources do not build) would test another compiler: refuse it.
if command -v lake > /dev/null && ! (cd "$root" && lake --no-build build lean-cc > /dev/null 2>&1); then
  echo "lean-cc is not up to date with the sources (lake --no-build build lean-cc fails); run lake build"; exit 1; fi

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
if "$cc" -c "$fx/a.c" -o "$out/x.o" 2>"$out/err.txt"; then fail "driver: C input without a C backend must fail"
else grep -q "code generation for C is not implemented yet" "$out/err.txt" && [ ! -e "$out/x.o" ] \
  && pass "driver: C input in the slice stops explicitly before code generation" || fail "driver: C stop message"; fi
if "$cc" -ffast-math --fixture=two-unit/a -S -o "$out/y.s" 2>/dev/null; then fail "driver: -ffast-math must be rejected"
else pass "driver: semantics-changing flag rejected"; fi
"$cc" -E -DFOO=3 -x c - <<<"int y = FOO;" | grep -q "int y = 3;" && pass "driver: -E reads standard input" || fail "driver: -E from stdin"
"$cc" -c - <<<"" >/dev/null 2>&1 && fail "driver: -c - without -x must fail" || pass "driver: -c - without -x rejected"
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

# --- The driver against the host gcc, flag family by flag family
#     (tests/driver/flags.sh), the assembler and linker tables against the
#     host tools (tests/driver/tooltables.sh), and the configure-time compiler detection of
#     Autoconf, CMake and Meson (tests/driver/probes.sh).
for t in flags tooltables probes; do
  "$root/tests/driver/$t.sh" "$cc" "$out/driver-$t" > "$out/driver-$t.log" 2>&1; trc=$?
  grep -E '^(PASS|FAIL|SKIP) ' "$out/driver-$t.log" | sed "s/^\(PASS\|FAIL\|SKIP\) /\1 driver-$t: /"
  passes=$((passes + $(grep -c '^PASS ' "$out/driver-$t.log")))
  fails=$((fails + $(grep -c '^FAIL ' "$out/driver-$t.log")))
  if [ "$trc" -ne 0 ] && ! grep -q '^FAIL ' "$out/driver-$t.log"; then
    fail "tests/driver/$t.sh exited $trc: $(tail -3 "$out/driver-$t.log")"; fi
done

# --- C input: lean-c-frontend and the first-slice check (tests/slice1).
# Every file in accept/ (and every fixture source) is in the slice; every
# file in reject/ is not, for the reason its `expect:` line names.
for f in "$root"/tests/slice1/accept/*.c "$root"/tests/fixtures/*/[ab].c; do
  n=${f#"$root"/tests/}
  if "$cc" -fsyntax-only "$f" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ]; then pass "slice1: accepts $n"
  else fail "slice1: accepts $n: $(head -3 "$out/s1.err")"; fi
done
for f in "$root"/tests/slice1/reject/*.c; do
  n=${f#"$root"/tests/}; id=$(sed -n 's/.*expect: \([a-z0-9.-]*\).*/\1/p' "$f")
  [ -n "$id" ] || { fail "slice1: $n has no expect: line"; continue; }
  if "$cc" -fsyntax-only "$f" 2>"$out/s1.err"; then fail "slice1: rejects $n (it was accepted)"
  elif grep -F -- "[$id]" "$out/s1.err" | grep -qF -- "$f:" \
       && grep -q "lean-cc: .*: outside the first slice" "$out/s1.err"; then pass "slice1: rejects $n ($id)"
  else fail "slice1: rejects $n: expected [$id] at a position in the file, got: $(head -3 "$out/s1.err")"; fi
done
s1="$root/tests/slice1"
# The frontend's own rejections are reported as such.
printf 'int f(void) { return 1 +; }\n' > "$out/bad.c"
if "$cc" -fsyntax-only "$out/bad.c" 2>"$out/s1.err"; then fail "slice1: a syntax error must fail"
else grep -q "rejected by lean-c-frontend" "$out/s1.err" && grep -q "^$out/bad.c:1:" "$out/s1.err" \
  && pass "slice1: frontend diagnostics are reported" || fail "slice1: frontend diagnostics: $(head -3 "$out/s1.err")"; fi
# A static initialiser whose constant folding overflowed (C11 6.6p4) is
# rejected, also under -w (PR 10's fourth review); one that does not
# overflow is accepted.
printf 'int x = 2147483647 + 1;\nint main(void) { return x; }\n' > "$out/ovf.c"
for w in "" "-w"; do
  if "$cc" -fsyntax-only $w "$out/ovf.c" 2>"$out/s1.err"; then fail "slice1: overflowing static initialiser must fail ${w:-(no -w)}"
  else grep -q "a constant expression overflows (C11 6.6p4)" "$out/s1.err" \
    && pass "slice1: overflowing static initialiser rejected ${w:-(no -w)}" || fail "slice1: overflow message: $(head -3 "$out/s1.err")"; fi
done
printf 'int x = 2147483646 + 1;\nint main(void) { return x; }\n' > "$out/novf.c"
"$cc" -fsyntax-only "$out/novf.c" 2>"$out/s1.err" && [ ! -s "$out/s1.err" ] \
  && pass "slice1: static initialiser at the int bound accepted" || fail "slice1: no overflow: $(head -3 "$out/s1.err")"
# Every input is checked, and the run fails if one is rejected.
if "$cc" -fsyntax-only "$s1/accept/control.c" "$s1/reject/for.c" 2>"$out/s1.err"; then fail "slice1: mixed inputs must fail"
else grep -q "1 of 2 C inputs rejected" "$out/s1.err" && pass "slice1: every input is checked" || fail "slice1: mixed inputs: $(tail -1 "$out/s1.err")"; fi
# A rejected program also stops -c, before code generation.
if "$cc" -c "$s1/reject/for.c" -o "$out/for.o" 2>"$out/s1.err"; then fail "slice1: -c on a rejected program must fail"
else grep -q "\[slice1.stmt\]" "$out/s1.err" && [ ! -e "$out/for.o" ] && pass "slice1: -c reports the rejection" || fail "slice1: -c rejection"; fi
# Preprocessor options reach the frontend: -D, -U, -I, -include.
# The header lives in its own directory, found only through -I.
mkdir -p "$out/inc"
printf '#include "t.h"\nT f(T x) { return x; }\n#ifdef BAD\nlong y;\n#endif\n' > "$out/d.c"; printf '/* empty */\n' > "$out/inc/t.h"
"$cc" -fsyntax-only -DT=int -DBAD -UBAD -I"$out/inc" "$out/d.c" 2>/dev/null && pass "slice1: -D, -U and -I reach the frontend" || fail "slice1: -D/-U/-I"
"$cc" -fsyntax-only -DT=int "$out/d.c" 2>/dev/null && fail "slice1: without -I the header must not be found" || pass "slice1: the header needs the -I path"
"$cc" -fsyntax-only -D T=long -I "$out/inc" "$out/d.c" 2>/dev/null && fail "slice1: -D T=long must be rejected" || pass "slice1: a -D that leaves the slice is rejected"
printf '#define T int\n' > "$out/inc.h"
"$cc" -fsyntax-only -include "$out/inc.h" -I"$out/inc" "$out/d.c" 2>/dev/null && pass "slice1: -include reaches the frontend" || fail "slice1: -include"
# Options and inputs the frontend path does not take are refused, not dropped.
"$cc" -fsyntax-only -isystem "$out" "$s1/accept/control.c" 2>"$out/s1.err" && fail "slice1: -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && pass "slice1: unsupported preprocessor option refused" || fail "slice1: -isystem message"; }
"$cc" -fsyntax-only -std=c99 "$s1/accept/control.c" 2>/dev/null && fail "slice1: -std=c99 must be refused" || pass "slice1: dialect the frontend lacks refused"
"$cc" -fsyntax-only -std=c11 "$s1/accept/control.c" && pass "slice1: -std=c11 accepted" || fail "slice1: -std=c11"
cp "$s1/accept/control.c" "$out/pre.i"
"$cc" -c "$out/pre.i" -o "$out/pre.o" 2>"$out/s1.err" && fail "slice1: .i input must be refused" \
  || { grep -q "preprocessed (.i) input is not supported" "$out/s1.err" && pass "slice1: .i input refused" || fail "slice1: .i message"; }
# PR 10's first review: with -fsyntax-only a .i input beside a .c one is
# refused too, not dropped unchecked.
printf 'int f(void) { return 1 +; }\n' > "$out/bad.i"
"$cc" -fsyntax-only "$s1/accept/control.c" "$out/bad.i" 2>"$out/s1.err" && fail "slice1: -fsyntax-only with a .i input must fail" \
  || { grep -q "bad.i: preprocessed (.i) input is not supported" "$out/s1.err" && pass "slice1: -fsyntax-only refuses a .i input beside a .c one" \
       || fail "slice1: -fsyntax-only .i message: $(head -3 "$out/s1.err")"; }
# -Werror cannot be applied by the frontend, so it is refused with C input.
printf '#warning w\nint x;\n' > "$out/warn.c"
"$cc" -fsyntax-only -Werror "$out/warn.c" 2>"$out/s1.err" && fail "slice1: -Werror with #warning must fail" \
  || { grep -q "'-Werror' is not supported with C input" "$out/s1.err" && pass "slice1: -Werror refused with C input" \
       || fail "slice1: -Werror message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -Werror=unused "$s1/accept/control.c" 2>/dev/null && fail "slice1: -Werror= must be refused" \
  || pass "slice1: -Werror= refused with C input"
# Where the driver host-preprocesses C (a dependency file, -save-temps),
# the frontend still checks the C source itself: a rejected program is
# reported as such, and no dependency file is published.
mkdir -p "$out/mdc"; cp "$s1/reject/for.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD for.c 2>"$out/s1.err"); then fail "slice1: -c -MD on a rejected program must fail"
else grep -q "\[slice1.stmt\]" "$out/s1.err" && [ ! -e "$out/mdc/for.d" ] && [ ! -e "$out/mdc/for.o" ] \
  && pass "slice1: -c -MD reports the slice rejection, publishes nothing" || fail "slice1: -c -MD: $(head -3 "$out/s1.err")"; fi
if (cd "$out/mdc" && "$cc" -c -save-temps for.c 2>"$out/s1.err"); then fail "slice1: -c -save-temps on a rejected program must fail"
else grep -q "\[slice1.stmt\]" "$out/s1.err" && [ -s "$out/mdc/for.i" ] \
  && pass "slice1: -c -save-temps keeps the .i and reports the slice rejection" || fail "slice1: -c -save-temps: $(head -3 "$out/s1.err")"; fi
cp "$s1/accept/control.c" "$out/mdc/"
if (cd "$out/mdc" && "$cc" -c -MD control.c 2>"$out/s1.err"); then fail "slice1: -c -MD of C must stop before code generation"
else grep -q "code generation for C is not implemented yet" "$out/s1.err" && [ ! -e "$out/mdc/control.d" ] \
  && pass "slice1: -c -MD of an in-slice program stops before code generation" || fail "slice1: -c -MD in slice: $(head -3 "$out/s1.err")"; fi
# An option the frontend does not take is refused with -c too.
"$cc" -c -isystem "$out" "$s1/accept/control.c" -o "$out/is.o" 2>"$out/s1.err" && fail "slice1: -c -isystem must be refused" \
  || { grep -q "not supported with C input" "$out/s1.err" && [ ! -e "$out/is.o" ] && pass "slice1: -c with an unsupported preprocessor option refused" \
       || fail "slice1: -c -isystem message: $(head -3 "$out/s1.err")"; }
# -fsyntax-only writes nothing, so outputs it would owe are refused.
"$cc" -fsyntax-only -MD "$s1/accept/control.c" 2>"$out/s1.err" && fail "slice1: -fsyntax-only -MD must be refused" \
  || { grep -q "'-MD' is not supported with -fsyntax-only" "$out/s1.err" && pass "slice1: -fsyntax-only -MD refused" \
       || fail "slice1: -fsyntax-only -MD message: $(head -3 "$out/s1.err")"; }
"$cc" -fsyntax-only -save-temps "$s1/accept/control.c" 2>"$out/s1.err" && fail "slice1: -fsyntax-only -save-temps must be refused" \
  || { grep -q "'-save-temps' is not supported with -fsyntax-only" "$out/s1.err" && pass "slice1: -fsyntax-only -save-temps refused" \
       || fail "slice1: -fsyntax-only -save-temps message: $(head -3 "$out/s1.err")"; }
# Codex review of PR 15, round 1: the frontend's force-included feature
# header redefines __has_builtin and the like after the command line, so a
# -D or -U of them is refused rather than silently overridden.
printf '#if __has_builtin(__builtin_expect)\nint f(void) { return 0; }\n#endif\n' > "$out/hb.c"
"$cc" -fsyntax-only "$out/hb.c" && pass "slice1: __has_builtin answers for the frontend" || fail "slice1: __has_builtin"
for d in "-D__has_builtin(x)=0" "-U__has_feature" "-D__has_extension(x)=1" "-D__lean_cfront_has_builtin___builtin_expect=0"; do
  "$cc" -fsyntax-only "$d" "$out/hb.c" 2>"$out/s1.err" && fail "slice1: $d must be refused" \
    || { grep -q "lean-c-frontend defines '.*' itself" "$out/s1.err" && pass "slice1: $d refused" \
         || fail "slice1: $d message: $(head -3 "$out/s1.err")"; }
done
"$cc" -fsyntax-only -U __has_builtin "$out/hb.c" 2>"$out/s1.err" && fail "slice1: separate -U __has_builtin must be refused" \
  || { grep -q "'-U __has_builtin' is not supported" "$out/s1.err" && pass "slice1: separate -U __has_builtin refused" \
       || fail "slice1: separate -U message: $(head -3 "$out/s1.err")"; }
# Same round: an unused helper of <math.h> is removed (accept/mathh.c), but
# a used one is kept and checked: fpclassify's double helper is reported.
"$cc" -fsyntax-only "$s1/reject/fpclassify.c" 2>"$out/s1.err" && fail "slice1: fpclassify must be rejected" \
  || { grep -q "'__lean_cfront_fpclassify' has type 'double'" "$out/s1.err" && pass "slice1: a used <math.h> helper is checked" \
       || fail "slice1: fpclassify helper: $(head -3 "$out/s1.err")"; }

# --- The theorem-list parser (scripts/main-theorems.sh) reads a last line
#     without a newline (PR 10's first review).
mkdir -p "$out/mt/scripts"
printf '# c\nM.A a.one\nM.B b.two' > "$out/mt/scripts/main-theorems.txt"
if (cd "$out/mt" && . "$root/scripts/main-theorems.sh" && [ "${mt_names[*]}" == "a.one b.two" ] && [ "$mt_modules" == "M.A,M.B" ]); then
  pass "main-theorems: an unterminated last line is read"
else fail "main-theorems: an unterminated last line is read"; fi
printf 'M.A a.one\nM.B' > "$out/mt/scripts/main-theorems.txt"
(cd "$out/mt" && . "$root/scripts/main-theorems.sh") 2>/dev/null && fail "main-theorems: a malformed unterminated last line must be refused" \
  || pass "main-theorems: a malformed unterminated last line is refused"
printf 'M.A a.one S.one\nM.B b.two S.two' > "$out/mt/scripts/main-proved.txt"
if (cd "$out/mt" && mt_list=scripts/main-proved.txt mt_stmt=1 && . "$root/scripts/main-theorems.sh" && [ "${mt_names[*]}" == "a.one b.two" ] && [ "${mt_stmts[*]}" == "S.one S.two" ]); then
  pass "main-proved: theorems and their statements are read"
else fail "main-proved: theorems and their statements are read"; fi
printf 'M.A a.one\n' > "$out/mt/scripts/main-proved.txt"
(cd "$out/mt" && mt_list=scripts/main-proved.txt mt_stmt=1 && . "$root/scripts/main-theorems.sh") 2>/dev/null && fail "main-proved: a line without a statement must be refused" \
  || pass "main-proved: a line without a statement is refused"

# --- The mutation harness's helpers (test spans, private scratch copies).
python3 -I "$root/tests/mutation_check_test.py" > "$out/mutation-check-test.log" 2>&1; mrc=$?
grep -E '^(PASS|FAIL) ' "$out/mutation-check-test.log"
passes=$((passes + $(grep -c '^PASS ' "$out/mutation-check-test.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/mutation-check-test.log")))
if [ "$mrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/mutation-check-test.log"; then
  fail "mutation-check unit tests exited $mrc: $(tail -3 "$out/mutation-check-test.log")"; fi

# --- The linked-image check end to end (tests/link-image.sh).
"$root/tests/link-image.sh" > "$out/link-image.log" 2>&1; lrc=$?
grep -E '^(PASS|FAIL) ' "$out/link-image.log"
passes=$((passes + $(grep -c '^PASS ' "$out/link-image.log")))
fails=$((fails + $(grep -c '^FAIL ' "$out/link-image.log")))
if [ "$lrc" -ne 0 ] && ! grep -q '^FAIL ' "$out/link-image.log"; then
  fail "link-image tests exited $lrc: $(tail -3 "$out/link-image.log")"; fi

# --- The emission smoke test (tests/emit/smoke.sh: the hand-built Mx
#     unit printed, assembled by GNU as, its instruction boundaries
#     compared with objdump's, linked with a C driver and run); skipped
#     without GNU as, objdump or gcc (PR 21's first review).
if command -v as > /dev/null && as --version 2>/dev/null | grep -q "GNU assembler" \
   && command -v objdump > /dev/null && command -v gcc > /dev/null; then
  if "$root/tests/emit/smoke.sh" > "$out/emit-smoke.log" 2>&1; then pass "emit smoke: $(tail -1 "$out/emit-smoke.log")"
  else fail "emit smoke (tests/emit/smoke.sh): $(tail -3 "$out/emit-smoke.log")"; fi
else echo "SKIP emit smoke: needs GNU as, objdump and gcc"; fi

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
