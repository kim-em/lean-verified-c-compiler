#!/usr/bin/env bash
# The compiler-detection phase of Autoconf, CMake and Meson, run with
# CC=lean-cc, each if the tool is installed (SKIP otherwise). The test
# projects are written here; nothing is fetched.
#
# lean-cc compiles C through the verified pipeline, so the script first
# compiles, links and runs a one-line C program; any failure is a FAIL,
# and the tools are not run. Then each tool's detection must succeed, or
# fail as an expected rejection: the check that decided the failure
# (Autoconf's last check before its error, CMake's "simple test program",
# Meson's sanity check) must show the first slice's explicit rejection of
# the tool's own test program, about a C input file, and not a driver
# deficiency. (At milestone 3, Autoconf's test program declares
# `int main ()` without a prototype, `[slice.function]`, and CMake's
# `int main(int argc, char* argv[])` has `char **`, `[slice.type]`:
# both are outside the slice, so their detection fails, for that
# reason.)
# In every case, every option lean-cc refused during detection must be one
# that gcc refuses too (or a code-generation setting the verified backend
# states it does not carry out yet, which is listed): the tools probe compilers with options of other
# vendors (`-V`, `-qversion`, `-Aa`, `--target=…`), and a GCC-compatible
# driver may reject only those. The version probe (`--version`) must
# have been answered, where the tool asks it: its log must contain
# lean-cc's version banner itself, not just the command.
#
# Usage: tests/driver/probes.sh LEAN-CC OUTDIR
set -uo pipefail
cc=$1; out=$2
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "probes: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
# Absolute (the harness may cd), and resolved before the counter is opened
# (an unresolved OUTDIR is the failure, not a counter at /.results.count).
# A newline in it is refused (command substitution would drop a trailing one).
case $out in *$'\n'*) echo "FAIL refusing an output directory with a newline"; exit 2 ;; esac
rdir=$(CDPATH= cd -- "$out" && pwd) && [ -d "$rdir" ] || { echo "FAIL cannot create or resolve the output directory $out"; exit 2; }
results="$rdir/.results.count"; : > "$results" || { echo "FAIL cannot create $results"; exit 2; }
# tally: one byte for a result; a counter that cannot be written is a
# failure, reported (the trailer then disagrees with the result lines).
tally() { printf . >> "$results" || { fails=$((fails+1)); echo "FAIL the result counter $results cannot be written"; }; }
pass() { tally; passes=$((passes+1)); printf 'PASS %s\n' "${1//$'\n'/ }"; }
fail() { tally; fails=$((fails+1)); printf 'FAIL %s\n' "${1//$'\n'/ }"; }
skip() { tally; printf 'SKIP %s\n' "${1//$'\n'/ }"; }

# The diagnostic of an expected rejection: a tool's test program outside
# the first slice.
nocompile="outside the slice"

banner=$("$cc" --version | head -1)
printf 'int main(void) { return 0; }\n' > "$out/hello.c"
if (cd "$out" && "$cc" hello.c -o hello 2>"$out/hello.err") && "$out/hello"; then
  echo "# lean-cc compiles and links C: detection must succeed, or fail on a test program outside the slice"
else
  fail "a one-line C program fails to build: $(head -1 "$out/hello.err")"
  echo "---"; echo "$passes passed, $fails failed"; exit 1
fi

# decisive TOOL LOG: the part of LOG that records the check whose failure
# stopped the tool.
decisive() {
  case $1 in
    autoconf) awk '/^configure:[0-9]+: checking /{buf=""} {buf=buf $0 "\n"} /^configure:[0-9]+: error:/{printf "%s", buf; exit}' "$2" ;;
    cmake) sed -n '/is not able to compile a simple test program/,/CMake will not be able to correctly generate/p' "$2" ;;
    meson) awk '/Sanity testing|^Running compile:/{buf=""} {buf=buf $0 "\n"} /ERROR:/{printf "%s", buf; exit}' "$2" ;;
  esac
}

# check TOOL RC VERSION-PROBED DECISIVE-LOG LOG...: the expected outcome,
# read from the tool's logs. VERSION-PROBED is 1 for the tools that always
# run `CC --version` (Autoconf logs it; Meson identifies compilers by it).
check() {
  local tool=$1 rc=$2 vp=$3 dlog=$4; shift 4
  local logs=("$@") all="$out/$tool-all.log"
  cat "${logs[@]}" > "$all" 2>/dev/null
  if [ "$rc" -eq 0 ]; then pass "$tool: compiler detection succeeds"
  else
    decisive "$tool" "$dlog" > "$out/$tool-decisive.log"
    if ! [ -s "$out/$tool-decisive.log" ]; then fail "$tool: detection failed (exit $rc), and the check that stopped it is not found in $dlog"
    elif grep -qE -- "lean-cc: [^ ]*\.c: $nocompile" "$out/$tool-decisive.log" \
         && grep -qE '\[slice\.[a-z0-9.-]*\]' "$out/$tool-decisive.log" \
         && ! grep -qE '\[(slice|bounds|names|typed|scoped)[a-z0-9]+\.[a-z0-9.-]*\]' "$out/$tool-decisive.log"; then
      pass "$tool: detection fails as an expected rejection: its test program is outside the slice ($(grep -o '\[slice\.[a-z0-9.-]*\]' "$out/$tool-decisive.log" | sort -u | tr '\n' ' '))"
    else fail "$tool: detection failed (exit $rc), not on the slice's rejection of its test program with a current [slice.*] id"; fi
  fi
  if [ "$vp" -eq 1 ]; then
    grep -qxF -- "$banner" "$all" && pass "$tool: the version probe was answered" \
      || fail "$tool: no lean-cc version banner ($banner) in its log"
  fi
  local bad=0 n=0 f
  while IFS= read -r f; do
    n=$((n+1))
    if gcc "$f" -c -x c /dev/null -o /dev/null 2>/dev/null; then
      bad=1; fail "$tool: lean-cc refused '$f', which gcc accepts"
    fi
  done < <(grep -o "lean-cc: unsupported option '[^']*'\|lean-cc: '[^']*' is not supported: [a-z]*" "$all" \
             | grep -v "is not supported: the$" \
             | sed -e "s/^lean-cc: unsupported option '//" -e "s/^lean-cc: '//" -e "s/'.*//" | sort -u)
  [ "$bad" -eq 0 ] && pass "$tool: every option lean-cc refused ($n) is one gcc refuses too"
  # Code-generation settings the verified backend does not carry out yet
  # (docs/DRIVER.md) are refused too; they are listed, not failed.
  local cg
  cg=$(grep -o "lean-cc: '[^']*' is not supported: the verified backend" "$all" | sed -e "s/^lean-cc: '//" -e "s/'.*//" | sort -u | tr '\n' ' ')
  [ -z "$cg" ] || echo "# $tool: code-generation settings the verified backend refused: $cg"
}

# --- Autoconf: AC_PROG_CC (with its -g and C-standard probes), AC_PROG_CPP,
#     AC_PROG_CC_C_O and a header check.
if command -v autoconf >/dev/null; then
  d="$out/autoconf"; mkdir -p "$d"
  cat > "$d/configure.ac" <<'EOF'
AC_INIT([lean-cc-probe], [1])
AC_PROG_CC
AC_PROG_CPP
AC_PROG_CC_C_O
AC_CHECK_HEADERS([stdio.h], [], [AC_MSG_ERROR([the header check failed for stdio.h])])
AC_OUTPUT
EOF
  if (cd "$d" && autoconf >autoconf.out 2>&1); then
    mkdir -p "$d/gcc-build"
    (cd "$d/gcc-build" && timeout 600 ../configure CC=gcc >configure.out 2>&1) \
      && pass "autoconf: the probe project configures with gcc" || fail "autoconf: the probe project fails with gcc"
    (cd "$d" && timeout 600 ./configure CC="$cc" >configure.out 2>&1); rc=$?
    check autoconf "$rc" 1 "$d/config.log" "$d/configure.out" "$d/config.log"
  else fail "autoconf: cannot generate configure: $(head -1 "$d/autoconf.out")"; fi
else skip "autoconf: not installed"; fi

# --- CMake: project() with C, which identifies the compiler, detects its
#     ABI and checks that it works; then a check_c_source_compiles probe.
if command -v cmake >/dev/null; then
  d="$out/cmake"; mkdir -p "$d/src"
  cat > "$d/src/CMakeLists.txt" <<'EOF'
cmake_minimum_required(VERSION 3.10)
project(lean_cc_probe C)
include(CheckCSourceCompiles)
check_c_source_compiles("int main(void) { return 0; }" HAVE_TRIVIAL_PROGRAM)
# A feature probe that fails must fail the configuration, so that the
# success path checks it.
if(NOT HAVE_TRIVIAL_PROGRAM)
  message(FATAL_ERROR "check_c_source_compiles failed on a trivial program")
endif()
EOF
  # Control: with gcc, the project (and its assertion) configures.
  (cd "$d" && CC=gcc timeout 600 cmake -S src -B gcc-build >cmake-gcc.out 2>&1) \
    && pass "cmake: the probe project configures with gcc" || fail "cmake: the probe project fails with gcc: $(tail -3 "$d/cmake-gcc.out")"
  (cd "$d" && CC="$cc" timeout 600 cmake -S src -B build >cmake.out 2>&1); rc=$?
  mapfile -t logs < <(find "$d/build" -maxdepth 2 \( -name '*.log' -o -name '*.yaml' \) 2>/dev/null)
  check cmake "$rc" 0 "$d/cmake.out" "$d/cmake.out" "${logs[@]}"
else skip "cmake: not installed"; fi

# --- Meson: project() with C (compiler detection, its -E -dM probe and
#     the sanity check), then a has_argument probe.
if command -v meson >/dev/null; then
  d="$out/meson"; mkdir -p "$d/src"
  cat > "$d/src/meson.build" <<'EOF'
project('lean_cc_probe', 'c')
if not meson.get_compiler('c').has_argument('-Wall')
  error('has_argument(-Wall) is false')
endif
EOF
  (cd "$d" && CC=gcc timeout 600 meson setup src gcc-build >meson-gcc.out 2>&1) \
    && pass "meson: the probe project configures with gcc" || fail "meson: the probe project fails with gcc: $(tail -3 "$d/meson-gcc.out")"
  (cd "$d" && CC="$cc" timeout 600 meson setup src build >meson.out 2>&1); rc=$?
  check meson "$rc" 1 "$d/build/meson-logs/meson-log.txt" "$d/meson.out" "$d/build/meson-logs/meson-log.txt"
else skip "meson: not installed"; fi

echo "---"; echo "$passes passed, $fails failed"
wc -c < "$results" > /dev/null || { echo "FAIL the result counter $results cannot be read"; exit 2; }
echo "probes: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
