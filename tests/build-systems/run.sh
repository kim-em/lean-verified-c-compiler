#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# Real builds with CC=lean-cc (PLAN.md, milestone 5; docs/TESTING.md,
# *Build systems*).
#
# 1. The toy projects (tests/build-systems/{autoconf,cmake,meson}, with
#    the C sources of tests/build-systems/common): an Autoconf/Automake, a
#    CMake and a Meson project, each with two translation units in a static
#    library, two programs, two configure-time link probes (one that must
#    succeed, one that must fail) and its own test runner (`make check`,
#    `ctest`, `meson test`). Each is built with gcc (the control) and with
#    lean-cc, in sibling directories, and with lean-cc:
#      - it configures, and its configuration header is gcc's;
#      - it builds, and every object in the build tree is lean-cc's (no
#        `GCC:` .comment, which every gcc object has: checked on the
#        control); the objects are listed;
#      - its own tests pass, and the demonstration program prints the
#        expected text;
#      - the dependency information the build tool keeps (Automake's
#        .deps, Ninja's deps log) is gcc's, less gcc's implicit
#        <stdc-predef.h> (`without_predef`, `ninja_records`), and touching the header
#        rebuilds the objects that include it;
#      - both linked programs pass the linked-image check: the driver
#        runs it on the build system's link from the unit records of
#        lean-cc's objects (docs/DRIVER.md, *Checking separate links*),
#        and here it is run again, from the records alone
#        (`lean-cc --check-image=FILE`) and against the sources
#        (`--check-image --c-unit`).
#    Where a tool's defaults need a setting the slice or the verified
#    backend does not have yet, the defaults are tried first (below):
#    Autoconf's native configure must succeed (its check "whether we are
#    cross compiling" compiles and runs a program with the string
#    literals "conftest.out" and "w", fopen's arguments, in the slice
#    since the string-literal expressions PR; if it fails, the failure is
#    reported and the rest is checked on a cross build, --build/--host,
#    which neither compiles nor runs that probe). Meson's setup and build
#    with its defaults must succeed, with -g in every recorded compile of
#    its C sources and the debug setting in each object's unit record
#    (PLAN.md's milestone 14 line-table exit, carried by M11 D1b3a:
#    docs/design/HARDENING.md, *D: debug information*), and pass
#    meson test; its -Ddebug=false tree is set up, built and tested too.
#    (Its b_staticpic -fPIC objects are accepted, milestone 6's PIC
#    compile side, PIC PR 6a.)
#    Autoconf 2.69 is skipped: its test program `int main ()` has no
#    prototype, outside the slice (tests/driver/probes.sh covers it).
#
# 2. The pinned real projects (tests/MANIFEST, kind tool: expat, Autoconf;
#    zlib, CMake; inih, Meson), when their cache is present (bench/fetch.sh
#    NAME; verified here with --verify-only against the checked-in
#    tests/MANIFEST). Each is configured and built with gcc as the
#    control, then with lean-cc, whose build must either succeed, or fail
#    cleanly: judged per lean-cc invocation (the build tools get
#    copies of lean-cc-wrap.sh as CC and first in PATH, which records each invocation's exit status
#    and diagnostics), every failing one must be a slice rejection with
#    its reasons ([slice.*], ...), a rejection by lean-c-frontend with its
#    diagnostics, or the refusal of a named option with its reason; a
#    crash, a signal, a timeout or an internal error is a failure,
#    whatever else the build reports. Every object and ELF file left in
#    the build tree must be a recorded output of lean-cc (no fallback). The reasons are summarised, so the
#    log says which slice each project waits for. These run upstream's
#    build scripts, which is what they are fetched for (bench/fetch.sh
#    itself never executes fetched files).
#
# Environment:
#   BUILD_SYSTEMS_REQUIRE=toy,real  a required part that cannot run (a
#     tool or the cache missing) is a failure, not a skip (nightly.yml's
#     long job requires both; toy alone is a supported local setting)
#   BUILD_SYSTEMS_SKIP=PART,...  parts not to run (autoconf cmake meson
#     expat zlib inih); a required one fails
#   BENCH_CACHE  where the pinned projects are cached (as bench/fetch.sh)
#
# OUTDIR must not exist (it is created) or be an empty real directory;
# anything else is refused, exit 2. Nothing the caller supplies is ever
# deleted or emptied (lib.sh, *Deletion*). The builds run in a private
# workspace under TMPDIR; OUTDIR gets their logs, in OUTDIR/logs.XXXXXX.
#
# Usage: tests/build-systems/run.sh LEAN-CC OUTDIR
set -uo pipefail
# A known environment (PR 50's sixth review): no CDPATH (so a relative
# cd cannot leave the workspace), no inherited dependency outputs (gcc
# would append to them; lean-cc refuses them), and the C locale, in which
# the build tools' crash diagnostics are matched (lib.sh, crash_marker).
unset CDPATH DEPENDENCIES_OUTPUT SUNPRO_DEPENDENCIES
export LC_ALL=C LANG=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
[ $# -eq 2 ] || { echo "usage: tests/build-systems/run.sh LEAN-CC OUTDIR" >&2; exit 2; }
cc=$1; out=$2
case $cc in /*) ;; *) cc="$PWD/$cc" ;; esac
case $out in /*) ;; *) out="$PWD/$out" ;; esac
[ -x "$cc" ] && [ -f "$cc" ] || { echo "build-systems: $cc is not an executable lean-cc" >&2; exit 2; }
passes=0; fails=0
pass() { bs_tally; passes=$((passes+1)); printf 'PASS %s\n' "${1//$'\n'/ }"; }
# A failure's text on one line: tests/run.sh keeps only the result lines
# of this script's output, so a later line of a quoted diagnostic would
# be lost.
# (as_text: lib.sh.)
fail() { bs_tally; fails=$((fails+1)); printf 'FAIL %s\n' "${1//$'\n'/ }" | as_text; }
note() { echo "# $1"; }
# shellcheck source=tests/build-systems/lib.sh
. "$here/lib.sh"
case $cc in *$'\n'*) echo "build-systems: refusing a LEAN-CC path with a newline" >&2; exit 2 ;; esac
prepare_outdir "$out" || exit 2
outdir=$OUTDIR_RESOLVED
# Everything is built in a private workspace (lib.sh, make_workspace),
# and only its logs are copied into OUTDIR, at the end, as plain files
# (publish_results; PR 50's fifth review). The workspace is then removed.
case ${BENCH_CACHE:-} in ''|/*) ;; *) BENCH_CACHE="$PWD/$BENCH_CACHE" ;; esac
make_workspace || exit 2
trap 'finish_run "$outdir" || exit 1' EXIT
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to $BS_RESULTS, in the private workspace (from a subshell too; lib.sh's skip too), and the
# last line printed is "build-systems-run: N results", N the number of result lines.
BS_RESULTS="$WORK/.results.count"; : > "$BS_RESULTS" || exit 2
out=$WORK
cd -- "$WORK" || exit 2
export LEANCC_REAL=$cc
# The lean-cc builds look C compilers up in a PATH whose first directory
# holds only the wrapper (cc, gcc, c99, clang; lib.sh, make_shim), and
# get its cc as CC: one word, whatever the checkout's path (PR 50's fourth
# review). The gcc controls run with the original PATH.
origpath=$PATH
make_shim "$WORK" || exit 2
lcc="$SHIM/cc"
export PATH="$SHIM:$PATH"
ctl() { PATH=$origpath "$@"; }
jobs=4
# The link flags of an executable the linked-image check reads
# (CheckImage.dynLinkFlags): non-PIE, eagerly bound, relocations kept.
imgld="-no-pie -Wl,-z,now -Wl,--emit-relocs"
# CMake's generator is pinned, so that the build tool's options are
# Make's whatever CMAKE_GENERATOR says (PR 50's first review).
cmgen=(-G "Unix Makefiles")

# setup SYS: the project's sources in $out/SYS/src, a private copy with
# no symbolic link (no_links).
setup() {
  mkdir -p "$out/$1/src"
  cp -L "$here/common/"*.c "$here/common/"*.h "$out/$1/src/" && cp -RL "$here/$1/." "$out/$1/src/" && no_links "$1: the sources" "$out/$1/src"
}

# image_checks NAME BUILD-DIR SRC-DIR DEMO TEST TIMES MARK INV-DIR: both programs pass the
# linked-image check, from their unit records (each unit replayed with its
# own recorded options and code model) and with explicit --c-unit
# sources, all given one set of frontend options: an agreement check for
# these sources, which do not branch on the code-model macros (Meson
# compiles the library's units with -fPIC, the programs' without). The
# optimisation level is not one of that set: each --c-unit is checked at
# the level the build compiled it at (lib.sh, compile_level, from the
# compiles recorded in INV-DIR, the invocations that made the objects
# linked), since the units' code depends on it (Autoconf's default CFLAGS
# has -O2 for lean-cc; CMake's and Meson's builds here are at -O0).
# lean-cc runs directly, so with the original PATH (its host gcc).
# published LOG (lib.sh): LOG's name for a reader of the published logs.
image_checks() {
  local name=$1 b=$2 s=$3 times=$6 mark=$7 inv=$8
  local p u lv_arith lv_seq lv_demo lv_test_mini
  for p in "$4" "$5"; do
    # The build system's own link of the program ran the check: its time
    # report (--time-report in LDFLAGS) has a check-image pass on the line
    # of the invocation that linked it (PR 61's first review), among the
    # lines the build checked here appended, after line MARK (times_mark;
    # an earlier build's link in the same report does not count, #748).
    own_link_checked "$name" "$times" "$mark" "$(basename "$p")"
    if ctl "$cc" --check-image="$p" > "$b/check-records-$(basename "$p").log" 2>&1; then
      pass "$name: $(basename "$p") passes the linked-image check from its unit records"
    else rc=$?; fail "$name: $(basename "$p") fails the linked-image check from its unit records: $(log_reasons "$b/check-records-$(basename "$p").log" '' "$(published "$b/check-records-$(basename "$p").log")") (the step's exit status $rc)"; fi
  done
  # Each source as --c-unit, after the level the build compiled it at
  # (lv_UNIT, empty when it is unknown: the programs that link the unit
  # are then not checked, and the unknown level is the failure).
  for u in arith seq demo test-mini; do
    if compile_level "$inv" "$u.c"; then printf -v "lv_${u//-/_}" '%s' "$CL_LEVEL"
    else printf -v "lv_${u//-/_}" '%s' ""; fail "$name: the optimisation level of $u.c: $CL_WHY"; fi
  done
  note "$name: the units' optimisation levels: ${lv_arith:-?} ${lv_seq:-?} ${lv_demo:-?} ${lv_test_mini:-?} (arith.c, seq.c, demo.c, test-mini.c)"
  if [ -n "$lv_arith" ] && [ -n "$lv_seq" ] && [ -n "$lv_demo" ]; then
    if ctl "$cc" --check-image="$4" -I"$b" -I"$s" "$lv_arith" --c-unit="$s/arith.c" "$lv_seq" --c-unit="$s/seq.c" \
         "$lv_demo" --c-unit="$s/demo.c" --foreign=putchar:1 > "$b/check-demo.log" 2>&1; then
      pass "$name: demo passes the linked-image check"
    else rc=$?; fail "$name: demo fails the linked-image check: $(log_reasons "$b/check-demo.log" '' "$(published "$b/check-demo.log")") (the step's exit status $rc)"; fi
  fi
  if [ -n "$lv_arith" ] && [ -n "$lv_seq" ] && [ -n "$lv_test_mini" ]; then
    if ctl "$cc" --check-image="$5" -I"$b" -I"$s" "$lv_arith" --c-unit="$s/arith.c" "$lv_seq" --c-unit="$s/seq.c" \
         "$lv_test_mini" --c-unit="$s/test-mini.c" > "$b/check-test.log" 2>&1; then
      pass "$name: test-mini passes the linked-image check"
    else rc=$?; fail "$name: test-mini fails the linked-image check: $(log_reasons "$b/check-test.log" '' "$(published "$b/check-test.log")") (the step's exit status $rc)"; fi
  fi
}

# same_header NAME LEAN GCC
same_header() {
  if [ -f "$2" ] && cmp -s "$2" "$3"; then pass "$1: config.h is gcc's (both probes answered as gcc's)"
  else fail "$1: config.h differs from gcc's: $(diff "$2" "$3" 2>&1 | head -4 | tr '\n' ' ')"; fi
}

# decisive_autoconf LOG: the part of config.log that records the check
# whose failure stopped configure.
decisive_autoconf() {
  awk '/^configure:[0-9]+: checking /{buf=""} {buf=buf $0 "\n"} /^configure:[0-9]+: error:/{printf "%s", buf; exit}' "$1"
}

# without_predef FILE: a Make dependency file as normalised logical lines
# (continuations joined, words separated by one space, empty lines
# dropped), without GCC's implicit <stdc-predef.h> and its -MP rule:
# lean-cc writes the dependency file of compiled C from the files the
# frontend's preprocessor read, which do not include it (issue #540;
# docs/DRIVER.md, *Dependency files*), and these sources include no
# system header. Line continuations are joined, so a difference in
# wrapping that removing it makes does not count. A space in a name is
# Make's `\ `, kept in its word.
without_predef() {
  [ -r "$1" ] || return 1
  awk 'function emit(line,   n, w, i, out) {
         gsub(/\\ /, "\001", line); gsub(/\\\t/, "\002", line)
         n = split(line, w, /[ \t]+/); out = ""
         for (i = 1; i <= n; i++) if (w[i] != "" && w[i] !~ /(^|\/)stdc-predef\.h:?$/) {
           gsub(/\001/, "\\ ", w[i]); gsub(/\002/, "\\\t", w[i]); out = out (out == "" ? "" : " ") w[i] }
         if (out != "") print out
       }
       { if (sub(/\\$/, "")) { acc = acc $0 " "; next }; emit(acc $0); acc = "" }
       END { if (acc != "") emit(acc) }' "$1"
}

# ninja_records FILE: the log of `ninja -t deps` as one line per record,
# sorted (the order of the log is the order of the build): the record's
# header (`TARGET: #deps N, deps mtime M (VALID)`) without its counts,
# taken from the right, then each path byte for byte after a tab (Ninja
# indents each by four spaces), but GCC's implicit <stdc-predef.h>
# (`without_predef`).
ninja_records() {
  [ -r "$1" ] || return 1
  awk '/: #deps [0-9]+, deps mtime -?[0-9]+ \([A-Z]+\)$/ {
         if (l != "") print l
         l = $0; m = match(l, / #deps [0-9]+, deps mtime -?[0-9]+ \([A-Z]+\)$/)
         l = substr(l, 1, m - 1) " " substr(l, m + RLENGTH - length($NF)); next }
       /^    / { q = substr($0, 5); if (q !~ /(^|\/)stdc-predef\.h$/) l = l "\t" q }
       END { if (l != "") print l }' "$1" | LC_ALL=C sort
}

# The normalisers themselves: a <stdc-predef.h> under a directory with a
# space (CPATH, say), in Make's syntax and in Ninja's log, is dropped
# whole, and other names with spaces are kept as they are.
wp_t=$out/wp-selftest
if mkdir "$wp_t" \
   && printf 'x.o: x.c /some\\ dir/stdc-predef.h \\\n  a\\ b.h mini.h /t\\\tdir/stdc-predef.h t\\\tc.h\n/some\\ dir/stdc-predef.h:\n' > "$wp_t/mk" \
   && printf 'x #deps 1, deps mtime 2 (VALID).o: #deps 5, deps mtime -1 (VALID)\n    x.c\n    /some dir/stdc-predef.h\n    a  b.h\n    stdc-predef.h \n    i #deps 2/h.h\n\n' > "$wp_t/nj"; then
  if mk=$(without_predef "$wp_t/mk") && nj=$(ninja_records "$wp_t/nj") && [ "$mk" = "$(printf 'x.o: x.c a\\ b.h mini.h t\\\tc.h')" ] && [ "$nj" = "$(printf 'x #deps 1, deps mtime 2 (VALID).o: (VALID)\tx.c\ta  b.h\tstdc-predef.h \ti #deps 2/h.h')" ]; then
    pass "without_predef, ninja_records: an implicit header under a directory with a space is dropped whole, other names kept"
  else fail "without_predef, ninja_records: $mk / $(printf '%s' "$nj" | tr '\t' '|')"; fi
else fail "without_predef, ninja_records: the fixtures could not be written in $wp_t"; fi

version_ge() { [ "$(printf '%s\n%s\n' "$2" "$1" | sort -V | head -1)" = "$2" ]; }

# ---------------------------------------------------------------- Autoconf
acver=$(autoconf --version 2>/dev/null | head -1 | awk '{print $NF}')
if skipped autoconf; then skip autoconf "autoconf: skipped (BUILD_SYSTEMS_SKIP)"
elif ! command -v autoreconf > /dev/null || ! command -v automake > /dev/null || ! command -v make > /dev/null; then skip autoconf "autoconf: autoconf, automake or make not installed"
elif ! version_ge "$acver" 2.70; then skip autoconf "autoconf: autoconf $acver is older than 2.70 (its test program 'int main ()' is outside the slice)"
else
  d="$out/autoconf"; setup autoconf
  if ! (cd "$d/src" && autoreconf -fi > "$d/autoreconf.log" 2>&1); then fail "autoconf: autoreconf: $(tail -3 "$d/autoreconf.log")"
  else
    mkdir -p "$d/gcc" "$d/native" "$d/lean"
    if (PATH=$origpath; cd "$d/gcc" && ../src/configure CC=gcc > configure.log 2>&1 && make -j$jobs check > check.log 2>&1); then
      pass "autoconf: the control (gcc) configures, builds and passes make check"
    else fail "autoconf: the control (gcc) fails: $(tail -3 "$d/gcc/"*.log | tr '\n' ' ')"; fi
    # The native configuration must succeed (its check "whether we are
    # cross compiling" compiles and runs a program with string literals,
    # in the slice since the string-literal expressions PR). If it fails,
    # the failure is reported and the rest is checked on a cross build.
    ldir=$d/lean
    new_invocations "$d" inv-native; inv_native=$LEANCC_INVOCATIONS
    if (cd "$d/native" && timeout 1200 ../src/configure CC="$lcc" LDFLAGS="$imgld --time-report=$d/lean-link-times.jsonl" > configure.log 2>&1); then
      pass "autoconf: lean-cc configures natively"; ldir=$d/native
    else
      decisive_autoconf "$d/native/config.log" > "$d/native/decisive.log"
      fail "autoconf: native configure fails: $(head -5 "$d/native/decisive.log" | tr '\n' ' ')"
      configure_ok "autoconf: native configure" "$inv_native"
      new_invocations "$d" inv-configure
      (cd "$d/lean" && timeout 1200 ../src/configure --build=x86_64-unknown-linux-gnu --host=x86_64-pc-linux-gnu \
         CC="$lcc" LDFLAGS="$imgld --time-report=$d/lean-link-times.jsonl" > configure.log 2>&1) \
        && pass "autoconf: lean-cc configures (as a cross build)" || fail "autoconf: lean-cc configure fails: $(tail -3 "$d/lean/configure.log")"
    fi
    configure_ok "autoconf: configure" "$LEANCC_INVOCATIONS"; inv_cfg=$LEANCC_INVOCATIONS
    objects_by_lean "autoconf: configure" "$ldir" 0 "$inv_native" "$inv_cfg"
    probe_reached_linker "autoconf: configure" "$LEANCC_INVOCATIONS" mini_no_such_function
    grep -q "^CC='$lcc'" "$ldir/config.log" && pass "autoconf: CC is lean-cc (through the recording wrapper)" || fail "autoconf: CC is not lean-cc in config.log"
    grep -q "dependency style of .*\.\.\. gcc3" "$ldir/configure.log" \
      && pass "autoconf: Automake uses gcc3 dependency tracking (-MT -MD -MP -MF) with lean-cc" || fail "autoconf: Automake's dependency style is not gcc3"
    same_header autoconf "$ldir/config.h" "$d/gcc/config.h"
    new_invocations "$d" inv-build; inv_build=$LEANCC_INVOCATIONS
    if (cd "$ldir" && timeout 1800 make -j$jobs check > check.log 2>&1); then
      grep -q "^# PASS: *1$" "$ldir/check.log" && grep -q "^# FAIL: *0$" "$ldir/check.log" \
        && pass "autoconf: lean-cc builds the project and make check passes (1 test)" || fail "autoconf: make check summary: $(grep '^# ' "$ldir/check.log" | tr '\n' ' ')"
    else fail "autoconf: make check with lean-cc fails: $(grep -E 'lean-cc|FAIL|Error' "$ldir/check.log" | head -3)"; fi
    build_ok "autoconf: the build" "$inv_build"
    objects_by_lean autoconf "$ldir" 4 "$inv_native" "$inv_cfg" "$inv_build"
    demo_output autoconf "$ldir/demo" "$d/demo.out"
    ok=1; for f in arith seq demo test-mini; do
      if lpo=$(without_predef "$ldir/.deps/$f.Po") && gpo=$(without_predef "$d/gcc/.deps/$f.Po") \
         && [ -n "$lpo" ] && [ "$lpo" = "$gpo" ] && ! grep -q stdc-predef "$ldir/.deps/$f.Po"; then :; else ok=0; fi
    done
    [ "$ok" -eq 1 ] && pass "autoconf: the dependency files (.deps/*.Po) are gcc's, without its implicit <stdc-predef.h>" || fail "autoconf: the dependency files differ from gcc's"
    grep -q "mini.h" "$ldir/.deps/arith.Po" || fail "autoconf: .deps/arith.Po does not list mini.h"
    sleep 1; touch "$d/src/mini.h" "$d/stamp"
    new_invocations "$d" inv-rebuild; tmark=$(times_mark "$d/lean-link-times.jsonl") || fail "autoconf: the time report could not be read for its line count before the rebuild"
    # make check, so that the check program (check_PROGRAMS) is rebuilt
    # too, before its image is checked (PR 50's third review).
    (cd "$ldir" && timeout 1800 make check > rebuild.log 2>&1) || fail "autoconf: make check after mini.h changed: $(tail -3 "$ldir/rebuild.log")"
    rebuilt_after autoconf "$ldir" "$d/stamp" 4
    build_ok "autoconf: the rebuild" "$LEANCC_INVOCATIONS"
    objects_by_lean "autoconf: the rebuild" "$ldir" 4 "$inv_native" "$inv_cfg" "$LEANCC_INVOCATIONS"
    tool_logs_ok autoconf "$d/native" "$d/lean"
    image_checks autoconf "$ldir" "$d/src" "$ldir/demo" "$ldir/test-mini" "$d/lean-link-times.jsonl" "$tmark" "$LEANCC_INVOCATIONS"
  fi
fi

# ------------------------------------------------------------------- CMake
cmver=$(cmake --version 2>/dev/null | head -1 | awk '{print $NF}')
if skipped cmake; then skip cmake "cmake: skipped (BUILD_SYSTEMS_SKIP)"
elif ! command -v cmake > /dev/null || ! command -v make > /dev/null; then skip cmake "cmake: cmake or make not installed"
elif ! version_ge "$cmver" 3.16; then skip cmake "cmake: $cmver is older than 3.16"
else
  d="$out/cmake"; setup cmake
  if (PATH=$origpath; cd "$d" && CC=gcc cmake "${cmgen[@]}" -S src -B gcc > gcc-configure.log 2>&1 && cmake --build gcc -j $jobs > gcc-build.log 2>&1 \
        && cd ./gcc && ctest > ctest.log 2>&1); then
    pass "cmake: the control (gcc) configures, builds and passes ctest"
  else fail "cmake: the control (gcc) fails: $(tail -3 "$d/gcc-configure.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
  new_invocations "$d" inv-configure
  if (cd "$d" && CC="$lcc" LDFLAGS="$imgld --time-report=$d/lean-link-times.jsonl" timeout 1200 cmake "${cmgen[@]}" -S src -B lean > lean-configure.log 2>&1); then
    pass "cmake: lean-cc configures"
    grep -q "C compiler identification is unknown" "$d/lean-configure.log" \
      && note "cmake: the compiler identification is unknown (CMakeCCompilerId.c is outside the slice), so CMake passes no compiler-specific flags (no -MD dependency files)"
  else fail "cmake: lean-cc configure fails: $(tail -3 "$d/lean-configure.log")"; fi
  configure_ok "cmake: configure" "$LEANCC_INVOCATIONS"; inv_cfg=$LEANCC_INVOCATIONS
  objects_by_lean "cmake: configure" "$d/lean" 0 "$inv_cfg"
  probe_reached_linker "cmake: configure" "$LEANCC_INVOCATIONS" mini_no_such_function
  grep -q "^CMAKE_C_COMPILER:[A-Z]*=$lcc$" "$d/lean/CMakeCache.txt" && pass "cmake: CMAKE_C_COMPILER is lean-cc (through the recording wrapper)" || fail "cmake: CMAKE_C_COMPILER is not lean-cc"
  same_header cmake "$d/lean/config.h" "$d/gcc/config.h"
  new_invocations "$d" inv-build; inv_build=$LEANCC_INVOCATIONS; tmark=$(times_mark "$d/lean-link-times.jsonl") || fail "cmake: the time report could not be read for its line count before the build"
  if (cd "$d" && timeout 1800 cmake --build lean -j $jobs > lean-build.log 2>&1); then
    crc=0; (cd "$d/lean" && timeout 600 ctest > ctest.log 2>&1) || crc=$?
    if [ "$crc" -eq 0 ] && grep -qE "100% tests passed(, 0 tests failed)? out of 1$" "$d/lean/ctest.log"; then
      pass "cmake: lean-cc builds the project and ctest passes (1 test)"
    elif [ "$crc" -eq 0 ]; then fail "cmake: ctest with lean-cc exited 0 but its summary is not the one expected, \"100% tests passed, 0 tests failed out of 1\" (exactly one test, passing): $(log_reasons "$d/lean/ctest.log" '' "cmake/lean/ctest.log under the published logs (OUTDIR/logs.*)")"
    else fail "cmake: ctest with lean-cc fails: $(log_reasons "$d/lean/ctest.log" '' "cmake/lean/ctest.log under the published logs (OUTDIR/logs.*)") (the step's exit status $crc$([ "$crc" -eq 124 ] && echo ': its timeout'))"; fi
  else fail "cmake: the build with lean-cc fails: $(grep -E 'lean-cc|Error' "$d/lean-build.log" | head -3)"; fi
  build_ok "cmake: the build" "$inv_build"
  objects_by_lean cmake "$d/lean" 4 "$inv_cfg" "$inv_build"
  tool_logs_ok cmake "$d/lean" "$d/lean-configure.log" "$d/lean-build.log"
  demo_output cmake "$d/lean/demo" "$d/demo.out"
  image_checks cmake "$d/lean" "$d/src" "$d/lean/demo" "$d/lean/test-mini" "$d/lean-link-times.jsonl" "$tmark" "$inv_build"
fi

# ------------------------------------------------------------------- Meson
if skipped meson; then skip meson "meson: skipped (BUILD_SYSTEMS_SKIP)"
elif ! command -v meson > /dev/null || ! command -v ninja > /dev/null; then skip meson "meson: meson or ninja not installed"
else
  d="$out/meson"; setup meson
  if (PATH=$origpath; cd "$d" && CC=gcc meson setup src gcc > gcc-setup.log 2>&1 && meson compile -C gcc > gcc-build.log 2>&1 \
        && meson test -C gcc > gcc-test.log 2>&1); then
    pass "meson: the control (gcc) configures, builds and passes meson test"
  else fail "meson: the control (gcc) fails: $(tail -3 "$d/gcc-setup.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
  # The defaults: Meson's debug build passes -g, which lean-cc accepts
  # (D1b3a, the exit criterion), and b_staticpic's -fPIC. Judged per
  # invocation.
  new_invocations "$d" inv-default-setup
  if (cd "$d" && CC="$lcc" LDFLAGS="$imgld" timeout 1200 meson setup src default > default-setup.log 2>&1); then
    configure_ok "meson: setup with the defaults" "$LEANCC_INVOCATIONS"; inv_dcfg=$LEANCC_INVOCATIONS
    objects_by_lean "meson: setup with the defaults" "$d/default" 0 "$inv_dcfg"
    new_invocations "$d" inv-default-build
    (cd "$d" && timeout 1800 ninja -C default -k 0 > default-build.log 2>&1); brc=$?
    # Provenance in this build too, whatever its outcome (PR 50's third
    # review): all four objects on success.
    objects_by_lean "meson: the default build" "$d/default" $(( brc == 0 ? 4 : 0 )) "$inv_dcfg" "$LEANCC_INVOCATIONS"
    if [ "$brc" -eq 0 ]; then
      pass "meson: lean-cc builds with Meson's defaults (-g, b_staticpic's -fPIC)"; build_ok "meson: the default build" "$LEANCC_INVOCATIONS"
      # Every recorded compile of a C source (-c with a .c operand) has
      # -g; there are at least four (the four objects); and each object's unit
      # record names the debug setting (field 12, level 2 at DWARF 5:
      # g2:5): the note says each was compiled at level 2, DWARF 5.
      if gdbg=$(python3 -I - "$LEANCC_INVOCATIONS" "$d/default" <<'PY'
import glob, os, sys
skip = {"-o", "-MF", "-MT", "-MQ", "-include", "-I", "-isystem", "-iquote", "-x", "-Xassembler", "-Xlinker"}
n = 0
for a in sorted(glob.glob(os.path.join(sys.argv[1], "inv.*.args"))):
    rc = open(a[:-len(".args")] + ".rc").read().strip() if os.path.exists(a[:-len(".args")] + ".rc") else ""
    args = open(a, "rb").read().split(b"\0")
    if args and args[-1] == b"": args = args[:-1]
    if rc != "0" or b"-c" not in args: continue
    srcs = [x for i, x in enumerate(args) if x.endswith(b".c") and not (i > 0 and args[i - 1].decode() in skip)]
    if not srcs: continue
    n += 1
    assert b"-g" in args, (a, args)
objs = []
for root, _, fs in os.walk(sys.argv[2]):
    objs += [os.path.join(root, f) for f in fs if f.endswith(".o")]
assert len(objs) >= 4 and n >= 4, (n, objs)
for o in objs:
    b = open(o, "rb").read()
    i = b.index(b"vcc-unit-10\0")
    fs = b[i:].split(b"\0")
    assert fs[13] == b"g2:5", (o, fs[13])
print(n)
PY
      ); then pass "meson: each of the default build's $gdbg C compiles has -g, and each object's unit record names level 2 at DWARF 5 (g2:5)"
      else fail "meson: the default build's compiles do not all have -g, or an object's record has no debug setting"; fi
      if (cd "$d" && timeout 600 meson test -C default > default-test.log 2>&1) && grep -qE "^Ok: +1 *$" "$d/default-test.log" && grep -qE "^Fail: +0 *$" "$d/default-test.log"; then
        pass "meson: meson test passes on the default (-g) build (1 test)"
      else fail "meson: meson test on the default build: $(tail -5 "$d/default-test.log" | tr '\n' ' ')"; fi
    else
      fail "meson: the build with Meson's defaults fails (-g is accepted since D1b3a): $(grep -E 'lean-cc|FAILED' "$d/default-build.log" | head -3 | tr '\n' ' ')"
    fi
  else fail "meson: lean-cc setup with the defaults fails: $(tail -3 "$d/default-setup.log")"; fi
  new_invocations "$d" inv-setup
  if (cd "$d" && CC="$lcc" LDFLAGS="$imgld --time-report=$d/lean-link-times.jsonl" timeout 1200 meson setup -Ddebug=false src lean > lean-setup.log 2>&1); then
    pass "meson: lean-cc configures (-Ddebug=false; b_staticpic's -fPIC kept)"
  else fail "meson: lean-cc setup fails: $(tail -3 "$d/lean-setup.log")"; fi
  configure_ok "meson: setup" "$LEANCC_INVOCATIONS"; inv_cfg=$LEANCC_INVOCATIONS
  objects_by_lean "meson: setup" "$d/lean" 0 "$inv_cfg"
  probe_reached_linker "meson: setup" "$LEANCC_INVOCATIONS" mini_no_such_function
  grep -q "C compiler for the host machine: $lcc (gcc " "$d/lean-setup.log" \
    && pass "meson: Meson identifies lean-cc as a GCC-compatible compiler" || fail "meson: Meson does not identify lean-cc as GCC-compatible"
  same_header meson "$d/lean/config.h" "$d/gcc/config.h"
  new_invocations "$d" inv-build; inv_build=$LEANCC_INVOCATIONS
  if (cd "$d" && timeout 1800 meson compile -C lean > lean-build.log 2>&1); then
    if (cd "$d" && timeout 600 meson test -C lean > lean-test.log 2>&1) && grep -qE "^Ok: +1 *$" "$d/lean-test.log" && grep -qE "^Fail: +0 *$" "$d/lean-test.log"; then
      pass "meson: lean-cc builds the project and meson test passes (1 test)"
    else fail "meson: meson test with lean-cc: $(tail -5 "$d/lean-test.log" | tr '\n' ' ')"; fi
  else fail "meson: the build with lean-cc fails: $(grep -E 'lean-cc|FAILED' "$d/lean-build.log" | head -3)"; fi
  build_ok "meson: the build" "$inv_build"
  # b_staticpic's -fPIC reached the static library's compiles (arith.c,
  # seq.c), which succeeded (milestone 6's PIC compile side, PIC PR 6a):
  # each library object's unit record names PIC level 2 (its code-model
  # word, the tenth field, pic2).
  pic_c=0 pic_bad=
  for u in arith seq; do
    o=$(find "$d/lean" -name "$u.c.o" -print -quit)
    w=$([ -n "$o" ] && python3 -I - "$o" <<'PY'
import sys
b = open(sys.argv[1], "rb").read()
print(b[b.index(b"vcc-unit-10\x00"):].split(b"\x00")[9].decode())
PY
)
    if [ "$w" = pic2 ]; then pic_c=$((pic_c + 1)); else pic_bad="$pic_bad $u.c.o:${w:-unread}"; fi
  done
  [ "$pic_c" = 2 ] && pass "meson: b_staticpic's -fPIC reached both library objects (arith.c, seq.c: their records' code model is pic2)" \
    || fail "meson: the library objects not compiled at PIC level 2:$pic_bad"
  objects_by_lean meson "$d/lean" 4 "$inv_cfg" "$inv_build"
  demo_output meson "$d/lean/demo" "$d/demo.out"
  # Ninja's deps log (read from the -MD -MQ -MF files): the same headers
  # for every object as gcc's, but gcc's implicit <stdc-predef.h>
  # (`ninja_records`: one line per object, sorted).
  nd_ok=1
  (cd "$d/lean" && ninja -t deps) > "$d/lean-deps0.txt" && ninja_records "$d/lean-deps0.txt" > "$d/lean-deps.txt" || nd_ok=0
  (cd "$d/gcc" && ninja -t deps) > "$d/gcc-deps0.txt" && ninja_records "$d/gcc-deps0.txt" > "$d/gcc-deps.txt" || nd_ok=0
  if [ $nd_ok = 1 ] && [ -s "$d/lean-deps.txt" ] && cmp -s "$d/lean-deps.txt" "$d/gcc-deps.txt" && grep -q "mini.h" "$d/lean-deps.txt" \
     && ! grep -q stdc-predef "$d/lean-deps0.txt"; then
    pass "meson: Ninja's dependency log is gcc's, without its implicit <stdc-predef.h>"
  else fail "meson: Ninja's dependency log differs from gcc's: $(diff "$d/lean-deps.txt" "$d/gcc-deps.txt" | head -3 | tr '\n' ' ')"; fi
  sleep 1; touch "$d/src/mini.h" "$d/stamp"
  new_invocations "$d" inv-rebuild; tmark=$(times_mark "$d/lean-link-times.jsonl") || fail "meson: the time report could not be read for its line count before the rebuild"
  (cd "$d/lean" && timeout 1800 ninja > rebuild.log 2>&1) || fail "meson: ninja after mini.h changed: $(tail -3 "$d/lean/rebuild.log")"
  rebuilt_after meson "$d/lean" "$d/stamp" 4
  build_ok "meson: the rebuild" "$LEANCC_INVOCATIONS"
  objects_by_lean "meson: the rebuild" "$d/lean" 4 "$inv_cfg" "$LEANCC_INVOCATIONS"
  tool_logs_ok meson "$d/default" "$d/lean" "$d/default-setup.log" "$d/default-build.log" "$d/lean-setup.log" "$d/lean-build.log" "$d/lean-test.log"
  image_checks meson "$d/lean" "$d/src" "$d/lean/demo" "$d/lean/test-mini" "$d/lean-link-times.jsonl" "$tmark" "$LEANCC_INVOCATIONS"
fi

# --------------------------------------------------- Pinned real projects
cache=${BENCH_CACHE:-"$root/.cache/bench"}
# real NAME DIR TOOL...: when the record is not skipped, is cached and
# the TOOLs are installed (skip otherwise; a failure if required), a
# private snapshot of the cached record ($out/real/NAME/snapshot), then
# verified against the checked-in manifest, and its tree copied to
# $out/real/NAME/src. Every copy a build uses is made from the verified
# snapshot (SNAP, the tree), never from the cache (PR 50's third review).
# The copies follow symbolic links (cp -RL), and the snapshot must have
# none, so nothing is read or written through a link (the fourth review).
# Returns 1 when the project is not to be built.
real() {
  local name=$1 dir=$2 t; shift 2
  if skipped "$name"; then skip "$name" "$name: skipped (BUILD_SYSTEMS_SKIP)"; return 1; fi
  for t in "$@"; do command -v "$t" > /dev/null || { skip "$name" "$name: $t not installed"; return 1; }; done
  if ! [ -d "$cache/$name/unpacked/$dir" ]; then
    skip "$name" "$name: not fetched (bench/fetch.sh $name)"; return 1; fi
  mkdir -p "$out/real/$name/snapshot"
  if ! cp -RL "$cache/$name" "$out/real/$name/snapshot/$name"; then
    fail "$name: the cached record could not be copied"; return 1; fi
  if ! verify_record "$name" "$out/real/$name/snapshot" > "$out/fetch-$name.log" 2>&1; then
    fail "$name: the cached record does not verify against tests/MANIFEST: $(tail -2 "$out/fetch-$name.log")"; return 1; fi
  no_links "$name: the snapshot" "$out/real/$name/snapshot" || return 1
  SNAP="$out/real/$name/snapshot/$name/unpacked/$dir"
  if ! cp -RL "$SNAP" "$out/real/$name/src"; then
    fail "$name: the verified tree could not be copied"; return 1; fi
}

# expat (Autoconf + Libtool): its configure requires a C99 compiler.
if real expat expat-2.6.4 make; then
  d="$out/real/expat"; mkdir -p "$d/gcc" "$d/lean"
  # Each build gets its own copy of the verified tree, and maintainer
  # mode is off, so that neither regenerates the pinned configure (with
  # the host's Autoconf) for the other (PR 50's second review); the
  # copies' configure is checked after the builds.
  mv "$d/src" "$d/src-gcc" && cp -RL "$SNAP" "$d/src" || fail "expat: the copies of the tree"
  cfg=(--disable-shared --disable-maintainer-mode --without-docbook --without-examples --without-tests)
  if (PATH=$origpath; cd "$d/gcc" && timeout 1800 ../src-gcc/configure "${cfg[@]}" CC=gcc > configure.log 2>&1 && timeout 1800 make -C lib -j$jobs > build.log 2>&1); then
    pass "expat: the control (gcc) configures and builds the library"
  else fail "expat: the control (gcc) fails: $(tail -3 "$d/gcc/configure.log" "$d/gcc/build.log" 2>/dev/null | tr '\n' ' ')"; fi
  new_invocations "$d" inv-configure
  (cd "$d/lean" && timeout 1800 ../src/configure "${cfg[@]}" --build=x86_64-unknown-linux-gnu --host=x86_64-pc-linux-gnu \
     CC="$lcc" > configure.log 2>&1); crc=$?
  configure_ok "expat: configure" "$LEANCC_INVOCATIONS"; inv_cfg=$LEANCC_INVOCATIONS
  objects_by_lean "expat: configure" "$d/lean" 0 "$inv_cfg"
  if [ "$crc" -eq 0 ]; then
    new_invocations "$d" inv-build
    (cd "$d/lean" && timeout 1800 make -C lib -k -j$jobs > build.log 2>&1); brc=$?
    if [ "$brc" -eq 0 ]; then pass "expat: lean-cc builds expat's library (now in the slice: add its tests)"; build_ok "expat: the build" "$LEANCC_INVOCATIONS"
    else clean_failure "expat: the build" "$LEANCC_INVOCATIONS" "$brc"; fi
    objects_by_lean expat "$d/lean" $(( brc == 0 ? 1 : 0 )) "$inv_cfg" "$LEANCC_INVOCATIONS"
  elif [ "$crc" -eq 124 ] || [ "$crc" -gt 128 ]; then fail "expat: configure was stopped (exit status $crc)"
  else
    # The check that decided it: AC_PROG_CC's C99 probe, run long before
    # the error.
    awk '/^configure:[0-9]+: checking /{p = /option to enable C99 features/} p' "$d/lean/config.log" > "$d/lean/decisive.log"
    # The rejections need their diagnostics (PR 50's third review): each
    # recorded invocation is a clean rejection (configure_ok above), and
    # the decisive check's log shows the errors with their ids.
    ids=$(grep -oE ': error: .*\[[a-z0-9]+\.[a-z0-9.-]+\]$' "$d/lean/decisive.log" | grep -oE '\[[a-z0-9.-]+\]$' | sort | uniq -c | awk '{printf " %s(%s)", $2, $1}')
    if grep -q "Expat requires a C99 compiler" "$d/lean/configure.log" && grep -q "option to enable C99 features... unsupported" "$d/lean/configure.log" \
       && grep -qE "lean-cc: conftest\.c: (outside the slice|rejected by lean-c-frontend)" "$d/lean/decisive.log" && [ -n "$ids" ]; then
      pass "expat: configure stops at \"Expat requires a C99 compiler\": Autoconf's C99 test program is rejected"
      note "expat: the C99 test program's errors:$ids"
    else fail "expat: configure fails, not on a rejection of its C99 test program: $(tail -2 "$d/lean/configure.log" | tr '\n' ' ')"; fi
  fi
  pinned_unchanged "expat: the gcc build" "$d/src-gcc/configure" expat-2.6.4/configure
  pinned_unchanged "expat: the lean-cc build" "$d/src/configure" expat-2.6.4/configure
  tool_logs_ok expat "$d/lean"
fi

# zlib (CMake): configures; its sources are outside the slice.
if real zlib zlib-1.3.1 cmake make; then
  d="$out/real/zlib"
  # CMake renames zconf.h in the source tree: a copy for each build.
  cp -RL "$d/src" "$d/src-lean"
  if (PATH=$origpath; cd "$d" && CC=gcc timeout 1800 cmake "${cmgen[@]}" -S src -B gcc > gcc-configure.log 2>&1 && timeout 1800 cmake --build gcc -j $jobs > gcc-build.log 2>&1 \
        && cd ./gcc && timeout 600 ctest > ctest.log 2>&1); then
    pass "zlib: the control (gcc) configures, builds and passes ctest"
  else fail "zlib: the control (gcc) fails: $(tail -3 "$d/gcc-configure.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
  new_invocations "$d" inv-configure
  if (cd "$d" && CC="$lcc" timeout 1800 cmake "${cmgen[@]}" -S src-lean -B lean > lean-configure.log 2>&1); then
    pass "zlib: lean-cc configures"
    configure_ok "zlib: configure" "$LEANCC_INVOCATIONS"; inv_cfg=$LEANCC_INVOCATIONS
    objects_by_lean "zlib: configure" "$d/lean" 0 "$inv_cfg"
    new_invocations "$d" inv-build
    (cd "$d" && timeout 1800 cmake --build lean -j $jobs -- -k > lean-build.log 2>&1); brc=$?
    if [ "$brc" -eq 0 ]; then pass "zlib: lean-cc builds zlib (now in the slice: run its ctest)"; build_ok "zlib: the build" "$LEANCC_INVOCATIONS"
    else clean_failure "zlib: the build" "$LEANCC_INVOCATIONS" "$brc"; fi
    objects_by_lean zlib "$d/lean" $(( brc == 0 ? 1 : 0 )) "$inv_cfg" "$LEANCC_INVOCATIONS"
    tool_logs_ok zlib "$d/lean" "$d/lean-configure.log" "$d/lean-build.log"
  else fail "zlib: lean-cc configure fails: $(tail -3 "$d/lean-configure.log")"; fi
fi

# inih (Meson): a static library; its build asks for hidden visibility.
if real inih inih-r58 meson ninja; then
  d="$out/real/inih"
  mopts=(-Ddefault_library=static -Dwith_INIReader=false)
  if (PATH=$origpath; cd "$d" && CC=gcc timeout 1800 meson setup "${mopts[@]}" src gcc > gcc-setup.log 2>&1 && timeout 1800 ninja -C gcc > gcc-build.log 2>&1); then
    pass "inih: the control (gcc) configures and builds"
  else fail "inih: the control (gcc) fails: $(tail -3 "$d/gcc-setup.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
  new_invocations "$d" inv-setup
  if (cd "$d" && CC="$lcc" timeout 1800 meson setup "${mopts[@]}" -Ddebug=false src lean > lean-setup.log 2>&1); then
    pass "inih: lean-cc configures"
    configure_ok "inih: setup" "$LEANCC_INVOCATIONS"; inv_cfg=$LEANCC_INVOCATIONS
    objects_by_lean "inih: setup" "$d/lean" 0 "$inv_cfg"
    new_invocations "$d" inv-build
    (cd "$d" && timeout 1800 ninja -C lean -k 0 > lean-build.log 2>&1); brc=$?
    if [ "$brc" -eq 0 ]; then pass "inih: lean-cc builds inih (now supported: add its tests)"; build_ok "inih: the build" "$LEANCC_INVOCATIONS"
    else clean_failure "inih: the build" "$LEANCC_INVOCATIONS" "$brc"; fi
    objects_by_lean inih "$d/lean" $(( brc == 0 ? 1 : 0 )) "$inv_cfg" "$LEANCC_INVOCATIONS"
    tool_logs_ok inih "$d/lean" "$d/lean-setup.log" "$d/lean-build.log"
    # What its source waits for (its -fvisibility=hidden is honoured, #245).
    new_invocations "$d" inv-syntax
    timeout 600 "$lcc" -fsyntax-only -I"$d/src" "$d/src/ini.c" > "$d/syntax.log" 2>&1; src=$?
    # Its record is judged on success too (PR 50's third review).
    if [ "$src" -eq 0 ]; then pass "inih: ini.c is in the slice"; build_ok "inih: ini.c under -fsyntax-only" "$LEANCC_INVOCATIONS"
    else clean_failure "inih: ini.c under -fsyntax-only" "$LEANCC_INVOCATIONS" "$src"; fi
  else fail "inih: lean-cc setup fails: $(tail -3 "$d/lean-setup.log")"; fi
fi

finish_results build-systems-run "$outdir"
