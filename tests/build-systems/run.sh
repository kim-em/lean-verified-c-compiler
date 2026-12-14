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
#        .deps, Ninja's deps log) is gcc's, and touching the header
#        rebuilds the objects that include it;
#      - both linked programs pass the linked-image check
#        (`lean-cc --check-image --c-unit`), since a build system links
#        objects in an invocation that compiles no C, which the driver
#        does not check itself (docs/DRIVER.md).
#    Where a tool's defaults need a setting the slice or the verified
#    backend does not have yet, the default configuration is tried first
#    and must fail as an expected rejection (below); then the project is
#    configured with the documented workaround:
#      - Autoconf >= 2.70: the check "whether we are cross compiling"
#        runs a program with `FILE *` (a pointer to a structure, outside the
#        slice until the structs slice). Workaround: configure as a cross
#        build (--build/--host), which skips that one run.
#      - Meson: its defaults compile static libraries with -fPIC
#        (b_staticpic, milestone 6) and debug builds with -g (debug
#        information, milestone 11), which the verified backend refuses.
#        Workaround: -Db_staticpic=false -Ddebug=false.
#    Autoconf 2.69 is skipped: its test program `int main ()` has no
#    prototype, outside the slice (tests/driver/probes.sh covers it).
#
# 2. The pinned real projects (tests/MANIFEST, kind tool: expat, Autoconf;
#    zlib, CMake; inih, Meson), when their cache is present (bench/fetch.sh
#    NAME; verified here with --verify-only). Each is configured and built
#    with gcc as the control, then with lean-cc, whose build must either
#    succeed, or fail cleanly: every lean-cc error must be a slice
#    rejection with its reasons ([slice1.*], ...) or the refusal of a
#    named option with its reason, never anything else (an internal
#    error, a crash). The reasons are summarised, so the log says which
#    slice each project waits for. These run upstream's build scripts,
#    which is what they are fetched for (bench/fetch.sh itself never
#    executes fetched files).
#
# Usage: tests/build-systems/run.sh LEAN-CC OUTDIR
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cc=$1; out=$2
case $cc in /*) ;; *) cc="$PWD/$cc" ;; esac
case $out in /*) ;; *) out="$PWD/$out" ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }
skip() { echo "SKIP $1"; }
note() { echo "# $1"; }
jobs=4
# The link flags of an executable the linked-image check reads
# (CheckImage.dynLinkFlags): non-PIE, eagerly bound, relocations kept.
imgld="-no-pie -Wl,-z,now -Wl,--emit-relocs"

# setup SYS: the project's sources in $out/SYS/src.
setup() {
  mkdir -p "$out/$1/src"
  cp "$here/common/"*.c "$here/common/"*.h "$out/$1/src/" && cp -R "$here/$1/." "$out/$1/src/"
}

# lean_objects DIR CONTROL-DIR NAME: every object under DIR is lean-cc's
# (no GCC .comment), and the control's objects all have one.
lean_objects() {
  local d=$1 g=$2 name=$3 o n=0 bad=0 list=""
  while IFS= read -r o; do
    n=$((n+1)); list="$list ${o#"$d"/}"
    if readelf -p .comment "$o" 2>/dev/null | grep -q "GCC:"; then bad=1; fail "$name: $o was not compiled by lean-cc (it has a GCC .comment)"; fi
  done < <(find "$d" -name '*.o' -type f | sort)
  local gn=0 gbad=0
  while IFS= read -r o; do
    gn=$((gn+1)); readelf -p .comment "$o" 2>/dev/null | grep -q "GCC:" || gbad=1
  done < <(find "$g" -name '*.o' -type f | sort)
  if [ "$n" -ne 4 ] || [ "$gn" -ne 4 ] || [ "$gbad" -ne 0 ]; then
    fail "$name: expected 4 objects in each build, with GCC .comments in the control's (lean-cc: $n, gcc: $gn)"
  elif [ "$bad" -eq 0 ]; then
    pass "$name: the 4 objects are lean-cc's:$list"
  fi
}

# image_checks NAME BUILD-DIR SRC-DIR DEMO TEST: both programs pass the
# linked-image check, with the frontend options they were compiled with.
image_checks() {
  local name=$1 b=$2 s=$3
  if "$cc" --check-image="$4" -I"$b" -I"$s" --c-unit="$s/arith.c" --c-unit="$s/seq.c" --c-unit="$s/demo.c" \
       --foreign=putchar:1 > "$b/check-demo.log" 2>&1; then
    pass "$name: demo passes the linked-image check"
  else fail "$name: demo fails the linked-image check: $(head -3 "$b/check-demo.log")"; fi
  if "$cc" --check-image="$5" -I"$b" -I"$s" --c-unit="$s/arith.c" --c-unit="$s/seq.c" --c-unit="$s/test-mini.c" \
       > "$b/check-test.log" 2>&1; then
    pass "$name: test-mini passes the linked-image check"
  else fail "$name: test-mini fails the linked-image check: $(head -3 "$b/check-test.log")"; fi
}

# demo_output NAME EXE
demo_output() {
  if "$2" > "$out/demo.out" 2>&1 && cmp -s "$out/demo.out" "$here/common/demo.expected"; then
    pass "$1: demo prints the expected text"
  else fail "$1: demo output differs: $(head -3 "$out/demo.out")"; fi
}

# same_header NAME LEAN GCC
same_header() {
  if [ -f "$2" ] && cmp -s "$2" "$3"; then pass "$1: config.h is gcc's (both probes answered as gcc's)"
  else fail "$1: config.h differs from gcc's: $(diff "$2" "$3" 2>&1 | head -4 | tr '\n' ' ')"; fi
}

# clean_failure NAME LOG: every lean-cc error in LOG is a slice rejection
# (`lean-cc: FILE: outside the first slice (N reasons above)`, with
# reasons carrying an intake id, and -fsyntax-only's count of rejected
# inputs), a rejection by lean-c-frontend (`lean-cc: FILE: rejected by
# lean-c-frontend`, after the frontend's diagnostics with their ids, such
# as `[unsupported.vla]`), or the refusal of a named option, with its
# reason; at least one. The reasons are summarised.
clean_failure() {
  local name=$1 log=$2 other units feunits refused ids feids
  other=$(grep -E '^lean-cc: ' "$log" | grep -vE "^lean-cc: note: |^lean-cc: [^ ]+: outside the first slice \([0-9]+ reasons? above\)$|^lean-cc: [^ ]+: rejected by lean-c-frontend$|^lean-cc: [0-9]+ of [0-9]+ C inputs? rejected$|^lean-cc: '[^']+' is not supported[: ]|^lean-cc: unsupported option '[^']+' \(" | sort -u)
  units=$(grep -cE "^lean-cc: [^ ]+: outside the first slice \(" "$log")
  feunits=$(grep -cE "^lean-cc: [^ ]+: rejected by lean-c-frontend$" "$log")
  refused=$(grep -oE "^lean-cc: '[^']+' is not supported|^lean-cc: unsupported option '[^']+'" "$log" \
    | sed -e "s/^lean-cc: unsupported option '//" -e "s/^lean-cc: '//" -e "s/'.*//" | sort -u | tr '\n' ' ')
  summary() { sort | uniq -c | sort -rn | awk '{printf "%s%s(%s)", (NR>1?" ":""), $2, $1}'; }
  ids=$(grep -oE '\[(slice1|bounds1|names1|typed1|scoped1)\.[a-z0-9.-]*\]' "$log" | summary)
  feids=$(grep -E ': error: .*\[[a-z0-9]+\.[a-z0-9.-]+\]$' "$log" | grep -oE '\[[a-z0-9]+\.[a-z0-9.-]+\]$' \
    | grep -vE '^\[(slice1|bounds1|names1|typed1|scoped1)\.' | summary)
  if [ -n "$other" ]; then fail "$name: lean-cc failed otherwise than by a slice or frontend rejection or a refused option: $(head -3 <<< "$other" | tr '\n' ' ')"
  elif [ "$units" -eq 0 ] && [ "$feunits" -eq 0 ] && [ -z "$refused" ]; then fail "$name: the build failed with no lean-cc diagnostic"
  elif [ "$units" -gt 0 ] && [ -z "$ids" ]; then fail "$name: slice rejections without their reasons"
  elif [ "$feunits" -gt 0 ] && [ -z "$feids" ]; then fail "$name: frontend rejections without their diagnostics"
  else
    pass "$name: fails cleanly ($units units outside the slice, $feunits rejected by lean-c-frontend${refused:+; options refused: $refused})"
    [ -z "$ids" ] || note "$name: the slice's reasons: $ids"
    [ -z "$feids" ] || note "$name: lean-c-frontend's errors: $feids"
  fi
}

# decisive_autoconf LOG: the part of config.log that records the check
# whose failure stopped configure.
decisive_autoconf() {
  awk '/^configure:[0-9]+: checking /{buf=""} {buf=buf $0 "\n"} /^configure:[0-9]+: error:/{printf "%s", buf; exit}' "$1"
}

version_ge() { [ "$(printf '%s\n%s\n' "$2" "$1" | sort -V | head -1)" = "$2" ]; }

# ---------------------------------------------------------------- Autoconf
acver=$(autoconf --version 2>/dev/null | head -1 | awk '{print $NF}')
if ! command -v autoreconf > /dev/null || ! command -v automake > /dev/null; then skip "autoconf: autoconf or automake not installed"
elif ! version_ge "$acver" 2.70; then skip "autoconf: autoconf $acver is older than 2.70 (its test program 'int main ()' is outside the slice)"
else
  d="$out/autoconf"; setup autoconf
  if ! (cd "$d/src" && autoreconf -fi > "$d/autoreconf.log" 2>&1); then fail "autoconf: autoreconf: $(tail -3 "$d/autoreconf.log")"
  else
    mkdir -p "$d/gcc" "$d/native" "$d/lean"
    if (cd "$d/gcc" && ../src/configure CC=gcc > configure.log 2>&1 && make -j$jobs check > check.log 2>&1); then
      pass "autoconf: the control (gcc) configures, builds and passes make check"
    else fail "autoconf: the control (gcc) fails: $(tail -3 "$d/gcc/"*.log | tr '\n' ' ')"; fi
    # The native configuration: it succeeds, or stops at the cross
    # compilation check on its FILE * program.
    ldir=$d/lean
    if (cd "$d/native" && timeout 1200 ../src/configure CC="$cc" LDFLAGS="$imgld" > configure.log 2>&1); then
      pass "autoconf: lean-cc configures natively"; ldir=$d/native
    else
      decisive_autoconf "$d/native/config.log" > "$d/native/decisive.log"
      if grep -q "checking whether we are cross compiling" "$d/native/decisive.log" \
         && grep -qE "lean-cc: conftest\.c: outside the first slice" "$d/native/decisive.log" \
         && grep -q "pointer to a structure or union type" "$d/native/decisive.log"; then
        pass "autoconf: native configure stops at the cross-compilation check, an expected rejection (its FILE * program, [slice1.type])"
      else fail "autoconf: native configure fails, not on the cross-compilation check's slice rejection: $(head -5 "$d/native/decisive.log" | tr '\n' ' ')"; fi
      (cd "$d/lean" && timeout 1200 ../src/configure --build=x86_64-unknown-linux-gnu --host=x86_64-pc-linux-gnu \
         CC="$cc" LDFLAGS="$imgld" > configure.log 2>&1) \
        && pass "autoconf: lean-cc configures (as a cross build)" || fail "autoconf: lean-cc configure fails: $(tail -3 "$d/lean/configure.log")"
    fi
    grep -q "^CC='$cc'" "$ldir/config.log" && pass "autoconf: CC is lean-cc" || fail "autoconf: CC is not lean-cc in config.log"
    grep -q "dependency style of .*\.\.\. gcc3" "$ldir/configure.log" \
      && pass "autoconf: Automake uses gcc3 dependency tracking (-MT -MD -MP -MF) with lean-cc" || fail "autoconf: Automake's dependency style is not gcc3"
    same_header autoconf "$ldir/config.h" "$d/gcc/config.h"
    if (cd "$ldir" && timeout 1800 make -j$jobs check > check.log 2>&1); then
      grep -q "^# PASS: *1$" "$ldir/check.log" && grep -q "^# FAIL: *0$" "$ldir/check.log" \
        && pass "autoconf: lean-cc builds the project and make check passes (1 test)" || fail "autoconf: make check summary: $(grep '^# ' "$ldir/check.log" | tr '\n' ' ')"
    else fail "autoconf: make check with lean-cc fails: $(grep -E 'lean-cc|FAIL|Error' "$ldir/check.log" | head -3)"; fi
    lean_objects "$ldir" "$d/gcc" autoconf
    demo_output autoconf "$ldir/demo"
    ok=1; for f in arith seq demo test-mini; do cmp -s "$ldir/.deps/$f.Po" "$d/gcc/.deps/$f.Po" || ok=0; done
    [ "$ok" -eq 1 ] && pass "autoconf: the dependency files (.deps/*.Po) are gcc's" || fail "autoconf: the dependency files differ from gcc's"
    grep -q "mini.h" "$ldir/.deps/arith.Po" || fail "autoconf: .deps/arith.Po does not list mini.h"
    sleep 1; touch "$d/src/mini.h" "$d/stamp"
    if (cd "$ldir" && make > rebuild.log 2>&1) && [ "$ldir/arith.o" -nt "$d/stamp" ] && [ "$ldir/seq.o" -nt "$d/stamp" ]; then
      pass "autoconf: touching mini.h rebuilds the objects that include it"
    else fail "autoconf: the objects were not rebuilt after mini.h changed"; fi
    image_checks autoconf "$ldir" "$d/src" "$ldir/demo" "$ldir/test-mini"
  fi
fi

# ------------------------------------------------------------------- CMake
cmver=$(cmake --version 2>/dev/null | head -1 | awk '{print $NF}')
if ! command -v cmake > /dev/null; then skip "cmake: not installed"
elif ! version_ge "$cmver" 3.16; then skip "cmake: $cmver is older than 3.16"
else
  d="$out/cmake"; setup cmake
  if (cd "$d" && CC=gcc cmake -S src -B gcc > gcc-configure.log 2>&1 && cmake --build gcc -j $jobs > gcc-build.log 2>&1 \
        && cd gcc && ctest > ctest.log 2>&1); then
    pass "cmake: the control (gcc) configures, builds and passes ctest"
  else fail "cmake: the control (gcc) fails: $(tail -3 "$d/gcc-configure.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
  if (cd "$d" && CC="$cc" LDFLAGS="$imgld" timeout 1200 cmake -S src -B lean > lean-configure.log 2>&1); then
    pass "cmake: lean-cc configures"
    grep -q "C compiler identification is unknown" "$d/lean-configure.log" \
      && note "cmake: the compiler identification is unknown (CMakeCCompilerId.c is outside the slice), so CMake passes no compiler-specific flags (no -MD dependency files)"
  else fail "cmake: lean-cc configure fails: $(tail -3 "$d/lean-configure.log")"; fi
  grep -q "^CMAKE_C_COMPILER:[A-Z]*=$cc$" "$d/lean/CMakeCache.txt" && pass "cmake: CMAKE_C_COMPILER is lean-cc" || fail "cmake: CMAKE_C_COMPILER is not lean-cc"
  same_header cmake "$d/lean/config.h" "$d/gcc/config.h"
  if (cd "$d" && timeout 1800 cmake --build lean -j $jobs > lean-build.log 2>&1); then
    if (cd "$d/lean" && ctest > ctest.log 2>&1) && grep -q "100% tests passed, 0 tests failed out of 1" "$d/lean/ctest.log"; then
      pass "cmake: lean-cc builds the project and ctest passes (1 test)"
    else fail "cmake: ctest with lean-cc: $(tail -3 "$d/lean/ctest.log")"; fi
  else fail "cmake: the build with lean-cc fails: $(grep -E 'lean-cc|Error' "$d/lean-build.log" | head -3)"; fi
  lean_objects "$d/lean" "$d/gcc" cmake
  demo_output cmake "$d/lean/demo"
  image_checks cmake "$d/lean" "$d/src" "$d/lean/demo" "$d/lean/test-mini"
fi

# ------------------------------------------------------------------- Meson
if ! command -v meson > /dev/null || ! command -v ninja > /dev/null; then skip "meson: meson or ninja not installed"
else
  d="$out/meson"; setup meson
  if (cd "$d" && CC=gcc meson setup src gcc > gcc-setup.log 2>&1 && meson compile -C gcc > gcc-build.log 2>&1 \
        && meson test -C gcc > gcc-test.log 2>&1); then
    pass "meson: the control (gcc) configures, builds and passes meson test"
  else fail "meson: the control (gcc) fails: $(tail -3 "$d/gcc-setup.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
  # The defaults: -fPIC for static libraries and -g are refused, or the
  # build works.
  if (cd "$d" && CC="$cc" LDFLAGS="$imgld" timeout 1200 meson setup src default > default-setup.log 2>&1); then
    if (cd "$d" && timeout 1800 ninja -C default -k 0 > default-build.log 2>&1); then
      pass "meson: lean-cc builds with Meson's defaults"
    else
      bad=$(grep -E '^lean-cc: ' "$d/default-build.log" | grep -vE "^lean-cc: note: |^lean-cc: '-fPIC' is not supported: position-independent code|^lean-cc: '-g' is not supported: the verified backend" | head -3)
      if [ -z "$bad" ] && grep -q "^lean-cc: '-fPIC' is not supported" "$d/default-build.log" && grep -q "^lean-cc: '-g' is not supported" "$d/default-build.log"; then
        pass "meson: with Meson's defaults the build fails cleanly: -fPIC (b_staticpic, milestone 6) and -g (debug information) are refused"
      else fail "meson: with Meson's defaults the build fails otherwise: $bad"; fi
    fi
  else fail "meson: lean-cc setup with the defaults fails: $(tail -3 "$d/default-setup.log")"; fi
  if (cd "$d" && CC="$cc" LDFLAGS="$imgld" timeout 1200 meson setup -Db_staticpic=false -Ddebug=false src lean > lean-setup.log 2>&1); then
    pass "meson: lean-cc configures (-Db_staticpic=false -Ddebug=false)"
  else fail "meson: lean-cc setup fails: $(tail -3 "$d/lean-setup.log")"; fi
  grep -q "C compiler for the host machine: $cc (gcc " "$d/lean-setup.log" \
    && pass "meson: Meson identifies lean-cc as a GCC-compatible compiler" || fail "meson: Meson does not identify lean-cc as GCC-compatible"
  same_header meson "$d/lean/config.h" "$d/gcc/config.h"
  if (cd "$d" && timeout 1800 meson compile -C lean > lean-build.log 2>&1); then
    if (cd "$d" && meson test -C lean > lean-test.log 2>&1) && grep -qE "^Ok: +1 *$" "$d/lean-test.log" && grep -qE "^Fail: +0 *$" "$d/lean-test.log"; then
      pass "meson: lean-cc builds the project and meson test passes (1 test)"
    else fail "meson: meson test with lean-cc: $(tail -5 "$d/lean-test.log" | tr '\n' ' ')"; fi
  else fail "meson: the build with lean-cc fails: $(grep -E 'lean-cc|FAILED' "$d/lean-build.log" | head -3)"; fi
  lean_objects "$d/lean" "$d/gcc" meson
  demo_output meson "$d/lean/demo"
  # Ninja's deps log (read from the -MD -MQ -MF files): the same headers
  # for every object as gcc's.
  # One line per object (its block of the log), sorted: the order of the
  # log is the order of the build.
  ninja_deps() { (cd "$1" && ninja -t deps) | sed 's/, deps mtime [0-9]*//' \
    | awk '/^[^ ]/{if (l != "") print l; l=$0; next} NF{l=l " " $1} END{if (l != "") print l}' | sort; }
  ninja_deps "$d/lean" > "$d/lean-deps.txt"
  ninja_deps "$d/gcc" > "$d/gcc-deps.txt"
  if [ -s "$d/lean-deps.txt" ] && cmp -s "$d/lean-deps.txt" "$d/gcc-deps.txt" && grep -q "mini.h" "$d/lean-deps.txt"; then
    pass "meson: Ninja's dependency log is gcc's"
  else fail "meson: Ninja's dependency log differs from gcc's: $(diff "$d/lean-deps.txt" "$d/gcc-deps.txt" | head -3 | tr '\n' ' ')"; fi
  sleep 1; touch "$d/src/mini.h" "$d/stamp"
  if (cd "$d/lean" && ninja > rebuild.log 2>&1) && [ "$d/lean/libmini.a.p/arith.c.o" -nt "$d/stamp" ] && [ "$d/lean/libmini.a.p/seq.c.o" -nt "$d/stamp" ]; then
    pass "meson: touching mini.h rebuilds the objects that include it"
  else fail "meson: no rebuild after mini.h changed"; fi
  image_checks meson "$d/lean" "$d/src" "$d/lean/demo" "$d/lean/test-mini"
fi

# --------------------------------------------------- Pinned real projects
cache=${BENCH_CACHE:-"$root/.cache/bench"}
# real NAME DIR: the unpacked tree of a record, verified, copied to
# $out/real/NAME/src; fails (returns 1) when the cache is absent.
real() {
  local name=$1 dir=$2
  if ! [ -d "$cache/$name/unpacked/$dir" ]; then
    skip "$name: not fetched (bench/fetch.sh $name)"; return 1; fi
  if ! "$root/bench/fetch.sh" --verify-only --kind=tool "$name" > "$out/fetch-$name.log" 2>&1; then
    fail "$name: the cached record does not verify: $(tail -2 "$out/fetch-$name.log")"; return 1; fi
  mkdir -p "$out/real/$name"
  cp -R "$cache/$name/unpacked/$dir" "$out/real/$name/src"
}

# expat (Autoconf + Libtool): its configure requires a C99 compiler.
if real expat expat-2.6.4; then
  if command -v make > /dev/null; then
    d="$out/real/expat"; mkdir -p "$d/gcc" "$d/lean"
    cfg=(--disable-shared --without-docbook --without-examples --without-tests)
    if (cd "$d/gcc" && timeout 1800 ../src/configure "${cfg[@]}" CC=gcc > configure.log 2>&1 && timeout 1800 make -C lib -j$jobs > build.log 2>&1); then
      pass "expat: the control (gcc) configures and builds the library"
    else fail "expat: the control (gcc) fails: $(tail -3 "$d/gcc/configure.log" "$d/gcc/build.log" 2>/dev/null | tr '\n' ' ')"; fi
    if (cd "$d/lean" && timeout 1800 ../src/configure "${cfg[@]}" --build=x86_64-unknown-linux-gnu --host=x86_64-pc-linux-gnu \
          CC="$cc" > configure.log 2>&1); then
      if (cd "$d/lean" && timeout 1800 make -C lib -k -j$jobs > build.log 2>&1); then pass "expat: lean-cc builds expat's library (now in the slice: add its tests)"
      else clean_failure "expat: the build" "$d/lean/build.log"; fi
    else
      # The check that decided it: AC_PROG_CC's C99 probe, run long before
      # the error.
      awk '/^configure:[0-9]+: checking /{p = /option to enable C99 features/} p' "$d/lean/config.log" > "$d/lean/decisive.log"
      if grep -q "Expat requires a C99 compiler" "$d/lean/configure.log" && grep -q "option to enable C99 features... unsupported" "$d/lean/configure.log" \
         && grep -qE "lean-cc: conftest\.c: (outside the first slice|rejected by lean-c-frontend)" "$d/lean/decisive.log"; then
        clean_failure "expat: configure (\"Expat requires a C99 compiler\": Autoconf's C99 test program)" "$d/lean/decisive.log"
      else fail "expat: configure fails, not on a rejection of its C99 test program: $(tail -2 "$d/lean/configure.log" | tr '\n' ' ')"; fi
    fi
  else skip "expat: make not installed"; fi
fi

# zlib (CMake): configures; its sources are outside the slice.
if real zlib zlib-1.3.1; then
  if command -v cmake > /dev/null; then
    d="$out/real/zlib"
    # CMake renames zconf.h in the source tree: a copy for each build.
    cp -R "$d/src" "$d/src-lean"
    if (cd "$d" && CC=gcc timeout 1800 cmake -S src -B gcc > gcc-configure.log 2>&1 && timeout 1800 cmake --build gcc -j $jobs > gcc-build.log 2>&1 \
          && cd gcc && ctest > ctest.log 2>&1); then
      pass "zlib: the control (gcc) configures, builds and passes ctest"
    else fail "zlib: the control (gcc) fails: $(tail -3 "$d/gcc-configure.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
    if (cd "$d" && CC="$cc" timeout 1800 cmake -S src-lean -B lean > lean-configure.log 2>&1); then
      pass "zlib: lean-cc configures"
      if (cd "$d" && timeout 1800 cmake --build lean -j $jobs -- -k > lean-build.log 2>&1); then
        pass "zlib: lean-cc builds zlib (now in the slice: run its ctest)"
      else clean_failure "zlib: the build" "$d/lean-build.log"; fi
    else fail "zlib: lean-cc configure fails: $(tail -3 "$d/lean-configure.log")"; fi
  else skip "zlib: cmake not installed"; fi
fi

# inih (Meson): a static library; its build asks for hidden visibility.
if real inih inih-r58; then
  if command -v meson > /dev/null && command -v ninja > /dev/null; then
    d="$out/real/inih"
    mopts=(-Ddefault_library=static -Dwith_INIReader=false)
    if (cd "$d" && CC=gcc timeout 1800 meson setup "${mopts[@]}" src gcc > gcc-setup.log 2>&1 && timeout 1800 ninja -C gcc > gcc-build.log 2>&1); then
      pass "inih: the control (gcc) configures and builds"
    else fail "inih: the control (gcc) fails: $(tail -3 "$d/gcc-setup.log" "$d/gcc-build.log" 2>/dev/null | tr '\n' ' ')"; fi
    if (cd "$d" && CC="$cc" timeout 1800 meson setup "${mopts[@]}" -Db_staticpic=false -Ddebug=false src lean > lean-setup.log 2>&1); then
      pass "inih: lean-cc configures"
      if (cd "$d" && timeout 1800 ninja -C lean -k 0 > lean-build.log 2>&1); then pass "inih: lean-cc builds inih (now supported: add its tests)"
      else clean_failure "inih: the build" "$d/lean-build.log"; fi
      # What its source waits for, beyond the refused option.
      "$cc" -fsyntax-only -I"$d/src" "$d/src/ini.c" > "$d/syntax.log" 2>&1 \
        && pass "inih: ini.c is in the slice" || clean_failure "inih: ini.c under -fsyntax-only" "$d/syntax.log"
    else fail "inih: lean-cc setup fails: $(tail -3 "$d/lean-setup.log")"; fi
  else skip "inih: meson or ninja not installed"; fi
fi

echo "---"; echo "$passes passed, $fails failed"
[ "$fails" -eq 0 ]
