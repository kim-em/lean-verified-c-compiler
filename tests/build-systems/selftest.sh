#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# Self-tests of the build-system harness (tests/build-systems/run.sh and
# lib.sh), run by tests/run.sh: the regression tests of PR 50's first
# review. Each feeds a helper, or the harness, an input that must be
# refused or failed: a foreign output directory, a crash beside expected
# rejections, a killed or timed-out invocation, a gcc object in a build
# tree, a demo that hangs, a cache verified against an overriding
# manifest, and required parts that do not run. Fast: no build tool runs.
#
# Usage: tests/build-systems/selftest.sh LEAN-CC OUTDIR
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cc=$1; out=$2
case $cc in /*) ;; *) cc="$PWD/$cc" ;; esac
rm -rf "$out"; mkdir -p "$out"
# The caller's requirements (CI and the nightly job set them) are for
# run.sh's real run, not for these cases, which set their own.
unset BUILD_SYSTEMS_REQUIRE BUILD_SYSTEMS_SKIP
passes=0; fails=0
ok() { passes=$((passes+1)); echo "PASS $1"; }
bad() { fails=$((fails+1)); echo "FAIL $1"; }
# The helpers' own verdicts are recorded, not printed as results.
verdict=""
pass() { verdict="pass: $1"; }
fail() { verdict="fail: $1"; }
note() { :; }
# shellcheck source=tests/build-systems/lib.sh
. "$here/lib.sh"
export LEANCC_REAL=$cc

# expect WANT NAME: the last helper verdict starts with WANT (pass/fail).
expect() {
  case $verdict in "$1:"*) ok "$2" ;; *) bad "$2 (got: ${verdict:-no verdict})" ;; esac
  verdict=""
}

# --- P1: the output directory.
d="$out/foreign"; mkdir -p "$d"; echo keep > "$d/precious"
if prepare_outdir "$d" 2>/dev/null; then bad "prepare_outdir accepts a non-empty directory it did not make"
elif [ -f "$d/precious" ]; then ok "prepare_outdir refuses a non-empty directory it did not make, and deletes nothing"
else bad "prepare_outdir refused, but deleted the directory's contents"; fi
ln -s "$d" "$out/link"
prepare_outdir "$out/link" 2>/dev/null && bad "prepare_outdir accepts a symbolic link" || ok "prepare_outdir refuses a symbolic link"
prepare_outdir "$out/fresh" && [ -f "$out/fresh/$out_marker" ] && ok "prepare_outdir makes a new directory, with its marker" \
  || bad "prepare_outdir: a new directory"
echo old > "$out/fresh/old"
prepare_outdir "$out/fresh" && ! [ -e "$out/fresh/old" ] && [ -f "$out/fresh/$out_marker" ] \
  && ok "prepare_outdir empties a directory it made" || bad "prepare_outdir: its own directory"
"$here/run.sh" "$cc" "$d" > "$out/run-foreign.log" 2>&1; rc=$?
[ "$rc" -eq 2 ] && [ -f "$d/precious" ] && ok "run.sh refuses a foreign OUTDIR (exit 2) and deletes nothing" \
  || bad "run.sh with a foreign OUTDIR: exit $rc, precious $( [ -f "$d/precious" ] && echo kept || echo deleted)"
"$here/run.sh" "$out/no-such-lean-cc" "$out/r0" > "$out/run-nocc.log" 2>&1; rc=$?
[ "$rc" -eq 2 ] && ok "run.sh refuses a LEAN-CC that does not exist (exit 2)" || bad "run.sh with no LEAN-CC: exit $rc"

# --- P2: failures judged per invocation (lean-cc-wrap.sh records them).
# A rejected unit (by the real lean-cc) and a crashing compiler.
printf 'int f(int n) { int s = 0; for (; n > 0; n--) s += n; return s; }\n' > "$out/for.c"
printf '#!/usr/bin/env bash\nkill -SEGV $$\n' > "$out/crash.sh"; chmod +x "$out/crash.sh"
printf '#!/usr/bin/env bash\necho "lean-cc: x.c: internal compiler error in lower: oops (a bug in lean-cc: this error branch is unreachable)" >&2\nexit 1\n' > "$out/ice.sh"
chmod +x "$out/ice.sh"
inv() { new_invocations "$out/$1"; }
inv clean; "$wrap" -c "$out/for.c" -o "$out/for.o" 2>/dev/null
clean_failure "clean" "$out/clean" 2; expect pass "clean_failure: a build whose one failure is a slice rejection is clean"
inv mixed; "$wrap" -c "$out/for.c" -o "$out/for.o" 2>/dev/null
LEANCC_REAL="$out/crash.sh" "$wrap" -c x.c 2>/dev/null
clean_failure "mixed" "$out/mixed" 2; expect fail "clean_failure: a crash (SIGSEGV) beside an expected rejection fails"
grep -q "^139$" "$out"/mixed/inv.*.rc && ok "lean-cc-wrap.sh records a crash's exit status (139)" || bad "lean-cc-wrap.sh: no 139 recorded"
inv killed; "$wrap" -c "$out/for.c" -o "$out/for.o" 2>/dev/null
: > "$out/killed/inv.deadbeef"
clean_failure "killed" "$out/killed" 2; expect fail "clean_failure: an invocation without an exit status (killed) fails"
inv timeout; "$wrap" -c "$out/for.c" -o "$out/for.o" 2>/dev/null
clean_failure "timeout" "$out/timeout" 124; expect fail "clean_failure: a build stopped by its timeout (124) fails"
clean_failure "signal" "$out/timeout" 137; expect fail "clean_failure: a build killed by a signal (137) fails"
inv ice; LEANCC_REAL="$out/ice.sh" "$wrap" -c x.c 2>/dev/null
clean_failure "ice" "$out/ice" 2; expect fail "clean_failure: an internal compiler error fails"
configure_ok "ice" "$out/ice"; expect fail "configure_ok: an internal compiler error during configure fails"
inv norej; LEANCC_REAL=/bin/false "$wrap" -c x.c 2>/dev/null
clean_failure "norej" "$out/norej" 2; expect fail "clean_failure: a failing invocation with no rejection fails"
configure_ok "norej" "$out/norej"; expect pass "configure_ok: a probe that fails for its own reasons is not a failure"
inv crashcfg; LEANCC_REAL="$out/crash.sh" "$wrap" -c x.c 2>/dev/null
configure_ok "crashcfg" "$out/crashcfg"; expect fail "configure_ok: a crash during configure fails"

# --- P2: provenance of the objects in a build tree.
mkdir -p "$out/objs-gcc/.libs" "$out/objs-lean"
printf 'int g(void) { return 1; }\n' > "$out/g.c"
gcc -c "$out/g.c" -o "$out/objs-gcc/.libs/g.o"
"$cc" -c "$out/g.c" -o "$out/objs-lean/g.o"
objects_by_lean "gcc" "$out/objs-gcc"; expect fail "objects_by_lean: a gcc object in the tree (under .libs) fails"
objects_by_lean "lean" "$out/objs-lean"; expect pass "objects_by_lean: lean-cc's objects pass"

# --- P3: a hanging demo fails, within its timeout.
printf '#!/usr/bin/env bash\nsleep 30\n' > "$out/hang.sh"; chmod +x "$out/hang.sh"
DEMO_TIMEOUT=1 demo_output "hang" "$out/hang.sh"
case $verdict in "fail: hang: demo timed out"*) ok "demo_output: a demo that hangs fails after its timeout" ;; *) bad "demo_output: hang: $verdict" ;; esac
verdict=""

# --- P2: the pinned inputs verify against the checked-in manifest only.
mkdir -p "$out/fake/src/zlib-1.3.1" "$out/fakecache"
echo 'int tampered;' > "$out/fake/src/zlib-1.3.1/zlib.h"
tar -C "$out/fake/src" -czf "$out/fake/zlib-1.3.1.tar.gz" zlib-1.3.1
sum=$(sha256sum "$out/fake/zlib-1.3.1.tar.gz" | cut -d' ' -f1)
printf '[zlib]\nkind: tool\nupstream: x\nrevision: x\nlicence: x\nlicence-evidence: x\nredistributed: x\nused-by: x\nfetch: %s zlib-1.3.1.tar.gz https://invalid.example/zlib.tar.gz\nunpack: zlib-1.3.1.tar.gz\n' "$sum" > "$out/fake/MANIFEST"
mkdir -p "$out/fakecache/zlib/unpacked"; cp "$out/fake/zlib-1.3.1.tar.gz" "$out/fakecache/zlib/"
tar -C "$out/fakecache/zlib/unpacked" -xzf "$out/fake/zlib-1.3.1.tar.gz"
if BENCH_CACHE="$out/fakecache" BENCH_MANIFEST="$out/fake/MANIFEST" "$root/bench/fetch.sh" --verify-only --kind=tool zlib > /dev/null 2>&1; then
  if BENCH_CACHE="$out/fakecache" BENCH_MANIFEST="$out/fake/MANIFEST" verify_record zlib > /dev/null 2>&1; then
    bad "verify_record follows BENCH_MANIFEST: a tampered tree verifies"
  else ok "verify_record checks against tests/MANIFEST, not BENCH_MANIFEST (a tampered tree is refused)"; fi
else bad "the overriding manifest's control: fetch.sh does not accept the fake tree"; fi

# --- P2: required parts that do not run are failures.
all="autoconf,cmake,meson,expat,zlib,inih"
BUILD_SYSTEMS_SKIP=$all "$here/run.sh" "$cc" "$out/r1" > "$out/r1.log" 2>&1; rc=$?
[ "$rc" -eq 0 ] && [ "$(grep -c '^SKIP ' "$out/r1.log")" -eq 6 ] && ok "run.sh: parts not run are skips when nothing is required" \
  || bad "run.sh: nothing required: exit $rc, $(grep -c '^SKIP ' "$out/r1.log") skips"
BUILD_SYSTEMS_REQUIRE=toy BUILD_SYSTEMS_SKIP=$all "$here/run.sh" "$cc" "$out/r2" > "$out/r2.log" 2>&1; rc=$?
[ "$rc" -ne 0 ] && [ "$(grep -c '^FAIL .*required' "$out/r2.log")" -eq 3 ] && [ "$(grep -c '^SKIP ' "$out/r2.log")" -eq 3 ] \
  && ok "run.sh: BUILD_SYSTEMS_REQUIRE=toy fails the three toy projects when they do not run" \
  || bad "run.sh: REQUIRE=toy: exit $rc, $(grep -c '^FAIL' "$out/r2.log") failures"
mkdir -p "$out/emptycache"
BUILD_SYSTEMS_REQUIRE=real BUILD_SYSTEMS_SKIP=autoconf,cmake,meson BENCH_CACHE="$out/emptycache" PATH="$PATH" \
  "$here/run.sh" "$cc" "$out/r3" > "$out/r3.log" 2>&1; rc=$?
[ "$rc" -ne 0 ] && [ "$(grep -c '^FAIL .*required' "$out/r3.log")" -eq 3 ] \
  && ok "run.sh: BUILD_SYSTEMS_REQUIRE=real fails the pinned projects when they are not fetched" \
  || bad "run.sh: REQUIRE=real: exit $rc: $(grep '^FAIL\|^SKIP' "$out/r3.log" | head -3 | tr '\n' ' ')"

echo "---"; echo "$passes passed, $fails failed"
[ "$fails" -eq 0 ]
