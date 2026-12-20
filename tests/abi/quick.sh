#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# tests/abi/quick.sh: the quick mode of the ABI interop harness and its
# self-tests (docs/TESTING.md), run by tests/run.sh. Prints one
# PASS/FAIL/SKIP line per test; exits non-zero if any test fails.
#   - the generator is seed-reproducible, stays in the slice (lexically,
#     and under the real slice check whenever lean-cc has it), and always
#     passes arguments on the stack and calls back into the other unit;
#   - empty seed ranges are rejected;
#   - gcc against gcc passes in all four combinations and the delivery path;
#   - each injected ABI fault (tests/difftest/fault_cc.py) is detected,
#     including by the caller's own liveness checks alone, a fault confined
#     to the caller unit's abi_run, an abi_run that makes none of its calls
#     (the trusted runtime's call-sequence check), and a fault only in the
#     delivered program;
#   - the compiler under test ($CC_UNDER_TEST, else lean-cc) passes the
#     quick seed range, and a compiler rejecting a pair, for any reason
#     ([bounds.params] included, since stack parameters), fails.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
here="$root/tests/abi"
out="$root/tests/out/abi-quick"
rm -rf "$out"; mkdir -p "$out"
export TMPDIR=${TMPDIR:-/tmp}
fails=0
# The completion trailer tests/run.sh checks (#649): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "abi: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
results="$out/results.count"; : > "$results"
pass() { printf . >> "$results"; printf 'PASS abi: %s\n' "${1//$'\n'/ }"; }
fail() { printf . >> "$results"; fails=$((fails+1)); printf 'FAIL abi: %s\n' "${1//$'\n'/ }"; }
skip() { printf . >> "$results"; printf 'SKIP abi: %s\n' "${1//$'\n'/ }"; }
py() { python3 -I "$@"; }
abi() { py "$here/abi.py" "$@"; }
SEEDS=${ABI_QUICK_SEEDS:-0:100}
nseeds=$(( ${SEEDS#*:} - ${SEEDS%:*} ))
fcc="python3 -I $root/tests/difftest/fault_cc.py"

cut=${CC_UNDER_TEST:-$root/.lake/build/bin/lean-cc}
probe=$(py "$root/tests/difftest/difftest.py" probe --cc "$cut" 2>&1); prc=$?
py "$root/tests/difftest/difftest.py" probe --cc "$root/.lake/build/bin/lean-cc" > /dev/null 2>&1; lrc=$?
if [ "$lrc" -eq 0 ] || [ "$lrc" -eq 4 ] || [ -n "${SLICE_CHECK:-}" ]; then SL="--slice on"; real_slice=1
else SL="--slice auto"; real_slice=0; fi

# --- The generator.
py "$here/gen_abi.py" --seed 5 --out "$out/g1"; py "$here/gen_abi.py" --seed 5 --out "$out/g2"
py "$here/gen_abi.py" --seed 6 --out "$out/g3"
if diff -r "$out/g1" "$out/g2" >/dev/null && ! diff -r "$out/g1" "$out/g3" >/dev/null; then pass "generator is seed-reproducible"
else fail "generator is not seed-reproducible"; fi
ok=1
for s in $(seq 0 49); do
  py "$here/gen_abi.py" --seed "$s" --out "$out/s$s"
  py "$root/tests/difftest/check_slice.py" "$out/s$s/caller.c" "$out/s$s/callee.c" >> "$out/slice.log" || ok=0
  py -c 'import json,sys; m=json.load(open(sys.argv[1])); sys.exit(0 if m["max_params"] > 6 and m["callbacks"] >= 1 and m["max_callback_params"] > 6 else 1)' \
    "$out/s$s/sites.json" || ok=0
done
[ "$ok" -eq 1 ] && pass "50 generated caller/callee pairs stay in the first slice (lexical check), with stack arguments and callbacks with stack arguments" \
  || fail "generated pairs: $(head -3 "$out/slice.log")"
if [ "$real_slice" -eq 1 ]; then
  if abi slice --seeds 0:200 > "$out/real-slice.log" 2>&1; then pass "200 generated caller/callee pairs pass the real slice check (lean-cc -fsyntax-only)"
  else fail "generated pairs fail the real slice check: $(grep -E '^(FAIL|abi)' "$out/real-slice.log" | head -3)"; fi
else skip "real slice check of generated pairs (lean-cc has no frontend yet: lexical check only)"; fi
for r in 2:2 5:2; do
  if abi run --seeds "$r" --cc gcc --out "$out/empty" > "$out/empty.log" 2>&1; then fail "seed range $r accepted"
  elif grep -q "empty seed range" "$out/empty.log"; then pass "empty seed range $r rejected"
  else fail "seed range $r: wrong diagnostic: $(tail -1 "$out/empty.log")"; fi
done

# --- gcc against gcc.
if abi run --seeds "$SEEDS" --cc gcc --out "$out/gcc" $SL > "$out/gcc.log" 2>&1; then pass "gcc vs gcc: $nseeds seeds, all four combinations and the delivery path"
else fail "gcc vs gcc: $(grep -E '^(FAIL|abi: [0-9])' "$out/gcc.log" | head -3)"; fi

# --- The code model (docs/TESTING.md, *Code model*): non-PIE, whatever
#     the host gcc's default. A gcc that defaults to PIE is simulated (a
#     wrapper first on PATH adding -pie -fpie, which later flags override),
#     with a compiler under test that emits non-PIE code (absolute
#     relocations, R_X86_64_32): the harness must link it with -no-pie.
piedir="$out/pie-gcc"; mkdir -p "$piedir"
realgcc=$(command -v gcc)
printf '#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\nexec %s -pie -fpie "$@"\n' "$realgcc" > "$piedir/gcc"
nopie="$piedir/nopie-cc"
printf '#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\nexec gcc "$@" -fno-pie\n' > "$nopie"
chmod +x "$piedir/gcc" "$nopie"
if PATH="$piedir:$PATH" abi run --seeds 0:20 --cc "$nopie" --out "$out/pie" > "$out/pie.log" 2>&1
then pass "a non-PIE compiler under test passes with a PIE-default gcc (links are -no-pie, compiles -fno-pie)"
else fail "non-PIE objects with a PIE-default gcc: $(grep -m1 -E 'R_X86_64|FAIL|failing' "$out/pie.log")"; fi

# --- Injected faults are detected.
if abi run --seeds "$SEEDS" --cc "$fcc --fault=none" --out "$out/none" > "$out/none.log" 2>&1; then pass "fault wrapper without a fault passes"
else fail "fault wrapper without a fault: $(grep -E '^FAIL' "$out/none.log" | head -2)"; fi
nfailing() { py -c 'import json,sys; d=json.load(open(sys.argv[1])); print(d["failed"] if d["invalid"] == 0 else -1)' "$1/summary.json" 2>/dev/null || echo -1; }
for m in clobber-rbx stack-arg-shift misalign-stack; do
  abi run --seeds "$SEEDS" --cc "$fcc --fault=$m" --out "$out/$m" > "$out/$m.log" 2>&1; rc=$?
  n=$(nfailing "$out/$m")
  if [ "$rc" -eq 1 ] && [ "$n" -ge 1 ]; then pass "fault $m detected ($n of $nseeds seeds fail)"
  else fail "fault $m not detected (exit $rc, $n failing seeds)"; fi
done
# The caller's checks of its live values work on their own: with the
# probes of the callees skipped, gcc -O2 keeps those values in callee-saved
# registers, and a callee that clobbers %rbx is caught by the caller.
if abi one --seed 5 --caller "gcc -O2" --callee "$fcc --fault=clobber-rbx" --skip-probes > "$out/live.log" 2>&1; then
  fail "a callee clobbering %rbx passes the caller's liveness checks (gcc -O2 caller)"
elif grep -q "caller value live across the call" "$out/live.log"; then pass "the caller's liveness checks alone catch a callee clobbering %rbx (gcc -O2 caller)"
else fail "callee clobbering %rbx: $(head -3 "$out/live.log")"; fi
# A violation confined to the caller unit's abi_run is caught by the probe
# around abi_run.
if abi one --seed 5 --caller "$fcc --fault=clobber-rbx" --callee "gcc -O2" --skip-probes > "$out/run.log" 2>&1; then
  fail "a caller unit clobbering %rbx in abi_run passes"
elif grep -q "abi_run: callee-saved registers" "$out/run.log"; then pass "a caller unit clobbering %rbx in abi_run is caught by the probe around abi_run"
else fail "caller clobbering %rbx: $(head -3 "$out/run.log")"; fi
# A caller whose abi_run makes none of its calls (it returns 0 at once):
# the probes alone would still pass, the trusted runtime's check of the
# call sequence must not.
if abi one --seed 5 --caller "$fcc --fault=stub-abi_run" --callee "gcc -O2" > "$out/stub.log" 2>&1; then
  fail "an abi_run that makes no calls passes"
elif grep -q "abi_run call sequence, event 0: callee_0 entered" "$out/stub.log"; then pass "an abi_run that makes no calls fails the trusted runtime's call-sequence check"
else fail "an abi_run that makes no calls: $(head -3 "$out/stub.log")"; fi
abi run --seeds "$SEEDS" --cc "$fcc --fault=stub-abi_run" --out "$out/stub" > "$out/stub-run.log" 2>&1; rc=$?
n=$(nfailing "$out/stub")
if [ "$rc" -eq 1 ] && [ "$n" -eq "$nseeds" ]; then pass "fault stub-abi_run detected ($n of $nseeds seeds fail)"
else fail "fault stub-abi_run not detected on every seed (exit $rc, $n failing seeds)"; fi
# A caller that never calls the hand-written abi_clobber (the call becomes
# a copy of its argument, so the result is right): the helper reports its
# own entry, so the call-sequence check fails.
if abi one --seed 5 --caller "$fcc --fault=skip-abi_clobber" --callee "gcc -O2" > "$out/skipclob.log" 2>&1; then
  fail "a caller that skips abi_clobber passes"
elif grep -q "abi_clobber entered (reported by the trusted helper)" "$out/skipclob.log"; then pass "a caller that skips abi_clobber fails the call-sequence check (the helper reports its entry)"
else fail "a caller that skips abi_clobber: $(head -3 "$out/skipclob.log")"; fi
abi run --seeds "$SEEDS" --cc "$fcc --fault=skip-abi_clobber" --out "$out/skipclob" > "$out/skipclob-run.log" 2>&1; rc=$?
n=$(nfailing "$out/skipclob")
if [ "$rc" -eq 1 ] && [ "$n" -eq "$nseeds" ]; then pass "fault skip-abi_clobber detected ($n of $nseeds seeds fail)"
else fail "fault skip-abi_clobber not detected on every seed (exit $rc, $n failing seeds)"; fi
# A call of abi_clobber with a misaligned stack (restored afterwards): the
# helper checks %rsp on entry.
if abi one --seed 5 --caller "$fcc --fault=misalign-abi_clobber" --callee "gcc -O2" > "$out/misclob.log" 2>&1; then
  fail "a misaligned call of abi_clobber passes"
elif grep -q "abi_clobber: stack misaligned on entry" "$out/misclob.log"; then pass "a misaligned call of abi_clobber is caught by the helper's own check"
else fail "a misaligned call of abi_clobber: $(head -3 "$out/misclob.log")"; fi
abi run --seeds "$SEEDS" --cc "$fcc --fault=misalign-abi_clobber" --out "$out/misclob" > "$out/misclob-run.log" 2>&1; rc=$?
n=$(nfailing "$out/misclob")
if [ "$rc" -eq 1 ] && [ "$n" -eq "$nseeds" ]; then pass "fault misalign-abi_clobber detected ($n of $nseeds seeds fail)"
else fail "fault misalign-abi_clobber not detected on every seed (exit $rc, $n failing seeds)"; fi
# ABI_SKIP_PROBES (for `one --skip-probes`) exported in the shell does not
# reach a full run: the standalone probes of the callees still report.
ABI_SKIP_PROBES=1 abi run --seeds 0:5 --cc "$fcc --fault=clobber-rbx" --out "$out/skipenv" > "$out/skipenv.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && py -c 'import json,sys,glob,re
sites = [s for p in glob.glob(sys.argv[1] + "/cases/*/meta.json")
         for c in json.load(open(p))["result"]["combos"].values() for s in c.get("failed_sites", [])]
sys.exit(0 if any(re.search(r"callee_\d+: callee-saved registers and %rsp preserved \(via abi_probe_call\)", s) for s in sites) else 1)' "$out/skipenv"
then pass "an exported ABI_SKIP_PROBES does not remove the probes from a full run"
else fail "an exported ABI_SKIP_PROBES removes the probes from a full run (exit $rc)"; fi
# The delivery path: objects right, the compiler's own link wrong.
abi run --seeds 0:20 --cc "$fcc --fault=clobber-rbx --fault-in=link" --out "$out/deliver" > "$out/deliver.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && [ "$(nfailing "$out/deliver")" -eq 20 ] \
   && py -c 'import json,sys,glob
ms = [json.load(open(p))["result"]["combos"] for p in glob.glob(sys.argv[1] + "/cases/*/meta.json")]
sys.exit(0 if ms and all(not m["delivered-by-cut"]["ok"] and all(v.get("ok") for k, v in m.items() if k != "delivered-by-cut") for m in ms) else 1)' "$out/deliver"
then pass "a fault only in the delivered program fails exactly the delivery path"
else fail "a fault only in the delivered program (exit $rc)"; fi

# --- Rejections: a compiler under test that rejects a pair fails,
#     whatever the reason: [bounds.params] (stack parameters are in the
#     slice since #755), its old spelling [bounds1.params], or another.
mkdir -p "$out/rejcc"
for kind in bounds bounds1 oldsum other; do
  what=slice
  case $kind in
    bounds) id=bounds.params ;;
    bounds1) id=bounds1.params ;;
    oldsum) id=bounds.params; what="first slice" ;;
    *) id=slice.type ;;
  esac
  printf '#!/usr/bin/env bash
for a in "$@"; do case "$a" in *.c) echo "$a:1:1: error: rejected [%s]" >&2; echo "lean-cc: $a: outside the %s (1 reason above)" >&2; exit 1;; esac; done
exec gcc "$@"
' "$id" "$what" > "$out/rejcc/$kind"
  chmod +x "$out/rejcc/$kind"
done
# Exit 1, all three seeds failing with valid gcc-gcc controls (nfailing
# is -1 on any invalid case), and each failing case records the compiler
# under test's rejection, with its reason, for both units: a harness that
# fails before testing the wrapper does not pass.
for kind in bounds other bounds1 oldsum; do
  case $kind in
    bounds|oldsum) id=bounds.params ;;
    bounds1) id=bounds1.params ;;
    *) id=slice.type ;;
  esac
  abi run --seeds 0:3 --cc "$out/rejcc/$kind" --out "$out/rej-$kind" $SL > "$out/rej-$kind.log" 2>&1; rc=$?
  if [ "$rc" -eq 1 ] && [ "$(nfailing "$out/rej-$kind")" -eq 3 ] \
     && py -c 'import json,sys,glob
ms = [json.load(open(p))["result"] for p in glob.glob(sys.argv[1] + "/cases/*/meta.json")]
ok = len(ms) == 3 and all(all("[" + sys.argv[2] + "]" in m.get("compile_failures", {}).get(u + "-cut", "") for u in ("caller", "callee"))
                          and not any(k.endswith("-gcc") for k in m.get("compile_failures", {})) for m in ms)
sys.exit(0 if ok else 1)' "$out/rej-$kind" "$id"
  then pass "a compiler rejecting the pairs ($kind, [$id]) fails on every seed, for that reason"
  else fail "a compiler rejecting the pairs ($kind, [$id]) must fail on every seed for that reason (exit $rc)"; fi
done

# A rejection only on the delivery path (the compiler under test's own
# link of caller.c and callee.c; its -c compiles are gcc's) fails exactly
# that path: the four object combinations pass, delivery fails.
printf '#!/usr/bin/env bash
case " $* " in *" -c "*) exec gcc "$@";; esac
for a in "$@"; do case "$a" in *.c) echo "$a:1:1: error: rejected [bounds.params]" >&2; echo "lean-cc: $a: outside the slice (1 reason above)" >&2; exit 1;; esac; done
exec gcc "$@"
' > "$out/rejcc/deliver"
chmod +x "$out/rejcc/deliver"
abi run --seeds 0:3 --cc "$out/rejcc/deliver" --out "$out/rej-deliver" $SL > "$out/rej-deliver.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && [ "$(nfailing "$out/rej-deliver")" -eq 3 ] \
   && py -c 'import json,sys,glob
ms = [json.load(open(p))["result"]["combos"] for p in glob.glob(sys.argv[1] + "/cases/*/meta.json")]
sys.exit(0 if len(ms) == 3 and all(m["delivered-by-cut"].get("status") == "delivery failure"
                                   and "[bounds.params]" in m["delivered-by-cut"].get("stderr", "")
                                   and sum(1 for k, v in m.items() if k != "delivered-by-cut" and v.get("ok")) == 4 for m in ms) else 1)' "$out/rej-deliver"
then pass "a compiler rejecting the pairs only at its own link ([bounds.params]) fails exactly the delivery path"
else fail "a compiler rejecting the pairs only at its own link must fail exactly the delivery path (exit $rc)"; fi
# The real slice check's verdict has no exemption: a slice checker that
# refuses the generated pairs with [bounds.params] (and passes the
# probes) makes every pair invalid, not in the slice.
if [ "$real_slice" -eq 1 ]; then
  printf '#!/usr/bin/env bash
for a in "$@"; do case "$a" in */caller.c|*/callee.c) echo "$a:1:1: error: rejected [bounds.params]" >&2; echo "lean-cc: $a: outside the slice (1 reason above)" >&2; exit 1;; esac; done
exec %s "$@"
' "${SLICE_CHECK:-$root/.lake/build/bin/lean-cc}" > "$out/rejcc/slice"
  chmod +x "$out/rejcc/slice"
  abi run --seeds 0:2 --cc gcc --slice on --slice-check "$out/rejcc/slice" --out "$out/rej-slice" > "$out/rej-slice.log" 2>&1; rc=$?
  if [ "$rc" -ne 0 ] && py -c 'import json,sys,glob
d = json.load(open(sys.argv[1] + "/summary.json"))
rs = [json.load(open(p))["result"] for p in glob.glob(sys.argv[1] + "/cases/*/meta.json")]
sys.exit(0 if d["invalid"] == 2 and len(rs) == 2 and all("[bounds.params]" in r.get("invalid", "") for r in rs) else 1)' "$out/rej-slice"
  then pass "a slice check refusing the pairs with [bounds.params] makes them invalid (no exemption)"
  else fail "a slice check refusing the pairs with [bounds.params] must make them invalid (exit $rc)"; fi
else skip "the slice check's [bounds.params] verdict (no real slice check)"; fi

# --- The compiler under test.
if [ "$prc" -eq 3 ]; then skip "lean-cc does not compile C yet ($probe)"
elif [ "$prc" -eq 4 ]; then
  skip "lean-cc has the frontend and slice check but no code generation yet (generated pairs checked with the real slice check above)"
elif [ "$prc" -ne 0 ]; then fail "compiler under test cannot compile a trivial program: $probe"
else
  if abi run --seeds "$SEEDS" --cc "$cut" --out "$out/cut" $SL > "$out/cut.log" 2>&1; then
    pass "$cut vs gcc: $nseeds seeds, all four combinations and the delivery path"
  else fail "$cut vs gcc: $(grep -E '^(FAIL|abi: [0-9])' "$out/cut.log" | head -5) (cases in $out/cut/cases)"; fi
fi

# --- Narrow integer arguments and results (tests/abi/narrow/, abi.py
#     narrow): narrow.c, compiled by the compiler under test with the
#     harness's command line and code model, called by gcc directly and
#     through abi_probe_call with garbage above every argument's width,
#     calling dirty.S's results with garbage above their width, and
#     passing narrow arguments to ext.S's callees, which check that each
#     is extended to 32 bits. gcc -O0 must pass. A callee that relies on
#     its caller's extension of narrow arguments (clang -O2, which does)
#     must be caught by an observed mismatch: built, run to completion,
#     and a wrong value at n_wide or n_mix (with --values, which skips the
#     probes indexing with an argument).
no="$out/narrow"; mkdir -p "$no"
abi narrow --cc "gcc -O0" > "$no/gcc.out" 2>&1; rc=$?
if [ "$rc" -eq 0 ]; then pass "narrow integers: gcc -O0 reference"
else fail "narrow integers: gcc -O0 reference (exit $rc): $(head -3 "$no/gcc.out")"; fi
if command -v clang > /dev/null; then
  abi narrow --cc "clang -O2" --values > "$no/clang.out" 2>&1; rc=$?
  if [ "$rc" -eq 1 ] && grep -qE "^FAIL (n_wide|n_mix): narrow arguments with garbage above their width" "$no/clang.out"
  then pass "narrow integers: a callee relying on 32-bit extension of narrow arguments (clang -O2) is caught by a wrong value"
  else fail "narrow integers: clang -O2 control (exit $rc, a mismatch at n_wide or n_mix expected): $(head -3 "$no/clang.out")"; fi
else skip "narrow integers: fault self-test (no clang)"; fi
# The probe itself has no undefined behaviour (PR #53, review 1: its
# _Bool inputs shifted negative values): built with clang's shift and
# undefined-behaviour sanitizers, against narrow.c by gcc -O0, it passes.
# Clang may lack the sanitizer runtime: the test is skipped unless a
# trivial program links and runs with the same flags (PR #53, review 4).
printf 'int main(void) { return 0; }\n' > "$no/san-probe.c"
if command -v clang > /dev/null && clang -O0 -fno-pie -no-pie -fsanitize=shift,undefined -fno-sanitize-recover=all \
     "$no/san-probe.c" -o "$no/san-probe" > /dev/null 2>&1 && "$no/san-probe"; then
  nd="$root/tests/abi/narrow"
  gcc -O0 -fno-pie -c "$nd/narrow.c" -o "$no/san-narrow.o" \
    && clang -O0 -fno-pie -no-pie -w -fsanitize=shift,undefined -fno-sanitize-recover=all "$nd/probe.c" "$no/san-narrow.o" \
         "$nd/dirty.S" "$nd/ext.S" "$root/tests/abi/abi_asm.S" -o "$no/san" 2> "$no/san.err" \
    && "$no/san" > "$no/san.out" 2>&1 && grep -q "^narrow abi ok$" "$no/san.out" \
    && pass "narrow integers: the probe runs clean under the shift and undefined-behaviour sanitizers" \
    || fail "narrow integers: sanitized probe: $(head -3 "$no/san.err" "$no/san.out")"
else skip "narrow integers: sanitized probe (no clang, or no sanitizer runtime)"; fi
if [ "$prc" -ne 0 ]; then skip "narrow integers: compiler under test does not compile C"
else
  abi narrow --cc "$cut" > "$no/cut.out" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then pass "narrow integers: $cut callee and caller with garbage above narrow arguments and results, its narrow arguments extended"
  else fail "narrow integers: $cut (exit $rc): $(head -3 "$no/cut.out")"; fi
  # On a host whose gcc defaults to PIE (the wrapper of the code-model
  # test above), the non-PIE object still links.
  PATH="$piedir:$PATH" abi narrow --cc "$cut" > "$no/cut-pie.out" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then pass "narrow integers: $cut with a PIE-default gcc (links are -no-pie)"
  else fail "narrow integers: $cut with a PIE-default gcc (exit $rc): $(head -3 "$no/cut-pie.out")"; fi
fi
# Varargs calls (issue #687, ABI-MATCH.md 9): caller.c, compiled by the
# compiler under test, calls the GCC-compiled variadic vmix, which reads its
# trailing arguments with va_arg (tests/abi/varargs, `abi.py varargs`).
# Each call's value is compared with the fold of the values it passes,
# and the %al of each call through a shim (all but the direct calls of
# vmix2, vclob and vmix6) must be at most 8 (psABI 3.5.7), and for the
# calls passing floating arguments (17 to 21, #868) at least their
# number. Calls of up to 22 INTEGER operands put the seventh INTEGER one
# and later on the stack (calls 10 to 12, 14, 16 and 20; SSE ones stay in
# %xmm0-%xmm7), and vclob overwrites its
# stack arguments, after which the caller's values (their addresses
# escaped) must be intact. The
# same caller built by gcc -O0 is the reference.
vo="$out/varargs"; mkdir -p "$vo"
abi varargs --cc "gcc -O0" > "$vo/gcc.out" 2>&1; rc=$?
if [ "$rc" -eq 0 ]; then pass "varargs calls: gcc -O0 reference"
else fail "varargs calls: gcc -O0 reference (exit $rc): $(head -3 "$vo/gcc.out")"; fi
if [ "$prc" -ne 0 ]; then skip "varargs calls: compiler under test does not compile C"
else
  abi varargs --cc "$cut" > "$vo/cut.out" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then pass "varargs calls: $cut caller of a GCC variadic callee using va_arg"
  else fail "varargs calls: $cut (exit $rc): $(head -3 "$vo/cut.out")"; fi
fi
# lean-cc's checked link of its caller with the GCC objects, whatever the
# compiler under test: the image check validates the compiled caller's
# call targets (vmix_al, vput_al, vmix2, vclob and vkeep in the objects'
# own .text); the
# shims' jumps into vmix and vput are foreign code, which the executable
# test's values check.
lc="$root/.lake/build/bin/lean-cc"
if [ ! -x "$lc" ]; then skip "varargs calls: lean-cc's checked link (no lean-cc built)"
elif [ "$lrc" -eq 3 ] || [ "$lrc" -eq 4 ]; then skip "varargs calls: lean-cc's checked link (lean-cc does not compile C yet, probe status $lrc)"
elif [ "$lrc" -ne 0 ]; then fail "varargs calls: lean-cc's checked link: lean-cc fails its probe (status $lrc)"
else
  abi varargs --cc "$lc" --link-cc "$lc -fvcc-require-image-check" > "$vo/checked.out" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then pass "varargs calls: lean-cc's checked link of its caller with the GCC callee's objects"
  else fail "varargs calls: lean-cc's checked link (exit $rc): $(head -3 "$vo/checked.out")"; fi
fi
# 22 INTEGER arguments and a double (#692, S3b; tests/abi/s3-22int-double,
# `abi.py s3`): caller.c, compiled by the compiler under test, calls the
# GCC-compiled g22 (sixteen INTEGER arguments on the stack, the double in
# %xmm0), the variadic v (a named double, 22 INTEGER trailing arguments;
# its %al from 1 to 8) and g68 (six INTEGER and eight SSE arguments), its
# own static s22 of g22's type and s30 (22 INTEGER and eight SSE
# arguments), and defines h22 and h68, which GCC code calls. The same caller built by gcc -O0 is the reference.
so="$out/s3"; mkdir -p "$so"
abi s3 --cc "gcc -O0" > "$so/gcc.out" 2>&1; rc=$?
if [ "$rc" -eq 0 ]; then pass "22 INTEGER arguments and a double: gcc -O0 reference"
else fail "22 INTEGER arguments and a double: gcc -O0 reference (exit $rc): $(head -3 "$so/gcc.out")"; fi
if [ "$prc" -ne 0 ]; then skip "22 INTEGER arguments and a double: compiler under test does not compile C"
else
  abi s3 --cc "$cut" > "$so/cut.out" 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then pass "22 INTEGER arguments and a double: $cut caller and callee with GCC code, and a GCC variadic callee"
  else fail "22 INTEGER arguments and a double: $cut (exit $rc): $(head -3 "$so/cut.out")"; fi
fi
echo "abi: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
