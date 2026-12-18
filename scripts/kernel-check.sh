#!/usr/bin/env bash
# Independent-kernel check (PLAN.md, *Proofs*, "Independent kernel";
# *Testing*, item 11; docs/design/HYGIENE.md). Exports the full declaration
# closure of the main theorems in scripts/main-theorems.txt and
# scripts/main-proved.txt, and of the driver's equations of
# scripts/main-compiler.txt (`compileProgram_eq`, `emitText_eq`), with the
# toolchain's `leanexport`, reads the export itself to refuse any axiom
# beyond propext, Classical.choice and Quot.sound and to require each main
# theorem and each of the two equations to be a theorem of it, and checks
# the export with
#   - con-leche (`con-leche`) and con-ron (`con-ron`), two independent
#     kernels, which also decline non-standard axioms, with exceptions
#     (an unused `sorryAx` declaration is accepted), so the scan's
#     allowlist is the strict one;
#   - Lean's own kernel (`leanchecker --from-export`, replaying the export
#     into a fresh environment);
# then self-tests that the pipeline rejects a tampered export and a
# non-standard axiom, and notices a theorem missing from the export. All
# the tools ship with the pinned toolchain (docs/TOOLCHAIN.md, *Proof
# checkers*). v4.38.0-rc1 stopped bundling nanoda and lean4lean, which
# this script ran before (lean4#16903, until they catch up with the kernel
# renovation; PLAN.md, *Proofs*, the note under "Independent kernel").
#
# Usage: scripts/kernel-check.sh [--paranoid]
#   --paranoid  also run `leanchecker-paranoid` (about 40 s more)
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
paranoid=0
case "${1-}" in "") ;; --paranoid) paranoid=1 ;; *) echo "usage: scripts/kernel-check.sh [--paranoid]" >&2; exit 2 ;; esac

# Pins (docs/TOOLCHAIN.md). The tools are found in the toolchain's bin/.
export_format="3.2.0"
bin="$(lake env lean --print-prefix)/bin"
# Fail closed: every checker must be there.
tools=(leanexport con-leche con-ron leanchecker); [ $paranoid -eq 1 ] && tools+=(leanchecker-paranoid)
for t in "${tools[@]}"; do
  [ -x "$bin/$t" ] || { echo "kernel-check: $bin/$t missing from the toolchain" >&2; exit 2; }
done
# The export scan and the name check are Python (docs/TOOLCHAIN.md, *Host tools*).
python3 -c 'import sys; sys.exit(sys.version_info < (3, 8))' 2>/dev/null \
  || { echo "kernel-check: python3 (3.8 or later) is needed for the export scan" >&2; exit 2; }
# Worker threads of con-leche and con-ron (con-leche defaults to one per
# hardware thread, too many on a shared machine).
jobs=8

. scripts/main-theorems.sh
[ "${#mt_names[@]}" -gt 0 ] || { echo "kernel-check: scripts/main-theorems.txt lists no theorem" >&2; exit 2; }
# With the proved milestone-3 theorems of scripts/main-proved.txt.
th_names=("${mt_names[@]}"); th_mods=("${mt_mods[@]}")
mt_list=scripts/main-proved.txt mt_stmt=1; . scripts/main-theorems.sh
for m in "${mt_mods[@]}"; do case " ${th_mods[*]} " in *" $m "*) ;; *) th_mods+=("$m") ;; esac; done
# With the driver's equations of scripts/main-compiler.txt (issue #110):
# `driver-eq` and `emit-eq` name them; the `driver` line's module and the
# `exe` line's root are imported (as check-axioms.sh imports them; Codex
# round 7 on PR #206), and the names are resolved in the environment they
# give.
# Each of the four keys it reads (driver, driver-eq, emit-eq, exe) exactly
# once, with a value (Codex round 2 on PR #206). Only the names and modules
# are read here: the manifest's full format, the statement texts
# included, is check-axioms.sh's to check (Codex round 45 on PR #206).
drv_mod= drv_eq= emit_eq= exe_mod= n_drv=0 n_deq=0 n_eeq=0 n_exe=0
while read -r k a b || [ -n "$k" ]; do
  case "$k" in
    exe) exe_mod=$b; n_exe=$((n_exe + 1)) ;;
    driver) drv_mod=$a; n_drv=$((n_drv + 1)) ;;
    driver-eq) drv_eq=$a; n_deq=$((n_deq + 1)) ;;
    emit-eq) emit_eq=$a; n_eeq=$((n_eeq + 1)) ;;
  esac
done < scripts/main-compiler.txt
[ "$n_drv" -eq 1 ] && [ "$n_deq" -eq 1 ] && [ "$n_eeq" -eq 1 ] && [ "$n_exe" -eq 1 ] && [ -n "$drv_mod" ] && [ -n "$drv_eq" ] && [ -n "$emit_eq" ] && [ -n "$exe_mod" ] \
  || { echo "kernel-check: scripts/main-compiler.txt must have exactly one driver, one driver-eq, one emit-eq and one exe line, each with a value" >&2; exit 2; }
drv_names=("$drv_eq" "$emit_eq")
for m in "$drv_mod" "$exe_mod"; do case " ${th_mods[*]} " in *" $m "*) ;; *) th_mods+=("$m") ;; esac; done
mt_names=("${th_names[@]}" "${mt_names[@]}" "${drv_names[@]}"); mt_mods=("${th_mods[@]}")
mt_modules=$(IFS=,; echo "${mt_mods[*]}")
scratch=$(mktemp -d)
probe=VerifiedCC/KernelProbe.lean
cleanup() {
  rm -rf "$scratch"; rm -f "$probe"
  rm -rf .lake/build/lib/lean/VerifiedCC/KernelProbe.* .lake/build/ir/VerifiedCC/KernelProbe.*
}
trap cleanup EXIT
status=0
now() { date +%s; }

# scan_export EXPORT NAMES...: read the export itself. Every axiom in it
# is one of the standard three, and each NAME is a theorem of it (so the
# statement the kernels check is in the export). Prints the declaration
# count and the axioms.
scan_export() {
  python3 -I -X utf8 - "$@" <<'PY'
import json, sys
exp, want = sys.argv[1], sys.argv[2:]
# Names are compared as tuples of typed components ("s", string) or
# ("n", number), never as dotted text, so distinct Lean names that print
# alike cannot stand in for each other; text is for messages only.
# An unquoted component is a Lean identifier, by the pinned toolchain's
# own predicates (Init/Meta/Defs.lean: isIdFirst, isIdRest, isLetterLike,
# isSubScriptAlnum; Char.isAlpha and isAlphanum are ASCII-only). So
# `--probe` (an option to leanexport) is no name, and ℘intro is one.
def letter_like(c):
    v = ord(c)
    return (0x3b1 <= v <= 0x3c9 and v != 0x3bb or 0x391 <= v <= 0x3a9 and v not in (0x3a0, 0x3a3)
            or 0x3ca <= v <= 0x3fb or 0x1f00 <= v <= 0x1ffe or 0x2100 <= v <= 0x214f
            or 0x1d49c <= v <= 0x1d59f or 0xc0 <= v <= 0xff and v not in (0xd7, 0xf7)
            or 0x100 <= v <= 0x17f)
def sub_alnum(c):
    v = ord(c)
    return 0x2080 <= v <= 0x2089 or 0x2090 <= v <= 0x209c or 0x1d62 <= v <= 0x1d6a or v == 0x2c7c
def ascii_alpha(c): return "a" <= c <= "z" or "A" <= c <= "Z"
def id_first(c): return ascii_alpha(c) or c == "_" or letter_like(c)
def id_rest(c): return ascii_alpha(c) or "0" <= c <= "9" or c in "_'!?" or letter_like(c) or sub_alnum(c)
def ident(c):
    return bool(c) and id_first(c[0]) and all(id_rest(ch) for ch in c[1:])
def parse(text):  # a Lean name as written: dot-separated components,
    # each either wholly «quoted» (any text but ») or an identifier (see
    # ident) or all digits, which is numeric. Anything else
    # (spike_«correct», «a»b, a..b, an unclosed «, --probe) is malformed.
    parts, i = [], 0
    while True:
        if text.startswith("«", i):
            j = text.find("»", i + 1)
            if j < 0: sys.exit(f"kernel-check: malformed theorem name {text!r}")
            parts.append(("s", text[i + 1:j])); i = j + 1
        else:
            j = i
            while j < len(text) and text[j] != ".": j += 1
            cur = text[i:j]
            if not (cur.isdigit() and cur.isascii() or ident(cur)): sys.exit(f"kernel-check: malformed theorem name {text!r}")
            parts.append(("n", int(cur)) if cur.isdigit() and cur.isascii() else ("s", cur)); i = j
        if i == len(text): return tuple(parts)
        if text[i] != ".": sys.exit(f"kernel-check: malformed theorem name {text!r}")
        i += 1
def show(n):
    return ".".join(v if k == "s" else str(v) for k, v in n)
allowed = {parse(a) for a in ("propext", "Classical.choice", "Quot.sound")}
if exp == "--names":  # only check that each NAME is a Lean name
    for n in want: parse(n)
    sys.exit(0)
names = {0: ()}
axioms, thms, decls = [], set(), 0
with open(exp) as f:
    for line in f:
        o = json.loads(line)
        if "in" in o:
            if "str" in o: names[o["in"]] = names[o["str"]["pre"]] + (("s", o["str"]["str"]),)
            elif "num" in o: names[o["in"]] = names[o["num"]["pre"]] + (("n", o["num"]["i"]),)
            else: sys.exit(f"kernel-check: unknown name entry: {line[:200]}")
            continue
        if "ie" in o or "il" in o or "meta" in o: continue
        decls += 1
        if "axiom" in o: axioms.append(names[o["axiom"]["name"]])
        if "thm" in o: thms.add(names[o["thm"]["name"]])
bad = sorted(set(axioms) - allowed)
missing = [n for n in want if parse(n) not in thms]
for a in bad: print(f"kernel-check: the export has the non-standard axiom {show(a)}", file=sys.stderr)
for n in missing: print(f"kernel-check: {n} is not a theorem of the export", file=sys.stderr)
if bad or missing: sys.exit(1)
print(f"{decls} declarations; axioms: {', '.join(sorted(map(show, axioms))) or 'none'}")
PY
}
# panicked ERRFILE: ERRFILE has a panic line. Lean's panic message is a
# line "PANIC at DECL MODULE:LINE:COL: …" (Init/Util.lean,
# panicWithPosWithDecl); the C runtime's starts "INTERNAL PANIC". Only
# those lines count, not, say, a Lake warning that quotes a path
# containing "panic" (self-tested).
panic_re='^(INTERNAL PANIC|PANIC at )'
panicked() { grep -qE "$panic_re" "$1"; }
# run_leanexport FILE MODULES NAME...: leanexport into FILE. It can print
# a panic (for one, on a name it cannot parse) and still exit 0, so a
# panic fails the export (when LEAN_ABORT_ON_PANIC is set, it aborts
# instead, which fails it too).
run_leanexport() {
  local f=$1 mods=$2; shift 2
  # shellcheck disable=SC2046
  lake env "$bin/leanexport" $(tr , ' ' <<<"$mods") -- "$@" > "$f" 2> "$f.err" || { cat "$f.err" >&2; return 1; }
  if panicked "$f.err"; then
    echo "kernel-check: leanexport panicked: $(grep -m1 -E "$panic_re" "$f.err" | head -c 300)" >&2; return 1
  fi
  cat "$f.err" >&2
}
# do_export FILE MODULES NAME...: each NAME must be a Lean name before
# leanexport sees it (it reads --probe as an option); checks the format
# version.
do_export() {
  local f=$1 mods=$2; shift 2
  scan_export --names "$@" || return 1
  run_leanexport "$f" "$mods" "$@" || return 1
  # (A process substitution: its producer's SIGPIPE, when grep stops at
  # the match, is no failure of the test; #58, #68.)
  grep -q "\"format\":{\"version\":\"$export_format\"}" < <(head -1 "$f") \
    || { echo "kernel-check: export format is not $export_format: $(head -c 300 "$f")" >&2; return 1; }
}
run_scan() { local exp=$1; shift; scan_export "$exp" "$@" > "$scratch/scan.out" 2>&1; }
# con-leche and con-ron: exit 0 and the "accepted" line (exit 1 rejects,
# 2 declines an unsupported feature, such as a non-standard axiom).
# raw_*: the checker alone, its own exit status (what the self-test's
# refusals check); run_*: that plus the "accepted" line.
raw_conleche() { "$bin/con-leche" --jobs=$jobs -- "$1" > "$scratch/conleche.out" 2>&1; }
raw_conron() { "$bin/con-ron" --jobs=$jobs -- "$1" > "$scratch/conron.out" 2>&1; }
run_conleche() { raw_conleche "$1" && grep -q '^con-leche: accepted [0-9]* declarations (--verified)' "$scratch/conleche.out"; }
run_conron() { raw_conron "$1" && grep -q '^con-ron: accepted [0-9]* declarations (--verified)' "$scratch/conron.out"; }
run_lean() { "$bin/leanchecker" --silent --from-export "$1"; }
run_paranoid() { "$bin/leanchecker-paranoid" --silent --from-export "$1"; }

# --- The main theorems.
LAKE_RESTORE_ARTIFACTS=true lake build "${mt_mods[@]}" >/dev/null 2>&1 || { echo "kernel-check: the main theorems' modules do not build" >&2; exit 2; }
exp="$scratch/main.ndjson"
t0=$(now)
do_export "$exp" "$mt_modules" "${mt_names[@]}" || { echo "FAIL kernel-check: export"; exit 1; }
echo "kernel-check: exported the closure of ${#mt_names[@]} theorems ($(( $(wc -c < "$exp") / 1000000 )) MB, $(( $(now) - t0 )) s)"
kernels=(scan conleche conron lean); [ $paranoid -eq 1 ] && kernels+=(paranoid)
declare -A label=([scan]="the export scan (standard axioms, each theorem present)" [conleche]=con-leche [conron]=con-ron
  [lean]="Lean's kernel" [paranoid]="Lean's paranoid checker")
for k in "${kernels[@]}"; do
  t0=$(now)
  if [ "$k" = scan ]; then run_scan "$exp" "${mt_names[@]}"; else "run_$k" "$exp"; fi
  rc=$?
  if [ $rc -eq 0 ]; then
    extra=""
    case $k in
      scan) extra="; $(cat "$scratch/scan.out")" ;;
      conleche|conron) extra="; $(grep -o 'accepted [0-9]* declarations' "$scratch/$k.out")" ;;
    esac
    echo "PASS kernel-check: ${label[$k]} accepts the main theorems ($(( $(now) - t0 )) s$extra)"
  else
    echo "FAIL kernel-check: ${label[$k]} rejects the export (exit $rc)"
    [ -s "$scratch/$k.out" ] && tail -20 "$scratch/$k.out" | sed 's/^/    /'
    status=1
  fi
done
rm -f "$exp"

# --- Self-test: each kernel rejects a tampered proof; the export scan,
#     con-leche and con-ron refuse a non-standard axiom; a theorem absent
#     from the export is noticed.
cat > "$probe" <<'LEAN'
def probeDef : Nat := 12345678901
theorem probeGood : probeDef + 1 = 12345678902 := rfl
theorem «probeDot.x» : True := trivial
theorem ℘probeU₁ : True := trivial
private theorem probePriv : True := trivial
axiom probeAx : False
theorem probeBad : False := probeAx
LEAN
# (Without the artifact cache: the probe is a throwaway build, whose outputs nobody reuses.)
LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.KernelProbe >/dev/null 2>&1 || { echo "FAIL kernel-check selftest: probe did not build"; exit 1; }
pg="$scratch/good.ndjson"; pt="$scratch/tampered.ndjson"; pb="$scratch/bad.ndjson"
priv=_private.VerifiedCC.KernelProbe.0.probePriv
do_export "$pg" VerifiedCC.KernelProbe probeGood '«probeDot.x»' "$priv" ℘probeU₁ && do_export "$pb" VerifiedCC.KernelProbe probeBad \
  || { echo "FAIL kernel-check selftest: probe export"; exit 1; }
# Claim 12345678901 + 1 = 12345678903 instead, keeping the proof `rfl`.
sed 's/"natVal":"12345678902"/"natVal":"12345678903"/' "$pg" > "$pt"
cmp -s "$pg" "$pt" && { echo "FAIL kernel-check selftest: tampering changed nothing"; exit 1; }
expect() { # description, expected (accept|reject), command...
  local d=$1 e=$2; shift 2
  if "$@" >/dev/null 2>&1; then r=accept; else r=reject; fi
  [ $r = "$e" ] && echo "PASS kernel-check selftest: $d" || { echo "FAIL kernel-check selftest: $d (got $r)"; status=1; }
}
# refuse DESCRIPTION EXIT OUTFILE PATTERN COMMAND...: the command fails
# with exactly EXIT and OUTFILE (what it wrote) matches PATTERN, so a
# crash does not pass for a refusal.
refuse() {
  local d=$1 want=$2 out=$3 pat=$4 rc; shift 4
  "$@" >/dev/null 2>&1; rc=$?
  if [ $rc -eq "$want" ] && grep -qE -- "$pat" "$out"; then echo "PASS kernel-check selftest: $d"
  else echo "FAIL kernel-check selftest: $d (exit $rc, want $want and /$pat/): $(tail -2 "$out" 2>/dev/null | tr '\n' ' ')"; status=1; fi
}
so="$scratch/scan.out" lo="$scratch/conleche.out" ro="$scratch/conron.out"
expect "the export scan accepts a good probe" accept run_scan "$pg" probeGood
refuse "the export scan rejects a non-standard axiom" 1 "$so" 'non-standard axiom probeAx$' run_scan "$pb" probeBad
refuse "the export scan notices a theorem missing from the export" 1 "$so" '^kernel-check: probeMissing is not a theorem' \
  run_scan "$pg" probeGood probeMissing
# probeDef is in the good export (probeGood uses it), as a definition.
refuse "the export scan notices a name that is no theorem of the export" 1 "$so" '^kernel-check: probeDef is not a theorem' \
  run_scan "$pg" probeGood probeDef
# One component «probeDot.x» is in the export; the two-component
# probeDot.x, which prints alike, is not.
expect "the export scan finds a theorem whose name has a dot in one component" accept run_scan "$pg" '«probeDot.x»'
refuse "the export scan compares names by components, not text" 1 "$so" '^kernel-check: probeDot.x is not a theorem' \
  run_scan "$pg" probeDot.x
# A private name has a numeric component (0); a quoted «0» is a string.
expect "the export scan finds a theorem whose name has a numeric component" accept run_scan "$pg" "$priv"
refuse "the export scan tells a numeric component from a quoted one" 1 "$so" 'is not a theorem' \
  run_scan "$pg" _private.VerifiedCC.KernelProbe.«0».probePriv
# Lean's name grammar: a component is wholly «quoted» or unquoted. A
# mixed one (spike_«correct») is no name; it must not pass for the name
# that prints alike when that one is in the export (Codex round 5).
expect "the export scan accepts a wholly quoted component" accept run_scan "$pg" '«probeGood»'
# A non-ASCII identifier (letter-like ℘, subscript ₁) is a name, through
# the name check, leanexport and the scan.
expect "the export scan finds a theorem with a non-ASCII identifier (℘probeU₁)" accept run_scan "$pg" ℘probeU₁
for m in 'probe«Good»' '«probe»Good' 'probeGood..x' '«probeGood' 'probeGood.' '--probe' 'probe-Good' '1probe'; do
  refuse "the export scan refuses the malformed name $m" 1 "$so" '^kernel-check: malformed theorem name' run_scan "$pg" "$m"
done
# leanexport panics on such a name but exits 0; run_leanexport fails.
# The name check stops a malformed name first, so the panic probe runs
# leanexport directly, with LEAN_ABORT_ON_PANIC unset so that the panic
# returns 0 rather than aborting.
export_panic() { (unset LEAN_ABORT_ON_PANIC; run_leanexport "$scratch/panic.ndjson" VerifiedCC.KernelProbe probeGood 'probe«Good»') 2> "$scratch/panic.out"; }
refuse "a leanexport panic (a malformed name) fails the export" 1 "$scratch/panic.out" '^kernel-check: leanexport panicked' export_panic
# What counts as a panic: Lean's and the runtime's panic lines, not a
# warning that merely mentions the word (as in a worktree path).
printf '%s\n' 'warning: /var/tmp/panic-worktree/lakefile.toml: dependency changed; panicked.lean rebuilt' > "$scratch/benign.err"
printf '%s\n' 'info: done' 'PANIC at Option.get! Init.Data.Option.BasicAux:22:14: value is none' > "$scratch/lean-panic.err"
printf '%s\n' 'INTERNAL PANIC: out of memory' > "$scratch/rt-panic.err"
expect "a warning that mentions panic (a path) is no leanexport panic" reject panicked "$scratch/benign.err"
expect "Lean's PANIC at line is a leanexport panic" accept panicked "$scratch/lean-panic.err"
expect "the runtime's INTERNAL PANIC line is a leanexport panic" accept panicked "$scratch/rt-panic.err"
export_opt() { do_export "$scratch/panic.ndjson" VerifiedCC.KernelProbe probeGood --probe 2> "$scratch/panic.out"; }
refuse "an option-shaped name (--probe) is refused before leanexport runs" 1 "$scratch/panic.out" '^kernel-check: malformed theorem name' export_opt
rm -f "$scratch/panic.ndjson" "$scratch/panic.ndjson.err"
# An unused non-standard axiom (sorryAx exported beside the good probe):
# the scan refuses it; con-leche and con-ron accept it (pinned, so that
# the docs' account of their exceptions stays true), which is why the
# scan's allowlist is the strict one.
psx="$scratch/sorryax.ndjson"
do_export "$psx" VerifiedCC.KernelProbe probeGood sorryAx || { echo "FAIL kernel-check selftest: sorryAx export"; exit 1; }
refuse "the export scan rejects an unused non-standard axiom (sorryAx)" 1 "$so" 'non-standard axiom sorryAx$' run_scan "$psx" probeGood
expect "KNOWN GAP: con-leche accepts an unused sorryAx (the scan refuses it)" accept run_conleche "$psx"
expect "KNOWN GAP: con-ron accepts an unused sorryAx (the scan refuses it)" accept run_conron "$psx"
expect "con-leche accepts a good probe" accept run_conleche "$pg"
refuse "con-leche rejects a tampered proof" 1 "$lo" 'invalid: type mismatch in theorem probeGood' raw_conleche "$pt"
refuse "con-leche rejects a non-standard axiom" 2 "$lo" 'non-standard axiom \(probeAx\)' raw_conleche "$pb"
expect "con-ron accepts a good probe" accept run_conron "$pg"
refuse "con-ron rejects a tampered proof" 1 "$ro" 'rejected: type mismatch in theorem' raw_conron "$pt"
refuse "con-ron rejects a non-standard axiom" 2 "$ro" 'non-standard axiom \(probeAx\)' raw_conron "$pb"
expect "Lean's kernel accepts a good probe" accept run_lean "$pg"
# Without --silent, so that the reason is seen.
run_lean_v() { "$bin/leanchecker" --from-export "$1" > "$scratch/lean.out" 2>&1; }
run_paranoid_v() { "$bin/leanchecker-paranoid" --from-export "$1" > "$scratch/paranoid.out" 2>&1; }
refuse "Lean's kernel rejects a tampered proof" 1 "$scratch/lean.out" "declaration type mismatch, 'probeGood'" run_lean_v "$pt"
# The paranoid checker gets the same probes when it checks the main theorems
# (PR 10's third review).
if [ $paranoid -eq 1 ]; then
  expect "Lean's paranoid checker accepts a good probe" accept run_paranoid "$pg"
  refuse "Lean's paranoid checker rejects a tampered proof" 1 "$scratch/paranoid.out" "declaration type mismatch, 'probeGood'" \
    run_paranoid_v "$pt"
fi
exit $status
