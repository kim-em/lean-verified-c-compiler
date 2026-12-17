#!/usr/bin/env bash
# Independent-kernel check (PLAN.md, *Proofs*, "Independent kernel";
# *Testing*, item 11; docs/design/HYGIENE.md). Exports the full declaration
# closure of the main theorems in scripts/main-theorems.txt and
# scripts/main-proved.txt, and of the driver's equations of
# scripts/main-compiler.txt (`compileProgram_eq`, `emitText_eq`), with the
# toolchain's `leanexport` and checks the export with
#   - nanoda (`nanoda_bin`, an independent kernel in Rust), which also
#     refuses any axiom beyond propext, Classical.choice and Quot.sound and
#     prints the main theorems' statements back from the export;
#   - lean4lean (`lean4lean`, an independent kernel written in Lean);
#   - Lean's own kernel (`leanchecker --from-export`, replaying the export
#     into a fresh environment);
# then self-tests that the pipeline rejects a tampered export and a
# non-standard axiom. All four tools ship with the pinned toolchain
# (docs/TOOLCHAIN.md, *Proof checkers*).
#
# Usage: scripts/kernel-check.sh [--paranoid]
#   --paranoid  also run `leanchecker-paranoid` (about 40 s more)
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
paranoid=0
case "${1-}" in "") ;; --paranoid) paranoid=1 ;; *) echo "usage: scripts/kernel-check.sh [--paranoid]" >&2; exit 2 ;; esac

# Pins (docs/TOOLCHAIN.md). The tools are found in the toolchain's bin/.
nanoda_version="nanoda_bin 0.4.31"
export_format="3.1.0"
bin="$(lake env lean --print-prefix)/bin"
tools=(leanexport nanoda_bin lean4lean leanchecker); [ $paranoid -eq 1 ] && tools+=(leanchecker-paranoid)
for t in "${tools[@]}"; do
  [ -x "$bin/$t" ] || { echo "kernel-check: $bin/$t missing from the toolchain" >&2; exit 2; }
done
v=$("$bin/nanoda_bin" --help 2>&1 | head -1)
[ "$v" = "$nanoda_version" ] || { echo "kernel-check: expected '$nanoda_version', found '$v' (update docs/TOOLCHAIN.md)" >&2; exit 2; }

. scripts/main-theorems.sh
[ "${#mt_names[@]}" -gt 0 ] || { echo "kernel-check: scripts/main-theorems.txt lists no theorem" >&2; exit 2; }
# With the proved milestone-3 theorems of scripts/main-proved.txt.
th_names=("${mt_names[@]}"); th_mods=("${mt_mods[@]}")
mt_list=scripts/main-proved.txt mt_stmt=1; . scripts/main-theorems.sh
for m in "${mt_mods[@]}"; do case " ${th_mods[*]} " in *" $m "*) ;; *) th_mods+=("$m") ;; esac; done
# With the driver's equations of scripts/main-compiler.txt (issue #110):
# `driver-eq` and `emit-eq` name them, in the `driver` line's module or
# the `exe` line's root, which check-axioms.sh imports too (Codex round 7
# on PR #206).
# Each of the three keys exactly once, with a value (the manifest's format,
# as check-axioms.sh reads it; Codex round 2 on PR #206).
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

# nanoda's configuration: permitted axioms only the standard three, hard
# error on any other axiom in the export, and print the named theorems back.
nanoda_cfg() { # export, cfg, names...
  local exp=$1 cfg=$2; shift 2
  python3 -I - "$exp" "$cfg" "$@" <<'PY'
import json, sys
exp, cfg, names = sys.argv[1], sys.argv[2], sys.argv[3:]
json.dump({"use_stdin": False, "export_file_path": exp,
           "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
           "unpermitted_axiom_hard_error": True, "num_threads": 4,
           "nat_extension": True, "string_extension": True,
           "pp_declars": names, "pp_to_stdout": True,
           "print_success_message": True}, open(cfg, "w"))
PY
}
# export MODULES NAME... > FILE; checks the format version.
do_export() { # file, modules, names...
  local f=$1 mods=$2; shift 2
  # shellcheck disable=SC2046
  lake env "$bin/leanexport" $(tr , ' ' <<<"$mods") -- "$@" > "$f" || return 1
  # (A process substitution: its producer's SIGPIPE, when grep stops at
  # the match, is no failure of the test; #58, #68.)
  grep -q "\"format\":{\"version\":\"$export_format\"}" < <(head -1 "$f") \
    || { echo "kernel-check: export format is not $export_format: $(head -c 300 "$f")" >&2; return 1; }
}
run_nanoda() { # export, names...
  local exp=$1; shift
  nanoda_cfg "$exp" "$scratch/nanoda.json" "$@" || return 1
  "$bin/nanoda_bin" "$scratch/nanoda.json" > "$scratch/nanoda.out" 2>&1 || return 1
  for n in "$@"; do  # the statement was read back from the export
    grep -q "^theorem $n\b" "$scratch/nanoda.out" || { echo "kernel-check: nanoda did not print $n" >&2; return 1; }
  done
  grep -q "^Checked [0-9]* declarations with no errors" "$scratch/nanoda.out"
}
run_lean4lean() { "$bin/lean4lean" --import "$1" > "$scratch/lean4lean.out" 2>&1 \
  && grep -q '^checked [0-9]* declarations' "$scratch/lean4lean.out"; }
run_lean() { "$bin/leanchecker" --silent --from-export "$1"; }
run_paranoid() { "$bin/leanchecker-paranoid" --silent --from-export "$1"; }

# --- The main theorems.
# As modules (`+M`), not targets that might share a name (as check-axioms.sh;
# Codex round 3 on PR #206).
LAKE_ARTIFACT_CACHE=false lake build "${mt_mods[@]/#/+}" >/dev/null 2>&1 || { echo "kernel-check: the main theorems' modules do not build" >&2; exit 2; }
exp="$scratch/main.ndjson"
t0=$(now)
do_export "$exp" "$mt_modules" "${mt_names[@]}" || { echo "FAIL kernel-check: export"; exit 1; }
echo "kernel-check: exported the closure of ${#mt_names[@]} theorems ($(( $(wc -c < "$exp") / 1000000 )) MB, $(( $(now) - t0 )) s)"
kernels=(nanoda lean4lean lean); [ $paranoid -eq 1 ] && kernels+=(paranoid)
declare -A label=([nanoda]=nanoda [lean4lean]=lean4lean [lean]="Lean's kernel" [paranoid]="Lean's paranoid checker")
for k in "${kernels[@]}"; do
  t0=$(now)
  if [ "$k" = nanoda ]; then run_nanoda "$exp" "${mt_names[@]}"; else "run_$k" "$exp"; fi
  rc=$?
  if [ $rc -eq 0 ]; then
    extra=""; [ "$k" = nanoda ] && extra="; $(grep -o '^Checked [0-9]* declarations' "$scratch/nanoda.out")"
    echo "PASS kernel-check: ${label[$k]} accepts the main theorems ($(( $(now) - t0 )) s$extra)"
  else
    echo "FAIL kernel-check: ${label[$k]} rejects the export (exit $rc)"
    [ -s "$scratch/$k.out" ] && tail -20 "$scratch/$k.out" | sed 's/^/    /'
    status=1
  fi
done
rm -f "$exp"

# --- Self-test: each kernel rejects a tampered proof; nanoda rejects a
#     non-standard axiom; a theorem absent from the export is noticed.
cat > "$probe" <<'LEAN'
theorem probeGood : (12345678901 : Nat) + 1 = 12345678902 := rfl
axiom probeAx : False
theorem probeBad : False := probeAx
LEAN
LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.KernelProbe >/dev/null 2>&1 || { echo "FAIL kernel-check selftest: probe did not build"; exit 1; }
pg="$scratch/good.ndjson"; pt="$scratch/tampered.ndjson"; pb="$scratch/bad.ndjson"
do_export "$pg" VerifiedCC.KernelProbe probeGood && do_export "$pb" VerifiedCC.KernelProbe probeBad \
  || { echo "FAIL kernel-check selftest: probe export"; exit 1; }
# Claim 12345678901 + 1 = 12345678903 instead, keeping the proof `rfl`.
sed 's/"natVal":"12345678902"/"natVal":"12345678903"/' "$pg" > "$pt"
cmp -s "$pg" "$pt" && { echo "FAIL kernel-check selftest: tampering changed nothing"; exit 1; }
expect() { # description, expected (accept|reject), command...
  local d=$1 e=$2; shift 2
  if "$@" >/dev/null 2>&1; then r=accept; else r=reject; fi
  [ $r = "$e" ] && echo "PASS kernel-check selftest: $d" || { echo "FAIL kernel-check selftest: $d (got $r)"; status=1; }
}
expect "nanoda accepts a good probe" accept run_nanoda "$pg" probeGood
expect "nanoda rejects a tampered proof" reject run_nanoda "$pt" probeGood
expect "nanoda rejects a non-standard axiom" reject run_nanoda "$pb" probeBad
expect "nanoda notices a theorem missing from the export" reject run_nanoda "$pg" probeGood probeMissing
expect "lean4lean accepts a good probe" accept run_lean4lean "$pg"
expect "lean4lean rejects a tampered proof" reject run_lean4lean "$pt"
expect "Lean's kernel accepts a good probe" accept run_lean "$pg"
expect "Lean's kernel rejects a tampered proof" reject run_lean "$pt"
# The paranoid checker gets the same probes when it checks the main theorems
# (PR 10's third review).
if [ $paranoid -eq 1 ]; then
  expect "Lean's paranoid checker accepts a good probe" accept run_paranoid "$pg"
  expect "Lean's paranoid checker rejects a tampered proof" reject run_paranoid "$pt"
fi
exit $status
