#!/usr/bin/env bash
# Check the axioms of the main theorems listed in scripts/main-theorems.txt
# and scripts/main-proved.txt, and that each proved theorem of
# scripts/main-proved.txt has exactly its statement definition as its type
# (scripts/CheckStatementType.lean); self-test both checks on probe
# theorems so they can fail.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
status=0
# check_lists THEOREMS PROVED: the axioms of every theorem of both lists,
# and the statement type of each theorem of PROVED. Exit 2 if the modules
# do not build.
check_lists() {
  local names=() mods=() stmt_args=() rc=0
  mt_list=$1 mt_stmt=0; . scripts/main-theorems.sh
  names+=("${mt_names[@]}"); mods+=("${mt_mods[@]}")
  mt_list=$2 mt_stmt=1; . scripts/main-theorems.sh
  names+=("${mt_names[@]}")
  for m in "${mt_mods[@]}"; do case " ${mods[*]} " in *" $m "*) ;; *) mods+=("$m") ;; esac; done
  for i in "${!mt_names[@]}"; do stmt_args+=("${mt_names[$i]}" "${mt_stmts[$i]}"); done
  [ "${#names[@]}" -gt 0 ] || { echo "check-axioms: $1 and $2 list no theorem" >&2; return 2; }
  lake build "${mods[@]}" >/dev/null 2>&1 || { echo "check-axioms: the main theorems' modules do not build" >&2; return 2; }
  local modules; modules=$(IFS=,; echo "${mods[*]}")
  lake env lean --run scripts/CheckAxioms.lean "$modules" "${names[@]}" || rc=1
  if [ "${#stmt_args[@]}" -gt 0 ]; then
    lake env lean --run scripts/CheckStatementType.lean "$modules" "${stmt_args[@]}" || rc=1
  fi
  return $rc
}
check_lists scripts/main-theorems.txt scripts/main-proved.txt; rc=$?
[ $rc -eq 2 ] && exit 2
[ $rc -eq 0 ] || status=1
# Self-test.
probe=VerifiedCC/AxiomProbe.lean
scratch=$(mktemp -d)
trap 'rm -f "$probe"; rm -rf "$scratch" .lake/build/lib/lean/VerifiedCC/AxiomProbe.* .lake/build/ir/VerifiedCC/AxiomProbe.*' EXIT
cat > "$probe" <<'LEAN'
theorem probeGood (p : Prop) : p ∨ ¬p := Classical.em p
axiom probeAx : 1 = 2
theorem probeBad : 1 = 2 := probeAx
theorem probeNative : 2 + 2 = 4 := by native_decide
def probeStmt : Prop := 1 = 1
theorem probeExact : probeStmt := rfl
theorem probeWeak : 1 = 1 := rfl
def probeStmtBad : Prop := 1 = 2
theorem probeAxStmt : probeStmtBad := probeAx
def probeNotProp : Nat := 0
LEAN
lake build VerifiedCC.AxiomProbe >/dev/null 2>&1 || { echo "check-axioms selftest: probe did not build"; exit 1; }
lake env lean --run scripts/CheckAxioms.lean VerifiedCC.AxiomProbe probeGood >/dev/null \
  && echo "PASS check-axioms accepts standard axioms" || { echo "FAIL check-axioms rejected probeGood"; status=1; }
for bad in probeBad probeNative probeMissing; do
  lake env lean --run scripts/CheckAxioms.lean VerifiedCC.AxiomProbe $bad >/dev/null 2>&1 \
    && { echo "FAIL check-axioms accepted $bad"; status=1; } || echo "PASS check-axioms rejects $bad"
done
# The lists: a listed proved theorem with a non-standard axiom, or whose
# type is not syntactically its statement, fails the check.
printf 'VerifiedCC.AxiomProbe probeGood\n' > "$scratch/theorems.txt"
selftest_list() { # description, expected (accept|reject), proved-list line
  printf '%s\n' "$3" > "$scratch/proved.txt"
  if check_lists "$scratch/theorems.txt" "$scratch/proved.txt" >/dev/null 2>&1; then r=accept; else r=reject; fi
  [ $r = "$2" ] && echo "PASS check-axioms selftest: $1" || { echo "FAIL check-axioms selftest: $1 (got $r)"; status=1; }
}
selftest_list "a proved theorem of its statement is accepted" accept "VerifiedCC.AxiomProbe probeExact probeStmt"
selftest_list "a listed proved theorem with a non-standard axiom is refused" reject "VerifiedCC.AxiomProbe probeAxStmt probeStmtBad"
selftest_list "a proved theorem whose type is not its statement constant is refused" reject "VerifiedCC.AxiomProbe probeWeak probeStmt"
selftest_list "a proved theorem of another statement is refused" reject "VerifiedCC.AxiomProbe probeExact probeStmtBad"
selftest_list "a statement that is not a Prop is refused" reject "VerifiedCC.AxiomProbe probeExact probeNotProp"
exit $status
