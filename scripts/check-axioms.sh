#!/usr/bin/env bash
# Check the axioms of the main theorems listed in scripts/main-theorems.txt,
# and self-test the checker on probe theorems so the check can fail.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
status=0
list=scripts/main-theorems.txt
[ -r "$list" ] || { echo "check-axioms: cannot read $list" >&2; exit 2; }
names=$(grep -v '^\s*#' "$list" | grep -v '^\s*$' || true)
if [ -z "$names" ]; then
  echo "check-axioms: no main theorems stated yet (they arrive in milestone 3)"
else
  # shellcheck disable=SC2086
  lake env lean --run scripts/CheckAxioms.lean Main $names || status=1
fi
# Self-test.
probe=VerifiedCC/AxiomProbe.lean
trap 'rm -f "$probe"; rm -rf .lake/build/lib/lean/VerifiedCC/AxiomProbe.* .lake/build/ir/VerifiedCC/AxiomProbe.*' EXIT
cat > "$probe" <<'LEAN'
theorem probeGood (p : Prop) : p ∨ ¬p := Classical.em p
axiom probeAx : 1 = 2
theorem probeBad : 1 = 2 := probeAx
theorem probeNative : 2 + 2 = 4 := by native_decide
LEAN
lake build VerifiedCC.AxiomProbe >/dev/null 2>&1 || { echo "check-axioms selftest: probe did not build"; exit 1; }
lake env lean --run scripts/CheckAxioms.lean VerifiedCC.AxiomProbe probeGood >/dev/null \
  && echo "PASS check-axioms accepts standard axioms" || { echo "FAIL check-axioms rejected probeGood"; status=1; }
for bad in probeBad probeNative probeMissing; do
  lake env lean --run scripts/CheckAxioms.lean VerifiedCC.AxiomProbe $bad >/dev/null 2>&1 \
    && { echo "FAIL check-axioms accepted $bad"; status=1; } || echo "PASS check-axioms rejects $bad"
done
exit $status
