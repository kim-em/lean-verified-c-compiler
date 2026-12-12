#!/usr/bin/env bash
# Self-test for the semantic audit: a probe module with each forbidden
# construct must make scripts/Audit.lean fail, once per construct.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
probe=VerifiedCC/AuditProbe.lean
trap 'rm -f "$probe"; rm -rf .lake/build/lib/lean/VerifiedCC/AuditProbe.* .lake/build/ir/VerifiedCC/AuditProbe.*' EXIT
status=0
check() { # description, lean source, expected message
  printf '%s\n' "$2" > "$probe"
  lake build VerifiedCC.AuditProbe >/dev/null 2>&1 || { echo "selftest: probe '$1' did not build"; status=1; return; }
  if out=$(lake env lean --run scripts/Audit.lean VerifiedCC.AuditProbe 2>&1); then
    echo "FAIL audit missed: $1"; status=1
  elif grep -q "$3" <<<"$out"; then echo "PASS audit catches: $1"
  else echo "FAIL audit wrong message for $1: $out"; status=1; fi
}
check "axiom" 'axiom probeAx : False' "axiom probeAx"
check "sorry" 'theorem probeS : 1 = 2 := by sorry' "uses sorry"
check "extern" '@[extern "probe_c"] def probeE (n : Nat) : Nat := n' "is @\[extern\]"
check "implemented_by" 'def probeI (n : Nat) : Nat := n
@[implemented_by probeI] def probeJ (n : Nat) : Nat := n' "implemented_by"
exit $status
