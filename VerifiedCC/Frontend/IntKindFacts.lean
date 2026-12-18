/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Target

/-!
# The frontend's `BEq` on integer kinds

`IntKind` derives only `BEq` and `ReflBEq` (no `LawfulBEq`, because of the
bit-field width kinds `IntKind.bits`), so the proofs that compare integer
kinds use this lemma.
-/

namespace LeanCFrontend

/-- The frontend's `BEq` on integer kinds is equality. -/
theorem IntKind.eq_of_beq' {a b : IntKind} (h : (a == b) = true) : a = b := by
  revert h
  cases a <;> cases b <;> intro h <;> first | rfl | cases h |
    (rename_i s w s' w'; cases s <;> cases s' <;> first | cases h |
      (obtain rfl := of_decide_eq_true (show decide (w = w') = true from h); rfl))

end LeanCFrontend
