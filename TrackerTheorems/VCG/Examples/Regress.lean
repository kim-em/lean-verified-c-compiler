/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic

/-! Regressions of the VCG's tactics: goal management (`c_first`,
`c_spine` keep the caller's other goals), a value given before its
operands are computed (`c_val`), unsigned `<<` and unary minus that wrap,
and `c_arith` on compound hypotheses. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `c_side` closes the main goal while a sibling is open. -/
example (p : Prop) (hp : p) : p ∧ p := by
  constructor
  · c_side
  · exact hp

/-- `c_spine` leaves the caller's other goals. -/
example (L : Linked) (A : Act) : ParamsOK L A [] [] [] ∧ True := by
  constructor
  c_spine
  trivial

/-- An `int` rvalue's type. -/
abbrev rgI : QualType := .mk (.int .int) {} none

/-- `0 == 0` and `!0` against a given value. -/
example (X : Ctx) (m : Mem) (l : SrcPos) :
    pureVal X m (.mk (.cmp .eq (.signed 32) (.mk (.intConst 0) rgI .rvalue l) (.mk (.intConst 0) rgI .rvalue l) false)
      rgI .rvalue l) = some 1 := by c_val

example (X : Ctx) (m : Mem) (l : SrcPos) :
    pureVal X m (.mk (.logNot (.mk (.intConst 0) rgI .rvalue l)) rgI .rvalue l) = some 1 := by c_val

/-- Unsigned `<<` out of range wraps (C17 6.5.7p4). -/
example : intArith .shl false 32 2147483648 1 = some 0 := by c_val

/-- Unsigned unary minus wraps (C17 6.5.3.3p3). -/
example : intUnary .neg false 32 1 = some 4294967295 := by c_val

/-- `c_arith` uses hypotheses under `∧` and `∨`. -/
example (n : Int) (h : 1 ≤ n ∧ n < 4) : n ≤ 3 := by c_arith

example (n : Int) (h : n < 4 ∨ n = 4) : n ≤ 4 := by c_arith

end VerifiedCC.Logic.VCG.Examples
