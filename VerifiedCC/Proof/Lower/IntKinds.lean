/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.IR.Expr.Sem

/-!
# The integer types of the slice and their lowered types

Milestone 4, *all the integer types*: a value in range of an integer type
of the slice (`C.InRange`) fits the type's lowered type (`Sty.IntFits` of
`sty`), and then its constant and its conversion to the type are the
value itself.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-- The constant of an integer that fits its type has that integer as
its value. -/
theorem constVal_ofInt {w : Bits} {s : Bool} {v : Int} (h : Sty.IntFits w s v) :
    constVal s (BitVec.ofInt w.n v) = v := by
  unfold constVal
  cases s
  · simp only [Sty.IntFits, Bool.false_eq_true, ite_false] at h
    simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofInt]
    have hp : (0 : Int) < 2 ^ w.n := Int.pow_pos (by decide)
    have he : ((2 ^ w.n : Nat) : Int) = 2 ^ w.n := by push_cast; rfl
    rw [he, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.emod_eq_of_lt h.1 h.2
  · simp only [Sty.IntFits, C.FitsSigned, ite_true] at h
    simp only [ite_true]
    rw [BitVec.toInt_ofInt]
    have h2 : (2 : Int) ^ w.n = 2 * 2 ^ (w.n - 1) := by
      have : w.n = (w.n - 1) + 1 := by cases w <;> rfl
      conv => lhs; rw [this]
      rw [Int.pow_succ]; omega
    apply Int.bmod_eq_of_le <;> push_cast <;> omega

/-- A value of an integer kind of the slice fits its lowered type. -/
theorem intFits_of_inRange {k : IntKind} (hk : Slice.intKindOk k = true) {v : Int}
    (h : C.InRange Target.x86_64_linux k v) : Sty.IntFits (kbits k) (Target.x86_64_linux.isSigned k) v := by
  unfold C.InRange at h
  cases k <;> simp [Slice.intKindOk] at hk <;>
    simp (config := {decide := true}) [Target.intMin, Target.intMax, Target.intWidth, Target.isSigned,
      Target.x86_64_linux, kbits, Sty.IntFits, C.FitsSigned, Bits.n] at h ⊢ <;> omega

/-- An integer that fits its type is its own conversion to the type. -/
theorem convTo_fits {w : Bits} {s : Bool} {v : Int} (h : Sty.IntFits w s v) : convTo w s v = v := by
  unfold convTo
  cases s
  · simp only [Sty.IntFits, Bool.false_eq_true, ite_false] at h ⊢
    exact Int.emod_eq_of_lt h.1 h.2
  · simp only [Sty.IntFits, C.FitsSigned, ite_true] at h ⊢
    unfold C.wrapS
    rw [BitVec.toInt_ofInt]
    have h2 : (2 : Int) ^ w.n = 2 * 2 ^ (w.n - 1) := by
      have : w.n = (w.n - 1) + 1 := by cases w <;> rfl
      conv => lhs; rw [this]
      rw [Int.pow_succ]; omega
    apply Int.bmod_eq_of_le <;> push_cast <;> omega

/-- A `case` value that fits the type of the controlling expression is
a value of the `Lc.switch`'s type (`Lc.caseFits`). -/
theorem caseFits_of_intFits {w : Bits} {s : Bool} {v : Int} (h : Sty.IntFits w s v) :
    IR.Lc.caseFits w s v = true := by
  have hc := convTo_fits h
  unfold IR.Lc.caseFits
  unfold convTo at hc
  cases s
  · simp only [Bool.false_eq_true, ite_false, C.wrapU] at hc ⊢
    rw [BitVec.toNat_ofInt]
    simp only [beq_iff_eq]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (Int.pow_pos (by decide)))), hc]
  · simp only [if_true, C.wrapS] at hc ⊢
    simp [hc]

end VerifiedCC.Proof.Lower
