/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# Running straight-line `Mx` code

`execs` runs a list of instructions other than calls, as `Mx.Step.exec`
does one at a time; `execs_star` turns a successful run into silent
`Mx.lts` steps, `execs_wrong_star` a run that reaches undefined behaviour
into silent steps to `wrong`. Lemmas about widths (`low_writeW`, ...)
used by the tile proofs.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge

section Exec

variable (nm : Nat → SymRef → String) (P : List Unit) (FL : FlatLayout)

/-- Run instructions in order, each by `exec`. -/
def execs (R : Nat → Bool) (a : Act) (m : FMem) : List Instr → Res (Regs × FMem)
  | [] => .ok (a.regs, m)
  | i :: is =>
      match exec nm P FL R a m i with
      | .ok (ρ, m') => execs R { a with regs := ρ } m' is
      | .wrong => .wrong
      | .stuck => .stuck

variable {nm P FL}

theorem execs_append {R : Nat → Bool} {a : Act} {m : FMem} {is is' : List Instr} {ρ : Regs} {m' : FMem}
    (h : execs nm P FL R a m is = .ok (ρ, m')) :
    execs nm P FL R a m (is ++ is') = execs nm P FL R { a with regs := ρ } m' is' := by
  induction is generalizing a m with
  | nil => simp only [execs] at h; cases h; rfl
  | cons i is ih =>
      simp only [execs, List.cons_append] at h ⊢
      split at h
      · exact ih h
      · cases h
      · cases h

/-- The reserved bytes do not depend on the registers. -/
theorem Act.reserved_regs (a : Act) (ρ : Regs) : ({ a with regs := ρ } : Act).reserved = a.reserved := rfl

theorem execs_star {a : Act} {is rest : List Instr} {t : Term} {stk : List Frame} {m : FMem} {ρ : Regs} {m' : FMem}
    (h : execs nm P FL (fun x => a.reserved x || stkReserved stk x) a m is = .ok (ρ, m')) :
    Star (lts nm P FL) (.run a (is ++ rest) t stk m) [] (.run { a with regs := ρ } rest t stk m') := by
  induction is generalizing a m with
  | nil => simp only [execs] at h; cases h; exact .refl _
  | cons i is ih =>
      simp only [execs] at h
      split at h
      · rename_i ρ₁ m₁ he
        have := ih (a := { a with regs := ρ₁ }) h
        exact .step (l := none) (Step.exec he) this
      · cases h
      · cases h

theorem execs_wrong_star {a : Act} {is rest : List Instr} {t : Term} {stk : List Frame} {m : FMem}
    (h : execs nm P FL (fun x => a.reserved x || stkReserved stk x) a m is = .wrong) :
    Star (lts nm P FL) (.run a (is ++ rest) t stk m) [] .wrong := by
  induction is generalizing a m with
  | nil => simp only [execs] at h; cases h
  | cons i is ih =>
      simp only [execs] at h
      split at h
      · rename_i ρ₁ m₁ he
        exact .step (l := none) (Step.exec he) (ih (a := { a with regs := ρ₁ }) h)
      · rename_i he
        exact .step (l := none) (Step.execWrong he) (.refl _)
      · cases h

end Exec

/-! ### Widths -/

theorem setWidth_setWidth_64 {n : Nat} (h : n ≤ 64) (v : BitVec n) : (v.setWidth 64).setWidth n = v := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem setWidth_merge {n : Nat} (h : n ≤ 64) (old : BitVec 64) (v : BitVec n) :
    ((old &&& ~~~ (BitVec.allOnes n).setWidth 64) ||| v.setWidth 64).setWidth n = v := by
  ext i hi
  have : i < 64 := by omega
  simp [BitVec.getElem_setWidth, hi, this, BitVec.getLsbD_eq_getElem]

theorem low_writeW (w : Bits) (old : BitVec 64) (v : BitVec w.n) : low w (writeW w old v) = v := by
  cases w
  · exact setWidth_merge (by decide) old v
  · exact setWidth_merge (by decide) old v
  · exact setWidth_setWidth_64 (by decide) v
  · exact setWidth_setWidth_64 (by decide) v

theorem Regs.setW_same (ρ : Regs) (w : Bits) (r : VReg) (v : BitVec w.n) : low w (ρ.setW w r v r) = v := by
  simp [Regs.setW, Regs.set, low_writeW]

theorem Regs.setW_other (ρ : Regs) (w : Bits) {r r' : VReg} (v : BitVec w.n) (h : r' ≠ r) :
    ρ.setW w r v r' = ρ r' := by
  simp [Regs.setW, Regs.set, h]

theorem Regs.set_same (ρ : Regs) (r : VReg) (v : BitVec 64) : ρ.set r v r = v := by simp [Regs.set]

theorem Regs.set_other (ρ : Regs) {r r' : VReg} (v : BitVec 64) (h : r' ≠ r) : ρ.set r v r' = ρ r' := by
  simp [Regs.set, h]

theorem Bits.n_le (w : Bits) : w.n ≤ 64 := by cases w <;> decide

theorem Bits.eight_le (w : Bits) : 8 ≤ w.n := by cases w <;> decide

theorem low_setWidth (w : Bits) (v : BitVec w.n) : low w (v.setWidth 64) = v := by
  simp [low, BitVec.setWidth_setWidth_of_le _ (Bits.n_le w)]

/-- The low bits at a narrower width. -/
theorem low_low {w w' : Bits} (h : w'.n ≤ w.n) (v : BitVec 64) : (low w v).setWidth w'.n = low w' v := by
  simp [low, BitVec.setWidth_setWidth_of_le _ h]

theorem setWidth_signExtend {n : Nat} (x : BitVec n) {k l : Nat} (h : k ≤ l) :
    (x.signExtend l).setWidth k = x.signExtend k := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, BitVec.getElem_signExtend]
  have : i < l := by omega
  simp only [this, decide_true, Bool.true_and]
  split <;> simp_all [BitVec.getLsbD_eq_getElem]

theorem low_ofNat_toNat (b : BitVec 64) : BitVec.ofNat 64 b.toNat = b := by simp

end VerifiedCC.Backend.X64.Mx
