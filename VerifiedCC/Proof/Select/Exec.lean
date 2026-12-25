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
into silent steps to `wrong`, for instructions that are no atomic access
but `afence` (`execs_star`'s premise; it supplies `Mx.Step.exec`'s no-hit
premise). A successful `execs` evaluation of an atomic access may still
be a hit, whose step is `Mx.Step.atomVol`, not `Step.exec`. Lemmas about widths (`Regs.setW_same`, ...)
used by the tile proofs.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge

section Exec

variable (P : List Unit) (FL : FlatLayout)

/-- Run instructions in order, each by `exec`. -/
def execs (R : Nat → Bool) (a : Act) (m : FMem) : List Instr → Res (Regs × FMem)
  | [] => .ok (a.regs, m)
  | i :: is =>
      match exec P FL R a m i with
      | .ok (ρ, m') => execs R { a with regs := ρ } m' is
      | .wrong => .wrong
      | .stuck => .stuck

variable {P FL} {O : EnvStack}

theorem execs_append {R : Nat → Bool} {a : Act} {m : FMem} {is is' : List Instr} {ρ : Regs} {m' : FMem}
    (h : execs P FL R a m is = .ok (ρ, m')) :
    execs P FL R a m (is ++ is') = execs P FL R { a with regs := ρ } m' is' := by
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
    (hs : ∀ i ∈ is, i.isAtomic = false ∨ i = .afence)
    (h : execs P FL (ordReserved FL a stk) a m is = .ok (ρ, m')) :
    Star (lts P FL O) (.run a (is ++ rest) t stk m) [] (.run { a with regs := ρ } rest t stk m') := by
  induction is generalizing a m with
  | nil => simp only [execs] at h; cases h; exact .refl _
  | cons i is ih =>
      simp only [execs] at h
      split at h
      · rename_i ρ₁ m₁ he
        have := ih (a := { a with regs := ρ₁ }) (fun i hi => hs i (List.mem_cons_of_mem _ hi)) h
        exact .step (l := none) (Step.exec he (by
          rcases hs i List.mem_cons_self with h' | rfl
          · exact atomHit_of_not_atomic FL h'
          · rfl)) this
      · cases h
      · cases h

theorem execs_wrong_star {a : Act} {is rest : List Instr} {t : Term} {stk : List Frame} {m : FMem}
    (hs : ∀ i ∈ is, i.isAtomic = false ∨ i = .afence)
    (h : execs P FL (ordReserved FL a stk) a m is = .wrong) :
    Star (lts P FL O) (.run a (is ++ rest) t stk m) [] .wrong := by
  induction is generalizing a m with
  | nil => simp only [execs] at h; cases h
  | cons i is ih =>
      simp only [execs] at h
      split at h
      · rename_i ρ₁ m₁ he
        exact .step (l := none) (Step.exec he (by
          rcases hs i List.mem_cons_self with h' | rfl
          · exact atomHit_of_not_atomic FL h'
          · rfl))
          (ih (a := { a with regs := ρ₁ }) (fun i hi => hs i (List.mem_cons_of_mem _ hi)) h)
      · rename_i he
        exact .step (l := none) (Step.execWrong (by
          rcases hs i List.mem_cons_self with h' | rfl
          · exact atomHit_of_not_atomic FL h'
          · rfl) he) (.refl _)
      · cases h

end Exec

/-! ### Widths -/

theorem setWidth_setWidth_64 {n : Nat} (h : n ≤ 64) (v : BitVec n) : (v.setWidth 64).setWidth n = v := by
  rw [BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq]

theorem Regs.setW_same (ρ : Regs) (w : Bits) (r : VReg) (v : BitVec w.n) : low w (ρ.setW w r v r) = v := by
  simp only [Regs.setW, Regs.set, ↓reduceIte, low]; exact setWidth_setWidth_64 (by cases w <;> decide) v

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
