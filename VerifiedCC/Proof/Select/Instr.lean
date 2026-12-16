/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Expr

/-!
# Updating a temporary's value

`RegsHold.set`: writing a temporary's register updates the values the
registers hold. The instruction rules are proved against lane C's flat
semantics in `Proof/Select/Sound.lean`, the tiler in
`Proof/Select/Tiler.lean` (`selInstr_flat`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx

/-- Update the value of temporary `x`. -/
def TempVals.set (θ : TempVals) {t : Sty} (x : Temp t) (v : BitVec (width t).n) : TempVals :=
  fun t' y => if h : t' = t ∧ y.idx = x.idx then h.1 ▸ v else θ t' y

theorem RegsHold.set {θ : TempVals} {ρ : Regs} {t : Sty} {x : Temp t} {v : BitVec (width t).n} (h : RegsHold θ ρ) :
    RegsHold (θ.set x v) (ρ.setW (width t) (tempReg x) v) := by
  intro t' y
  by_cases hy : t' = t ∧ y.idx = x.idx
  · obtain ⟨rfl, hi⟩ := hy
    obtain rfl : y = x := by cases y; cases x; simp_all
    simp [TempVals.set, Regs.setW_same]
  · have hne : tempReg y ≠ tempReg x := by
      intro he
      have := tempReg_inj he
      simp only [Sigma.mk.injEq] at this
      obtain ⟨rfl, hh⟩ := this
      exact hy ⟨rfl, by rw [eq_of_heq hh]⟩
    simp only [TempVals.set, hy, ↓reduceDIte, Regs.setW_other _ _ _ hne]
    exact h t' y

end VerifiedCC.Backend.X64.Select
