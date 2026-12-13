/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Expr
import VerifiedCC.Proof.Select.Ok

/-!
# Instruction tiles

`selSet_correct`: the tile of `x := e` runs, as silent `Mx.lts` steps
(`selSet_star`), to registers holding the temporaries' values with `x`
updated to the flat value of `e`. The other instructions' tiles (memory
accesses, pointer operations, calls) are stated against the flat `Cfg`
semantics of each instruction, lane C's `IR/Cfg/Flat.lean`, which is not
on this branch yet (owed).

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

section

variable {nm : Nat → SymRef → String} {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

theorem selSet_correct {θ : TempVals} {t : Sty} (x : Temp t) (e : Expr t) {a : Act} {v : BitVec (width t).n}
    (hθ : RegsHold θ a.regs) (hv : flatVal θ (actAddrs nm FL a) e = some v) :
    ∃ ρ', execs nm P FL R a m (selInstr (.set x e)) = .ok (ρ', m) ∧ RegsHold (θ.set x v) ρ' := by
  obtain ⟨ρ₁, he, hval, hf, hr, -⟩ := selExpr_correct (P := P) (R := R) (m := m) e a 0 v hθ hv
  obtain ⟨⟨is, o, k⟩, ht⟩ : ∃ y, selExpr e 0 = y := ⟨_, rfl⟩
  rw [ht] at he hval hf hr
  simp only [selInstr, ht]
  refine ⟨ρ₁.setW (width t) (tempReg x) v, ?_, ?_⟩
  · rw [execs_append he]
    simp only [execs, exec, readOp_noMem _ _ _ _ _ _ hr, Res.ok_bind, Res.pure_eq]
    simp only at hval
    rw [hval]
  · exact (hf.regsHold hθ).set

/-- The tile of `x := e` as silent steps of `Mx.lts`. -/
theorem selSet_star {θ : TempVals} {t : Sty} (x : Temp t) (e : Expr t) {a : Act} {v : BitVec (width t).n}
    {rest : List Mx.Instr} {tm : Term} {stk : List Mx.Frame}
    (hθ : RegsHold θ a.regs) (hv : flatVal θ (actAddrs nm FL a) e = some v) :
    ∃ ρ', Star (lts nm P FL) (.run a (selInstr (.set x e) ++ rest) tm stk m) [] (.run { a with regs := ρ' } rest tm stk m) ∧
      RegsHold (θ.set x v) ρ' := by
  obtain ⟨ρ', he, hh⟩ := selSet_correct (P := P) (R := fun z => a.reserved z || stkReserved stk z) (m := m) x e hθ hv
  exact ⟨ρ', execs_star he, hh⟩

end

end VerifiedCC.Backend.X64.Select
