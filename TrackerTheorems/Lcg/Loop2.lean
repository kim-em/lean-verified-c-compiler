/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.MainCalls
import TrackerTheorems.Logic.CompoundCall

/-!
# `main`'s second loop

    for (i = 0; i < 100000; i++)
      sum += (unsigned long)rand_seeded(0, 0);

It makes no call of `putchar`, so it is a silent segment (`Exec`). By
induction on the passes left (`loop2_spec`), with `MInv` for the state
`iter j x₀` (the generator's state after `j` calls from `x₀`, the state
after the reseed), `sum` holding `sumVals j x₀` and `i` holding `j`.
Each pass is the compound assignment, whose right operand is the cast
of the call (`exec_cpdCastR`, with `randCallee`): the call steps the
state, and `sum` gains its value, without wrapping, since the sum of
100000 values below 32768 is below `2 ^ 64` (`sumVals_le`); then `i++`.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The second loop, at the positions `P` of `mainBody_body`. -/
abbrev for2 (rT rP : QualType) (P : List SrcPos) : Stmt :=
  .for (some (condI 100000 P[47]! P[48]! P[49]! P[50]!)) (some (stepI P[51]! P[52]!))
    (.expr (sumAdd P[53]! (castR #[cI 0 P[54]!, cU0 P[55]! P[56]!] rT P[57]! rP P[58]! P[59]! P[60]!) P[61]!)) .expr

theorem sumVals_lt {j : Nat} (x : Nat) (hj : j ≤ 100000) : sumVals j x < 2 ^ 64 := by
  have := sumVals_le j x; omega

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bp bc br bn : Nat} {b : BlockId} {stk : List Frame}
  {K : Cont} {Q : State → Prop} {rT rP : QualType} {l : List SrcPos} {x₀ : Nat}

/-- **`main`'s second loop**, after `j` passes, makes the rest of them
and reaches the continuation (`hk`) with `next` holding `iter 100000 x₀`,
`sum` holding `sumVals 100000 x₀` and `i` holding 100000. -/
theorem loop2_spec [E.PreTrue] (hLr : RandLink L u br bn) (hrs : RandSpec L E u bn) (hx₀ : x₀ < 2 ^ 64)
    (hk : ∀ M, MInv L E u bp bc br bn b (iter 100000 x₀) (sumVals 100000 x₀) 100000 M →
      Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n j, j + n = 100000 → ∀ M, MInv L E u bp bc br bn b (iter j x₀) (sumVals j x₀) j M →
      Exec L E log Q (.stmt (for2 rT rP l) K (mA u b) stk M) := by
  have hT := hLr.target
  intro n
  induction n with
  | zero =>
    intro j hj M hi
    obtain rfl : j = 100000 := by omega
    exact exec_for (pv_condI hT hi.ci 100000 _ _ _ _) (fun h1 => by simp at h1) fun _ => hk M hi
  | succ n ih =>
    intro j hj M hi
    have hj' : j < 100000 := by omega
    refine exec_for (pv_condI hT hi.ci 100000 _ _ _ _) (fun _ => ?_)
      (fun h0 => by simp [show (j : Int) < 100000 by omega] at h0)
    -- `sum += (unsigned long)rand_seeded(0, 0);`
    refine only_exprS.exec ?_
    have hy : step (seedOf 0 0 (iter j x₀)) = iter (j + 1) x₀ := by simp [seedOf, iter]
    have hcs := randCallee hLr hrs log (a := mA u b) rfl (r := 0) (s := 0) (x := iter j x₀) (by decide)
      (by decide) (by decide) (iter_lt j x₀ hx₀) (es := #[cI 0 l[54]!, cU0 l[55]! l[56]!]) (args0_ty _ _ _)
    rw [hy] at hcs
    have hv := value_lt (iter (j + 1) x₀)
    have hs₁ := sumVals_lt x₀ (show j + 1 ≤ 100000 by omega)
    have hcpd : CpdV (mX L u b) M (lvSumL l[53]!) .add (.unsigned 64) tULong .usualArith .assign b 8 false 8
        ((sumVals j x₀ : Nat) : Int) (convInt L.target .ulong ((value (iter (j + 1) x₀) : Nat) : Int))
        ((sumVals (j + 1) x₀ : Nat) : Int) .ulong :=
      ⟨⟨.local "sum", tULong, l[53]!, rfl, refBlock_sum, rfl, declVol_sum, access_ulong hT, rfl⟩, hi.cs, ⟨rfl, rfl⟩,
        ⟨.ulong, false, 64, rfl, rfl, by
          have hs₀ := sumVals_lt x₀ (show j ≤ 100000 by omega)
          rw [convInt_ulong hT (by omega) (by omega), convInt_ulong hT (by omega) (by omega)]
          have h₂ : sumVals j x₀ + value (iter (j + 1) x₀) < 2 ^ 64 := by
            have := hs₁; simp only [sumVals] at this; omega
          have e : ((sumVals (j + 1) x₀ : Nat) : Int) =
              ((sumVals j x₀ : Nat) : Int) + ((value (iter (j + 1) x₀) : Nat) : Int) := by
            simp only [sumVals]; push_cast; rfl
          rw [e]
          show some (wrapU 64 _) = _
          unfold wrapU
          rw [Int.emod_eq_of_lt (by omega) (by omega)]⟩⟩
    refine (exec_cpdCastR notAsm_discard hcs hi.randInv hi.ok hcpd (fun M' hR => hi.rand_blocks hR)
      (refBlock_global_m hLr.resolve) (pv_args0 hT _ _ _) rfl rfl).bind ?_
    rintro _ ⟨M₁, fp, hR, hok₁, rfl⟩
    rw [convInt_ulong hT (by omega) (by omega)]
    have hi₁ := (hi.rand (iter_lt (j + 1) x₀ hx₀) hR hok₁).storeS hs₁
    refine only_discardV.exec ?_
    -- `i++`
    have hinc : Inc (mX L u b) (storeMem M₁ b 8 (sumVals (j + 1) x₀)) (.mk (.var (.local "i")) tInt .lvalue l[51]!)
        true (.signed 32) tInt (b + 1) 4 true 4 (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, l[51]!, rfl, refBlock_i, rfl, declVol_i, access_int hT, rfl⟩, hi₁.ci,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine exec_nullForIncDec hinc ?_
    have hc1 : convInt L.target .int ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by
      rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl
    rw [hc1]
    exact ih (j + 1) (by omega) _ (hi₁.storeI (i' := j + 1) (by omega))
end

end TrackerTheorems.Lcg
