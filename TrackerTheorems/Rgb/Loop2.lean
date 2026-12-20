/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.MainInv

/-!
# `main`'s second loop computes the checksum

    for (a = 0; a < 256; a++)
      sum = sum * 33u + blend(a, 255u - a, a / 2u, 17, 34, 51, a);

After `j` passes, `a` holds `j` and `sum` holds the fold of `sumStep`
over `0, …, j - 1` (`RInv`). The loop runs by induction on the passes
left (`loop2_spec`). It is silent, so it is stated with `Exec`. Each
pass stores `sumStep` into `sum` (`exec_asgCall`, with `blend` as the
callee, `blendCallee`), then increments `a`.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The checksum after `j` passes. -/
abbrev sumAfter (j : Nat) : Nat := (List.range j).foldl sumStep 0

theorem sumAfter_succ (j : Nat) : sumAfter (j + 1) = sumStep (sumAfter j) j := by
  simp [sumAfter, List.range_succ, List.foldl_append]

theorem sumStep_lt (s a : Nat) : sumStep s a < 2 ^ 32 := by
  unfold sumStep u32; omega

theorem sumAfter_lt (j : Nat) : sumAfter j < 2 ^ 32 := by
  cases j with
  | zero => simp [sumAfter]
  | succ j => rw [sumAfter_succ]; exact sumStep_lt _ _

theorem checksum_eq : checksum = sumAfter 256 := rfl

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bb bp bc bh N : Nat} {b : BlockId} {stk : List Frame}
  {K : Cont} {Q : State → Prop} {bT bP : QualType} {m₁ m₂ ls lm lb : List SrcPos}

/-- **`main`'s second loop**, after `j` passes, makes the rest of them
and reaches the continuation (`hk`) with `a` holding 256 and `sum` the
checksum. -/
theorem loop2_spec [E.PreTrue] (hL : Link L u bb N) (hlt : ∀ b', b' ∈ [bb, bp, bc, bh] → b' < N)
    (hk : ∀ M, RInv L E u bb bp bc bh N b 256 checksum M → Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n j, j + n = 256 → ∀ M, RInv L E u bb bp bc bh N b j (sumAfter j) M →
      Exec L E log Q (.stmt (for2 bT bP m₁ m₂ ls lm lb) K (mA u b) stk M) := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro j hj M hi
    obtain rfl : j = 256 := by omega
    exact exec_for (pv_cond2 hT hi.ca m₁) (fun h1 => by simp at h1) fun _ => hk M hi
  | succ n ih =>
    intro j hj M hi
    have hj255 : j ≤ 255 := by omega
    refine exec_for (pv_cond2 hT hi.ca m₁) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    -- `sum = sum * 33u + blend(…);`
    refine only_exprS.exec ?_
    have hargs : ∀ x ∈ [j, u32 (255 + 2 ^ 32 - j), j / 2, 17, 34, 51, j], x < 2 ^ 32 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try unfold u32) <;> omega
    have hcs := blendCallee hL E log (a := mA u b) rfl hargs (es := blend2Args lb) rfl
    have hbl : ∀ M', Keeps M M' → MemOK M' → BlendBlock u bb M' := fun M' hk' _ => by
      obtain ⟨blk, hb, ha, hkd⟩ := hi.bl
      exact ⟨blk, hk'.blocks_of hi.ok.fresh hb, ha, hkd⟩
    have hasg : AsgVar (mX L u b) M (lvU "sum" ls[0]!) (b + 1) 4 false 4 :=
      ⟨⟨.local "sum", tU, ls[0]!, rfl, mA_sum u b, rfl, declVol_mA (.inr rfl), access_tU hT⟩,
        cellAt_of_cellVal hi.cs⟩
    refine (exec_asgCall notAsm_discard hcs hbl hi.ok (fun x b' h => hi.refBlock_lt hL.globals h) hasg
      (show refBlock (mX L u b) (.global "blend" none) = some bb from hL.resolve) (pv_blend2 hT hi.ca hj255 lb) rfl
      (pv_sum33 hT hi.cs lm) (intArith_sumStep (sumAfter j) j)).bind ?_
    rintro _ ⟨M₁, fp, hk₁, hok₁, rfl⟩
    have hi₁ := (hi.keeps hk₁ hok₁).storeS hlt (sumStep_lt (sumAfter j) j)
    refine only_discardV.exec ?_
    -- `a++`
    have hinc : Inc (mX L u b) (storeMem M₁ (b + 1) 4 (sumStep (sumAfter j) j)) (lvU "a" m₂[0]!) true
        (.unsigned 32) tU b 4 false 4 (j : Int) ((j : Int) + 1) .uint :=
      ⟨⟨.local "a", tU, m₂[0]!, rfl, mA_a u b, rfl, declVol_mA (.inl rfl), access_tU hT, rfl⟩, hi₁.ca,
        ⟨.uint, false, 32, rfl, rfl, by
          simp only [convInt, hT]
          show some (((j : Int) % 2 ^ 32 + 1) % 2 ^ 32) = some ((j : Int) + 1)
          congr 1; omega⟩⟩
    refine exec_nullForIncDec hinc ?_
    have hc1 : convInt L.target .uint ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by
      simp only [convInt, hT]
      show ((j : Int) + 1) % 2 ^ 32 = _
      push_cast; omega
    rw [hc1]
    exact ih (j + 1) (by omega) _ (by rw [sumAfter_succ]; exact hi₁.storeA hlt (x' := j + 1) (by omega))
end

end TrackerTheorems.Rgb
