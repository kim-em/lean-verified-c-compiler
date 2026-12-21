/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainInv
import TrackerTheorems.Heapsort.Text

/-!
# `main`'s check loop

    for (i = 0; i < N; i++) {
      if (i > 0 && heap[i - 1].key > heap[i].key)
        return 1;
      serials += heap[i].serial;
      sum = (sum * 31u + heap[i].key) & 0xffffffffUL;
    }

It makes no call, so it is a silent segment (`Exec`). By induction on
the passes left (`check_spec`), with `MInv` for the heap holding
`sorted`, `serials` holding `serialsUpTo sorted j`, `sum` holding
`fpUpTo sorted j`, and `i` holding `j`. The test never holds: the keys
of `sorted` do not decrease (`sorted_le`), so `return 1` is never
reached (`mcv_chkE`, `exec_iteC`; the test's evaluation may record
comparisons, `MInv.observed`). `serials` gains the serial, below `2 ^ 64`
(`sorted_serialsUpTo_le`), and `sum` takes one step of the fingerprint
(`mpv_sumRhs`). It ends with `serialSum` and `fingerprint`.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem serialsUpTo_lt {j : Nat} (hj : j ≤ 5000) : serialsUpTo sorted j < 2 ^ 64 := by
  have := sorted_serialsUpTo_le j hj; omega

theorem fits_sorted : Fits sorted := fun j hj =>
  ⟨by have := sorted_key_lt j hj; omega, by have := sorted_serial_lt j hj; omega⟩

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bp bc bs bh : Nat} {b : BlockId} {A : Act}
  {stk : List Frame} {K : Cont} {Q : State → Prop}
  {lc : List SrcPos} {l₁ l₂ : SrcPos} {lk lh₁ lh₂ : List SrcPos} {lr : SrcPos} {la lh₃ lm lh₄ : List SrcPos}

/-- **`main`'s check loop**, after `j` passes, makes the rest of them,
never returning, and reaches the continuation (`hk`) with `serials`
holding `serialSum`, `sum` holding `fingerprint` and `i` holding 5000. -/
theorem check_spec (hL : SiftLink L u bs bh) (hA : MA u b A) {x : Nat} {n : Option Int}
    (hk : ∀ M, MInv L E u bp bc bs bh b x serialSum fingerprint 5000 n sorted M →
      Exec L E log Q (.stmt .null K A stk M)) :
    ∀ k j, j + k = 5000 → ∀ M,
      MInv L E u bp bc bs bh b x (serialsUpTo sorted j) (fpUpTo sorted j) j n sorted M →
      Exec L E log Q (.stmt (checkFor lc l₁ l₂ lk lh₁ lh₂ lr la lh₃ lm lh₄) K A stk M) := by
  have hT := hL.target
  intro k
  induction k with
  | zero =>
    intro j hj M hi
    obtain rfl : j = 5000 := by omega
    exact exec_for (mpv_cmpI hT hA .lt (.inl rfl) hA.i hi.ci 5000 _)
      (fun h1 => absurd (cmp10_eq (cmpNum_lt_f (show ¬ (((5000 : Nat) : Int) < 5000) by omega))) h1)
      fun _ => hk M hi
  | succ k ih =>
    intro j hj M hi
    have hj' : j < 5000 := by omega
    refine exec_for (mpv_cmpI hT hA .lt (.inl rfl) hA.i hi.ci 5000 _) (fun _ => ?_)
      (fun h0 => absurd h0 (cmp10_ne (cmpNum_lt_t (show (j : Int) < 5000 by omega))))
    refine exec_block_nil (exec_nullSeq ?_)
    -- `if (i > 0 && heap[i - 1].key > heap[i].key) return 1;`
    have hno : ¬ (0 < j ∧ (sorted j).1 < (sorted (j - 1)).1) := fun ⟨h0, hlt⟩ =>
      absurd (sorted_le j h0 hj') (by omega)
    refine exec_iteC (mcv_chkE hL hA hi.hh hi.fits hi.ci hj' lk lh₁ lh₂)
      (fun _ _ h => absurd (by simp [hno]) h) fun M₁ ho _ => exec_nullSeq ?_
    have hi₁ := hi.observed ho
    -- `serials += heap[i].serial;`
    have hs₀ := serialsUpTo_lt (show j ≤ 5000 by omega)
    have hs₁ := serialsUpTo_lt (show j + 1 ≤ 5000 by omega)
    have hsum : serialsUpTo sorted j + (sorted j).2 < 2 ^ 64 := by simpa [serialsUpTo] using hs₁
    have hcpd : Cpd ⟨L, A⟩ M₁ (lvUL "serials" la[0]!) (toUL (serE (rdI "i" la[1]! la[2]!) lh₃) la[3]!) .add
        (.unsigned 64) tULong .usualArith .assign (b + 1) 8 false 8 ((serialsUpTo sorted j : Nat) : Int)
        ((sorted j).2 : Int) ((serialsUpTo sorted (j + 1) : Nat) : Int) .ulong :=
      ⟨⟨.local "serials", tULong, la[0]!, rfl, hA.serials, rfl, hA.declVol (by simp), access_ulong hT, rfl⟩, hi₁.csr,
        mpv_serUL hL hA hi₁.hh hi₁.fits hi₁.ci hj' _ _ _ _, ⟨rfl, rfl⟩,
        ⟨.ulong, false, 64, rfl, rfl, by
          rw [convInt_ulong hT (by omega) (by omega), intArith_add_u64, Nat.mod_eq_of_lt hsum]; rfl⟩⟩
    refine exec_compoundStmt hcpd (exec_nullSeq ?_)
    rw [convInt_ulong hT (by omega) (by omega)]
    have hi₂ := hi₁.storeSerials hs₁
    -- `sum = (sum * 31u + heap[i].key) & 0xffffffffUL;`
    have hfp : fpUpTo sorted (j + 1) = fpStep (fpUpTo sorted j) (sorted j).1 := rfl
    refine exec_assignStmt (v := (fpUpTo sorted (j + 1) : Int))
      ⟨⟨.local "sum", tULong, lm[0]!, rfl, hA.sum, rfl, hA.declVol (by simp), access_ulong hT⟩,
        cellAt_of_cellVal hi₂.csm, by rw [hfp]; exact mpv_sumRhs hL hA hi₂.hh hi₂.fits hi₂.csm hi₂.ci hj' lm lh₄⟩ ?_
    have hi₃ := hi₂.storeSum (sm' := fpUpTo sorted (j + 1)) (by have := fpUpTo_lt sorted (j + 1); omega)
    -- `i++`
    have hinc : Inc ⟨L, A⟩ _ (.mk (.var (.local "i")) tInt .lvalue l₁) true (.signed 32) tInt (b + 3) 4 true 4
        (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, l₁, rfl, hA.i, rfl, hA.declVol (by simp), access_int hT, rfl⟩, hi₃.ci,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc ?_))
    have hc1 : convInt L.target .int ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by
      rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl
    rw [hc1]
    exact ih (j + 1) (by omega) _ (hi₃.storeI (i' := ((j + 1 : Nat) : Int)) (by omega) (by omega))
end

end TrackerTheorems.Heapsort
