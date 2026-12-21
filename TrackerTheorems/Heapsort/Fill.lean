/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainInv

/-!
# `main`'s fill loop

    for (i = 0; i < N; i++) {
      seed = (seed * 1103515245UL + 12345UL) & 0x7fffffffUL;
      heap[i].key = (unsigned)(seed >> 16) % 1000u;
      heap[i].serial = (unsigned)i;
    }

It makes no call, so it is a silent segment (`Exec`). By induction on
the passes left (`fill_spec`), with `MInv` for `seed` holding
`seedPre j` (the generator's state after `j` steps from `2463534242`),
`i` holding `j`, and the heap holding `fillA j`: the records `initL k`
below `j`, zeros from `j` to 5000. Each pass steps the state to
`seedAt j` (`mpv_seedRhs`), writes the key of `initL j` into
`heap[j].key` (`mpv_keyRhs`, `MInv.setKey`) and `j` into
`heap[j].serial` (`mpv_serRhs`, `MInv.setSerial`), then `i++`.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The generator's state before pass `j`: its seed, then `seedAt (j - 1)`. -/
def seedPre : Nat → Nat
  | 0 => 2463534242
  | j + 1 => seedAt j

theorem seedAt_eq (j : Nat) : seedAt j = lcgNext (seedPre j) := by
  cases j <;> rfl

theorem lcgNext_lt (x : Nat) : lcgNext x < 2 ^ 31 := Nat.mod_lt _ (by decide)

theorem seedPre_lt (j : Nat) : seedPre j < 2 ^ 32 := by
  cases j with
  | zero => decide
  | succ j => have := lcgNext_lt (seedPre j); rw [seedPre, seedAt_eq]; omega

/-- The records after `j` passes: `initL k` below `j`, zeros from `j`
to 5000 (and `initL k` past it, which no read sees). -/
def fillA (j : Nat) : Arr := fun k => if k < j then initL k else if k < 5000 then (0, 0) else initL k

theorem fillA_zero : ∀ k, k < 5000 → zeroA k = fillA 0 k := by
  intro k hk; simp [fillA, zeroA]; omega

theorem fillA_full : fillA 5000 = initL := by
  funext k; unfold fillA; split <;> simp_all

theorem fillA_step {j : Nat} (hj : j < 5000) :
    updA (updA (fillA j) j ((initL j).1, (fillA j j).2)) j
      (((updA (fillA j) j ((initL j).1, (fillA j j).2)) j).1, j) = fillA (j + 1) := by
  funext k
  simp only [updA, fillA]
  by_cases e : k = j
  · subst e; simp [initL]
  · simp only [e, ↓reduceIte]
    by_cases h1 : k < j
    · simp [h1, show k < j + 1 by omega]
    · simp [h1, show ¬ k < j + 1 by omega]

theorem fits_fillA (j : Nat) : Fits (fillA j) := by
  intro k hk
  unfold fillA
  split
  · exact ⟨by have := initL_key_lt k; omega, by rw [initL_serial]; omega⟩
  · simp

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {u bp bc bs bh : Nat} {b : BlockId} {A : Act}
  {stk : List Frame} {K : Cont} {Q : State → Prop}
  {lc ls lh₁ lk lh₂ lsr : List SrcPos} {l₁ l₂ : SrcPos}

/-- **`main`'s fill loop**, after `j` passes, makes the rest of them and
reaches the continuation (`hk`) with `seed` holding `seedPre 5000`, `i`
holding 5000, and the heap holding `initL`. -/
theorem fill_spec (hL : SiftLink L u bs bh) (hA : MA u b A) {sr sm : Nat} {n : Option Int}
    (hk : ∀ M, MInv L E u bp bc bs bh b (seedPre 5000) sr sm 5000 n initL M →
      Exec L E log Q (.stmt .null K A stk M)) :
    ∀ k j, j + k = 5000 → ∀ M, MInv L E u bp bc bs bh b (seedPre j) sr sm j n (fillA j) M →
      Exec L E log Q (.stmt (fillFor lc ls lh₁ lk lh₂ lsr l₁ l₂) K A stk M) := by
  have hT := hL.target
  have hX : HeapCtx ⟨L, A⟩ bh := hA.heapCtx hL
  intro k
  induction k with
  | zero =>
    intro j hj M hi
    obtain rfl : j = 5000 := by omega
    refine exec_for (mpv_cmpI hT hA .lt (.inl rfl) hA.i hi.ci 5000 _) (fun h1 => absurd (cmp10_eq (cmpNum_lt_f (show ¬ (((5000 : Nat) : Int) < 5000) by omega))) h1) fun _ => ?_
    rw [fillA_full] at hi; exact hk M hi
  | succ k ih =>
    intro j hj M hi
    have hj' : j < 5000 := by omega
    refine exec_for (mpv_cmpI hT hA .lt (.inl rfl) hA.i hi.ci 5000 _) (fun _ => ?_)
      (fun h0 => absurd h0 (cmp10_ne (cmpNum_lt_t (show (j : Int) < 5000 by omega))))
    refine exec_block_nil (exec_nullSeq ?_)
    -- `seed = ...;`
    have hx := seedPre_lt j
    refine exec_assignStmt (v := (lcgNext (seedPre j) : Int))
      ⟨⟨.local "seed", tULong, ls[0]!, rfl, hA.seed, rfl, hA.declVol (by simp), access_ulong hT⟩,
        cellAt_of_cellVal hi.cx, mpv_seedRhs hT hA hi.cx ls⟩ (exec_nullSeq ?_)
    rw [← seedAt_eq]
    have hi₁ := hi.storeSeed (x' := seedAt j) (by have := lcgNext_lt (seedPre j); rw [seedAt_eq]; omega)
    have hs31 : seedAt j < 2 ^ 31 := by rw [seedAt_eq]; exact lcgNext_lt _
    -- `heap[i].key = ...;`
    have hrd : ∀ l₁ l₂, pureVal ⟨L, A⟩ (storeMem M b 8 (seedAt j)) (rdI "i" l₁ l₂) = some (j : Int) :=
      fun l₁ l₂ => mpv_rdI hT hA (.inl rfl) hA.i hi₁.ci l₁ l₂
    have hkey : (initL j).1 = seedAt j / 65536 % 1000 := rfl
    refine exec_assignLStmt (asgL_int (locVal_keyH hX hi₁.hh (hrd _ _) hj' _ _ _)
      (volFree_memberH hX _ _ (by decide) _ _) rfl (access_uint hT)
      (by have := hi₁.hh.slot hj' 0 (.inl rfl); rwa [Nat.add_zero] at this)
      (mpv_keyRhs hT hA hs31 hi₁.cx lk)) (exec_nullSeq ?_)
    rw [← hkey]
    have hi₂ := hi₁.setKey hj' (v := (initL j).1) (by have := initL_key_lt j; omega)
    -- `heap[i].serial = ...;`
    have hrd₂ : ∀ l₁ l₂, pureVal ⟨L, A⟩ _ (rdI "i" l₁ l₂) = some (j : Int) :=
      fun l₁ l₂ => mpv_rdI hT hA (.inl rfl) hA.i hi₂.ci l₁ l₂
    refine exec_assignLStmt (asgL_int (locVal_serialH hX hi₂.hh (hrd₂ _ _) hj' _ _ _)
      (volFree_memberH hX _ _ (by decide) _ _) rfl (access_uint hT) (hi₂.hh.slot hj' 4 (.inr rfl))
      (mpv_serRhs hT hA (by omega) hi₂.ci lsr)) ?_
    have hi₃ := hi₂.setSerial hj' (v := j) (by omega)
    rw [fillA_step hj'] at hi₃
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
    have := hi₃.storeI (i' := ((j + 1 : Nat) : Int)) (by omega) (by omega)
    rw [show seedAt j = seedPre (j + 1) from rfl] at this
    exact ih (j + 1) (by omega) _ this
end

end TrackerTheorems.Heapsort
