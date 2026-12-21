/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftFrame
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Heapsort.Heap

/-!
# `sift` sifts the record at `i` down

`siftSpecOK`: `sift`'s specification (`SiftSpec`) holds at every link
with `SiftLink`. The proof is by a loop invariant (`sift_loop`, by
induction on `n - i`): at the head of the loop, the heap holds some `a`
and `i` holds some `i'` with `siftL a i' n = siftL a₀ i₀ n`, the records
of `a` fitting `unsigned` (`Fits`), the memory `SFrame`. A pass
(`sift_pass`) declares `c` and `t` (`allocLocals_memOK`), sets `c` to
`2 * i + 1` and `t` to zeros (`exec_initZeros`, C17 6.7.9p21), returns
if `c >= n` (then `siftL` stops: `siftL_stop`), moves `c` to the right
child if that one exists and has the larger key (`c++`; `child`), returns
if `heap[i]`'s key is at least `heap[c]`'s (`siftL_stop'`), and
otherwise exchanges the two records through `t` (`exec_swapRecs`) and
sets `i = c` (`siftL_step`); at the end of the block `c` and `t` die
(`PFrame.close`), and the loop goes on. At each `return` the memory left,
once the scopes die, keeps the caller's with the heap holding `siftL a₀
i₀ n` (`PFrame.ret`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The specification's steps -/

theorem siftL_stop {a : Arr} {i n : Nat} (h : ¬ 2 * i + 1 < n) : siftL a i n = a := by
  rw [siftL]; simp [h]

theorem siftL_stop' {a : Arr} {i n : Nat} (h : 2 * i + 1 < n) (hk : (a (child a i n)).1 ≤ (a i).1) :
    siftL a i n = a := by
  rw [siftL]; simp [h, hk]

theorem siftL_step {a : Arr} {i n : Nat} (h : 2 * i + 1 < n) (hk : ¬ (a (child a i n)).1 ≤ (a i).1) :
    siftL a i n = siftL (swapA a i (child a i n)) (child a i n) n := by
  rw [siftL]; simp [h, hk]

theorem Fits.swapA {a : Arr} (h : Fits a) {i j : Nat} (hi : i < 5000) (hj : j < 5000) : Fits (swapA a i j) := by
  intro k hk
  simp only [TrackerTheorems.Heapsort.swapA]
  split
  · exact h j hj
  · split
    · exact h i hi
    · exact h k hk

/-! ### The loop body's statements -/

/-- The loop body's statements after `c` has its final value: the test
of the keys, the exchange, and `i = c`. -/
abbrev siftTail (lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos) : List Stmt :=
  [.ite (geKeys li' lc' lk) (.ret none) .null,
    .expr (asgRec (lvT la[0]!) (heapE (rdI "i" la[1]! la[2]!) lh₁) la[3]! la[4]!),
    .expr (asgRec (heapE (rdI "i" lb[0]! lb[1]!) lh₂) (heapE (rdI "c" lb[2]! lb[3]!) lh₃) lb[4]! lb[5]!),
    .expr (asgRec (heapE (rdI "c" ld[0]! ld[1]!) lh₄) (lvT ld[2]!) ld[3]! ld[4]!),
    .expr (asgIC le)]

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bs bh : Nat}

/-- **The end of a pass**, from the test of the keys, `c` holding the
child `child a i n`: a `return` if the record at `i` is not smaller,
otherwise the exchange, `i = c`, and the next pass (`hnext`). -/
theorem sift_tail (hL : SiftLink L u bs bh) {m : Mem} (hB : SBase m bh) {n : Nat} (hn5 : n ≤ 5000)
    {R : Arr} {stk : List Frame} {K : Cont} (hK : K.scopes = List.range' m.next 2) {body : Stmt}
    {lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos}
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = siftDecl → KeepsP (heapSet m bh R) (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret .void k a' stk m₂))
    {i : Nat} {a : Arr} {A : Act} {F M P W : Mem}
    (hnext : ∀ A' F' M', SA u m.next A' → SFrame m bh (swapA a i (child a i n)) (child a i n) n F' M' →
      Exec L E log Q (.stmt (.for none none body .none) K A' stk M'))
    (h2 : 2 * i + 1 < n) (hfit : Fits a) (hR : siftL a i n = R) (hA : SA u m.next A)
    (hP : PFrame m bh a i n F M P W) (hcC : cellVal W M.next 4 true 4 = some ((child a i n : Nat) : Int)) :
    Exec L E log Q (.stmt .null (.seq (siftTail lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le)
      (.endBlock (List.range' M.next 2) (.loopFor none none body .none K))) (siftIAct A M.next) stk W) := by
  have hT := hL.target
  have hA' := hA.inner M.next
  have hX := hA'.heapCtx hL
  have hcn : child a i n < n := child_lt h2
  have hc5 : child a i n < 5000 := by omega
  have hi5 : i < 5000 := by omega
  have hic : i ≠ child a i n := Nat.ne_of_lt (lt_child a i n)
  have hmn := hP.mnext
  have hbh := hB.lt
  refine exec_nullSeq (exec_ite (pureVal_geKeys hL hA' (hP.heap hB) hfit siftIAct_c hP.ci hcC hi5 hc5 li' lc' lk)
    (fun h1 => ?_) (fun h0 => exec_nullSeq ?_))
  · -- `return;`: the record at `i` is not smaller than its child's
    have hk' : (a (child a i n)).1 ≤ (a i).1 := by
      by_cases h : (a (child a i n)).1 ≤ (a i).1
      · exact h
      · simp [h] at h1
    refine only_retNone.exec (hk _ _ _ hA'.fn ?_ ?_)
    · simp only [Cont.scopes, hK]
      rw [← hR, siftL_stop' h2 hk']; exact (hP.ret hB).1
    · simp only [Cont.scopes, hK]; exact (hP.ret hB).2
  · -- the exchange
    have hk' : ¬ (a (child a i n)).1 ≤ (a i).1 := fun h => by simp [h] at h0
    refine exec_swapRecs hX (hP.heap hB) siftIAct_t (hA'.declVol (by simp)) (by bomega) (slotAt_of_cellAt hP.ct)
      hi5 hc5 hic (fun M' hS => ?_) (fun M' hS => ?_) (fun M' hS => ?_) (fun M' hS => ?_) ?_
    · rw [pureVal_rdLocal_sameBut hS hA'.i (by bomega) (by bomega)]
      exact pureVal_rdI hT hA' (.inl rfl) hA'.i hP.ci _ _
    · rw [pureVal_rdLocal_sameBut hS hA'.i (by bomega) (by bomega)]
      exact pureVal_rdI hT hA' (.inl rfl) hA'.i hP.ci _ _
    · rw [pureVal_rdLocal_sameBut hS siftIAct_c (by bomega) (by bomega)]
      exact pureVal_rdI hT hA' (.inr (.inr rfl)) siftIAct_c hcC _ _
    · rw [pureVal_rdLocal_sameBut hS siftIAct_c (by bomega) (by bomega)]
      exact pureVal_rdI hT hA' (.inr (.inr rfl)) siftIAct_c hcC _ _
    -- `i = c;`
    have hP₁ := (hP.setNew (.inr rfl) 0 (recBytes (a i))).heapSetW hB (swapA a i (child a i n))
    have hcC₁ : cellVal (swapMem W (M.next + 1) bh a i (child a i n)) M.next 4 true 4 =
        some ((child a i n : Nat) : Int) := by
      rw [swapMem, heapSet, cellVal_eqB (setMem_blocks_ne (by bomega)), cellVal_eqB (setMem_blocks_ne (by bomega)), hcC]
    refine exec_nullSeq (exec_assignStmt ⟨⟨.local "i", tInt, le[0]!, rfl, by simp [refBlock, hA'.i], rfl,
      hA'.declVol (by simp), access_tInt hT⟩, cellAt_of_cellVal hP₁.ci,
      pureVal_rdI hT hA' (.inr (.inr rfl)) siftIAct_c hcC₁ _ _⟩ (exec_nullSeqEnd (exec_nullEnd ?_)))
    have hP₂ := hP₁.storeI (child a i n) (by omega)
    have hcl := hP₂.close
    have e : (VerifiedCC.Logic.storeMem (heapSet M bh (swapA a i (child a i n))) m.next 4
        ((child a i n : Nat) : Int)).next = M.next := by rw [storeMem_next, heapSet, setMem_next]
    rw [e] at hcl
    exact exec_nullFor (hnext _ _ _ hA' hcl)
end

end TrackerTheorems.Heapsort
