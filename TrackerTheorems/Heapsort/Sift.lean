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
    (hnext : 2 * i + 1 < n → ¬ (a (child a i n)).1 ≤ (a i).1 → ∀ A' F' M', SA u m.next A' →
      SFrame m bh (swapA a i (child a i n)) (child a i n) n F' M' →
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
    exact exec_nullFor (hnext h2 hk' _ _ _ hA' hcl)
/-- `0` converted to `unsigned` by assignment. -/
theorem pureVal_cvU0 {A : Act} {M : Mem} (hT : L.target = Target.x86_64_linux) (l₀ l₁ : SrcPos) :
    pureVal ⟨L, A⟩ M (.mk (.conv .assign (cI 0 l₀) false false) tUInt .rvalue l₁) = some 0 := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [hT]; rfl

/-- **A pass of `sift`'s loop**, from its head (`SFrame`), `i < n`: a
`return` at `c >= n` or at the test of the keys, otherwise the end of
the pass and the next one (`hnext`). -/
theorem sift_pass (hL : SiftLink L u bs bh) {m : Mem} (hB : SBase m bh) {n : Nat} (hn5 : n ≤ 5000)
    {R : Arr} {stk : List Frame} {K : Cont} (hK : K.scopes = List.range' m.next 2)
    {lc lt lg l₁ lr lr' : List SrcPos} {l₂ l₃ : SrcPos} {lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos}
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = siftDecl → KeepsP (heapSet m bh R) (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret .void k a' stk m₂))
    {i : Nat} {a : Arr} {A : Act} {F M : Mem}
    (hnext : 2 * i + 1 < n → ¬ (a (child a i n)).1 ≤ (a i).1 → ∀ A' F' M', SA u m.next A' →
      SFrame m bh (swapA a i (child a i n)) (child a i n) n F' M' →
      Exec L E log Q (.stmt (.for none none
        (siftLoopBody lc lt lg l₁ lr lr' l₂ l₃ lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le) .none) K A' stk M'))
    (hin : i < n) (hfit : Fits a) (hR : siftL a i n = R) (hA : SA u m.next A) (hF : SFrame m bh a i n F M) :
    Exec L E log Q (.stmt (.for none none
      (siftLoopBody lc lt lg l₁ lr lr' l₂ l₃ lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le) .none) K A stk M) := by
  have hT := hL.target
  have hC : L.comps A.unit = program.composites := by rw [hA.unit]; exact hL.comps
  have hcI := sLV_int hT (x := "c") (.inr (.inr rfl))
  refine exec_forNone ?_
  -- The body's block: `c` and `t` allocated.
  have hloc : ∀ x ∈ ["c", "t"], ∃ lv n al, A.localVar x = some lv ∧ LocalObj L.target (L.comps A.unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 4, 4, hA.lv_eq (by simp), hcI.obj.local _⟩
    · exact ⟨_, 8, 4, hA.lv_eq (by simp), sLV_t_obj hT hC⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hF.ok
  have hcc₁ : CellAt M₁ M.next 4 4 := by simpa using hc₁ 0 (by decide) (hA.lv_eq (by simp)) (hcI.obj.local _)
  have hct₁ : CellAt M₁ (M.next + 1) 8 4 := by simpa using hc₁ 1 (by decide) (hA.lv_eq (by simp)) (sLV_t_obj hT hC)
  refine exec_block hal (exec_nullSeq ?_)
  have hA' := hA.inner M.next
  have hP₁ := PFrame.start hF hp₁ hok₁ hcc₁ hct₁
  have hi5 : i < 5000 := by omega
  -- `int c = 2 * i + 1;`
  refine exec_initInt siftIAct_c (hA'.lv_eq (by simp)) hcI hcc₁ (pureVal_initCE hT hA' hP₁.ci hi5 lc) (exec_nullSeq ?_)
  have hP₂ := hP₁.storeC ((2 * i + 1 : Nat) : Int)
  have hc₂ : cellVal (storeMem M₁ M.next 4 ((2 * i + 1 : Nat) : Int)) M.next 4 true 4 =
      some ((2 * i + 1 : Nat) : Int) := by
    rw [cellVal_storeMem' hcc₁, hcI.wrap (by simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega)]
  -- `struct rec t = { 0, 0 };`
  have hct₂ := hP₂.ct
  obtain ⟨blkt, hbt, hokt⟩ := hct₂
  have hok' : ∀ off, 4 ∣ off → off + 4 ≤ 8 → ReadOK blkt off 4 4 := fun off h4 hle =>
    ⟨by decide, hokt.2.1, by simp [Block.isObject, hokt.2.2.1], by have := hokt.2.2.2.1; omega, hokt.2.2.2.2.1, h4,
      by decide, hokt.2.2.2.2.2.2⟩
  have hC' : L.comps (siftIAct A M.next).unit = program.composites := by rw [hA'.unit]; exact hL.comps
  refine exec_initZeros (b := M.next + 1) siftIAct_t (hA'.lv_eq (by simp)) rfl (by simp) rfl
    (by rw [hC', hT]; rfl) hbt hokt.2.1 hokt.2.2.2.1 ?_ (exec_nullSeq ?_)
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl
    · exact .inr ⟨_, _, rfl, ⟨0, tUInt, 4, false, 4, by rw [hC', hT]; rfl, by rw [hC', hT]; rfl, rfl,
        access_tUInt hT, hok' 0 (by decide) (by decide), by decide⟩, pureVal_cvU0 hT _ _⟩
    · exact .inr ⟨_, _, rfl, ⟨4, tUInt, 4, false, 4, by rw [hC', hT]; rfl, by rw [hC', hT]; rfl, rfl,
        access_tUInt hT, hok' 4 (by decide) (by decide), by decide⟩, pureVal_cvU0 hT _ _⟩
  have hP₃ := hP₂.setNew (.inr rfl) 0 (zeroBytes 8)
  have hc₃ : cellVal (setMem (storeMem M₁ M.next 4 ((2 * i + 1 : Nat) : Int)) (M.next + 1) 0 (zeroBytes 8))
      M.next 4 true 4 = some ((2 * i + 1 : Nat) : Int) := by
    rw [cellVal_eqB (setMem_blocks_ne (by bomega)), hc₂]
  -- `if (c >= n) return;`
  refine exec_ite (pureVal_geCN hT hA' siftIAct_c hc₃ hP₃.cn lg) (fun h1 => ?_) (fun h0 => exec_nullSeq ?_)
  · have hs : ¬ 2 * i + 1 < n := by
      intro h
      simp at h1; omega
    refine only_retNone.exec (hk _ _ _ hA'.fn ?_ ?_)
    · simp only [Cont.scopes, hK]
      rw [← hR, siftL_stop hs]; exact (hP₃.ret hB).1
    · simp only [Cont.scopes, hK]; exact (hP₃.ret hB).2
  have h2 : 2 * i + 1 < n := by simp at h0; omega
  -- `if (c + 1 < n && heap[c + 1].key > heap[c].key) c++;`
  refine exec_iteC (condVal_rightE hL hA' (hP₃.heap hB) hfit siftIAct_c hc₃ hP₃.cn h2 hn5 l₁ lr lr')
    (fun M₄ ho h1 => ?_) (fun M₄ ho h0' => ?_)
  · have hP₄ := hP₃.observed ho
    have hc₄ : cellVal M₄ M.next 4 true 4 = some ((2 * i + 1 : Nat) : Int) := by rw [ho.cellVal_eq]; exact hc₃
    have hcond : 2 * i + 2 < n ∧ (a (2 * i + 1)).1 < (a (2 * i + 2)).1 := by
      split at h1
      · rename_i h
        have e : 2 * i + 1 + 1 = 2 * i + 2 := by omega
        rw [e] at h; exact h
      · exact absurd rfl h1
    have hch : child a i n = 2 * i + 2 := by unfold child; simp [hcond]
    refine exec_incDecStmt (b := M.next) (r := ((2 * i + 1 : Nat) : Int) + 1)
      ⟨⟨.local "c", tInt, l₂, rfl, by simp [refBlock, siftIAct_c], rfl, hA'.declVol (by simp), access_tInt hT, rfl⟩,
        hc₄, .int, true, 32, rfl, rfl, ?_⟩ ?_
    · rw [convInt_int' hT (by omega) (by omega)]
      exact intArith_add_signed (w := 32) ⟨by omega, by omega⟩
    have hP₅ := hP₄.storeC (convInt L.target .int (((2 * i + 1 : Nat) : Int) + 1))
    have hc₅ : cellVal (storeMem M₄ M.next 4 (convInt L.target .int (((2 * i + 1 : Nat) : Int) + 1))) M.next 4 true 4 =
        some ((child a i n : Nat) : Int) := by
      rw [cellVal_storeMem' hP₄.cc, convInt_int' hT (by omega) (by omega), hcI.wrap (by simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega),
        hch]
      simp only [Option.some.injEq]; push_cast; omega
    exact sift_tail hL hB hn5 hK hk hnext h2 hfit hR hA hP₅ hc₅
  · have hcond : ¬ (2 * i + 2 < n ∧ (a (2 * i + 1)).1 < (a (2 * i + 2)).1) := by
      intro h
      have e : 2 * i + 1 + 1 = 2 * i + 2 := by omega
      have : 2 * i + 1 + 1 < n ∧ (a (2 * i + 1)).1 < (a (2 * i + 1 + 1)).1 := by rw [e]; exact h
      simp [this] at h0'
    have hch : child a i n = 2 * i + 1 := by unfold child; simp only [hcond, ↓reduceIte]
    exact sift_tail hL hB hn5 hK hk hnext h2 hfit hR hA (hP₃.observed ho)
      (by rw [ho.cellVal_eq, hch]; exact hc₃)
/-- **`sift`'s loop** (module documentation), by induction on a bound
`d` of `n - i`. -/
theorem sift_loop (hL : SiftLink L u bs bh) {m : Mem} (hB : SBase m bh) {n : Nat} (hn5 : n ≤ 5000)
    {R : Arr} {stk : List Frame} {K : Cont} (hK : K.scopes = List.range' m.next 2)
    {lc lt lg l₁ lr lr' : List SrcPos} {l₂ l₃ : SrcPos} {lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos}
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = siftDecl → KeepsP (heapSet m bh R) (m₂.freeAll k.scopes) →
      MemOK (m₂.freeAll k.scopes) → Exec L E log Q (.ret .void k a' stk m₂)) :
    ∀ d i (a : Arr) (A : Act) (F M : Mem), n - i ≤ d → i < n → Fits a → siftL a i n = R → SA u m.next A →
      SFrame m bh a i n F M → Exec L E log Q (.stmt (.for none none
        (siftLoopBody lc lt lg l₁ lr lr' l₂ l₃ lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le) .none) K A stk M) := by
  intro d
  induction d with
  | zero => intro i a A F M hd hin; omega
  | succ d ih =>
    intro i a A F M hd hin hfit hR hA hF
    refine sift_pass hL hB hn5 hK hk (fun h2 hk' A' F' M' hA' hF' => ?_) hin hfit hR hA hF
    have hc := lt_child a i n
    have hcn := child_lt (a := a) h2
    exact ih _ _ A' F' M' (by omega) hcn (hfit.swapA (by omega) (by omega)) (by rw [← siftL_step h2 hk']; exact hR) hA' hF'
end

/-! ### The specification -/

section
variable {L : Linked} {u : Nat}

theorem siftArgs_fit (hT : L.target = Target.x86_64_linux) {i n : Nat} (hn : n ≤ 5000) (hi : i < n) :
    ArgsFit L.target siftBody.params.toList [.int i, .int n] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := siftBody_params
  rw [he, hT]
  exact .int h₁ (by simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega)
    (.int h₂ (by simp only [VerifiedCC.Logic.Fits, ↓reduceIte]; omega) .nil)

/-- **`sift`'s entry**: the head of its loop, the parameters `i` and `n`
holding the arguments, the heap holding `a` (`HeapHolds.heapSet_eq`). -/
theorem siftEntry_frame (hT : L.target = Target.x86_64_linux) {m : Mem} {bh : BlockId} {a : Arr} (hok : MemOK m)
    (hH : HeapHolds bh m a) {i n : Nat} (hn : n ≤ 5000) (hi : i < n) :
    SFrame m bh a i n (siftEntry L u m i n) (siftEntry L u m i n) := by
  have hf := siftArgs_fit hT hn hi
  have hok' : MemOK (siftEntry L u m i n) := MemOK.pushArgs hf hok
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := siftBody_params
  have hf' : ArgsFit L.target [p₁, p₂] [.int i, .int n] := he ▸ hf
  refine ⟨?_, KeepsP.refl hok'.fresh, hok', ?_, ?_⟩
  · rw [hH.heapSet_eq]; exact pushArgs_pushed hf m
  · have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := i) rfl (n := 4) (sg := true) (hT ▸ h₁)
    simp only [siftEntry, he]
    simpa using this
  · have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := n) rfl (n := 4) (sg := true) (hT ▸ h₂)
    simp only [siftEntry, he]
    simpa using this
end

/-- **`sift`'s specification holds at every link with `SiftLink`.** -/
theorem siftSpecOK : SiftSpecOK := by
  intro L E u bs bh hL Q a i n hin hn5 hfit m log stk hok hH hk
  have hT := hL.target
  have hbh : bh < m.next := by
    obtain ⟨blk, hb, -⟩ := hH
    exact Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at hb; cases hb
  have hB : SBase m bh := ⟨hok, ⟨a, hH⟩, hbh⟩
  obtain ⟨lc, lt, lg, l₁, lr, lr', l₂, l₃, lk, li', lc', la, lh₁, lb, lh₂, lh₃, ld, lh₄, le, hbody⟩ := siftBody_body
  rw [hbody]
  refine exec_block_nil (exec_nullSeq ?_)
  exact sift_loop hL hB hn5 (by simp [Cont.scopes]) hk (n - i) i a _ _ _ (Nat.le_refl _) hin hfit rfl sa_start
    (siftEntry_frame hT hok hH hn5 hin)

end TrackerTheorems.Heapsort
