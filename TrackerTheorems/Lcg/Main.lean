/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Loop1
import TrackerTheorems.Lcg.Loop2

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `sum` and `i` are allocated, and `sum` is set to 0;
* the first loop writes the first line, ten values from the state 1
  (`loop1_spec`);
* `print_uint((unsigned long)rand_seeded(1, 7u))` reseeds with 7 and
  writes the value (`reach_puRand`), then `putchar('\n')`;
* the second loop sums the next 100000 values, silently (`loop2_spec`);
* `print_uint(sum)` writes the sum (`reach_puReady`), then
  `putchar('\n')`, then `return 0`.

The state after the reseed, `step 7`, is named `x₇` in the proof, so
that no term of it is evaluated.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The block of `main`'s local `x`, of `n` bytes, allocated in `M`. -/
abbrev lAlloc (L : Linked) (u : Nat) (x : String) (n : Nat) (M : Mem) : Mem × BlockId :=
  M.alloc n (localAlign L.target (L.comps u) (mLV x)) (volRanges L.target (L.comps u) n (mLV x).type)
    (localKind (mLV x).type) (regLike := regLikeIn mainBody (mLV x))

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem lAlloc_sum (M : Mem) :
    lAlloc L u "sum" 8 M = M.alloc 8 8 [] (.object true) .unit (regLikeIn mainBody (mLV "sum")) := by
  simp only [lAlloc, mLV_sum]; rw [hT]; rfl

theorem lAlloc_i (M : Mem) :
    lAlloc L u "i" 4 M = M.alloc 4 4 [] (.object true) .unit (regLikeIn mainBody (mLV "i")) := by
  simp only [lAlloc, mLV_i]; rw [hT]; rfl

/-- `main`'s locals allocated, `sum` at `M.next` and `i` after it. -/
theorem allocLocals_main {M : Mem} (hpl₁ : ∃ pl, Consistent (lAlloc L u "sum" 8 M).1 pl)
    (hpl₂ : ∃ pl, Consistent (lAlloc L u "i" 4 (lAlloc L u "sum" 8 M).1).1 pl) :
    AllocLocals L (Act.start u mainDecl mainBody) M ["sum", "i"] (mA u M.next)
      (lAlloc L u "i" 4 (lAlloc L u "sum" 8 M).1).1 [M.next, M.next + 1] := by
  have h : AllocLocals L (Act.start u mainDecl mainBody) M ["sum", "i"]
      (((Act.start u mainDecl mainBody).bind "sum" (lAlloc L u "sum" 8 M).2).bind "i"
        (lAlloc L u "i" 4 (lAlloc L u "sum" 8 M).1).2)
      (lAlloc L u "i" 4 (lAlloc L u "sum" 8 M).1).1
      [(lAlloc L u "sum" 8 M).2, (lAlloc L u "i" 4 (lAlloc L u "sum" 8 M).1).2] :=
    AllocLocals.cons (mLV_eq u (.inl rfl)) (by rw [mLV_sum, hT]; rfl) hpl₁
      (AllocLocals.cons (mLV_eq u (.inr rfl)) (by rw [mLV_i, hT]; rfl) hpl₂ .nil)
  have e₁ : (lAlloc L u "sum" 8 M).2 = M.next := by simp [Mem.alloc]
  have e₂ : (lAlloc L u "i" 4 (lAlloc L u "sum" 8 M).1).2 = M.next + 1 := by simp [Mem.alloc]
  rw [e₁, e₂] at h
  exact h

theorem pv_cUL0 {b : BlockId} {M : Mem} (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (.mk (.conv .assign (cI 0 l₁) false false) tULong .rvalue l₂) = some 0 := by
  simp [pureVal, intConvKind, intTy, Expr.ty, QualType.ty, convInt, hT, QualType.quals]
  rfl
end

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

section
variable {L : Linked} {E : EnvSpec} {u bp bc br bn : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- The traces of a write in progress, from those of `output`'s: `output`
is `pre ++ seg ++ rest`, `pre` written in the trace so far. -/
theorem pre_seg {log₀ : List Event} (hP : ∀ p, WritesPre output p → P (log₀ ++ p)) {pre seg rest : List Char}
    (h : output = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs) (hlog : log = log₀ ++ evs) :
    ∀ p, WritesPre seg p → P (log ++ p) := fun p hp => by
  rw [hlog, List.append_assoc]; exact hP _ (h ▸ (hp.append rest).prepend hw)

/-- The trace so far is allowed. -/
theorem pre_nil {log₀ : List Event} (hP : ∀ p, WritesPre output p → P (log₀ ++ p)) {pre seg rest : List Char}
    (h : output = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs) (hlog : log = log₀ ++ evs) :
    P log := by
  simpa using pre_seg hP h hw hlog [] ⟨[], seg, [], (List.nil_append _).symm, .nil, .inl rfl⟩

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, the blocks of `print_uint`,
`putchar` and `rand_seeded` live, and `next`'s block, not a function's,
holding 1), with the traces of those calls in progress allowed (`P`)
and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), each having returned as the contract allows, from
which the continuation `hk` goes on; the states waiting in a call (where
the environment may idle, or break its contract) are its allowed
waits. -/
theorem main_spec (hLp : PLink L E u bp bc) (hLr : RandLink L u br bn) (hW : ∀ c, PutW c → W c)
    (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀) (hpb₀ : PBlocks u bp bc m₀)
    (hrb₀ : RandBlock u br m₀) (hnc₀ : NextCell bn m₀ 1) (hdis : bn ≠ bp ∧ bn ≠ bc ∧ bn ≠ br)
    (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output evs → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mA u m₀.next) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hLp.pre
  have hT := hLp.target
  -- The state after the reseed, named.
  obtain ⟨x₇, hx₇⟩ : ∃ x₇, step 7 = x₇ := ⟨_, rfl⟩
  have hx₇lt : x₇ < 2 ^ 64 := hx₇ ▸ step_lt 7
  have hout : output = firstLine ++ (decimal (value x₇) ++ (['\n'] ++ (decimal (sumVals 100000 x₇) ++ ['\n']))) := by
    rw [output, hx₇]; simp only [List.append_assoc]
  obtain ⟨rT, rP, puT, puP, pcT, pcP, l, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  -- The block: `sum` and `i` allocated.
  have hokS : MemOK (lAlloc L u "sum" 8 m₀).1 := by
    rw [lAlloc_sum hT]; exact hok₀.alloc (by decide) (by decide)
  have hokI : MemOK (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1 := by
    rw [lAlloc_i hT]; exact hokS.alloc (by decide) (by decide)
  refine reach_of_rule (exec_block (allocLocals_main hT hokS.minv.consistent hokI.minv.consistent)) hP₀ ?_
  have hnx₂ : (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1.next = m₀.next + 2 := by simp [Mem.alloc]
  have hblk₂ : ∀ c, c = m₀.next ∨ c = m₀.next + 1 → ∃ blk,
      (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1.blocks c = some blk ∧ blk.alive = true ∧ blk.shared = false := by
    rintro c (rfl | rfl)
    · rw [lAlloc_i hT, alloc_blocks_ne (by simp [Mem.alloc]), lAlloc_sum hT]
      simp [Mem.alloc, Mem.update]
    · rw [lAlloc_i hT, lAlloc_sum hT]
      simp [Mem.alloc, Mem.update]
  have hcellS : CellAt (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1 m₀.next 8 8 := by
    rw [lAlloc_i hT]
    obtain ⟨blk, hblk, hrest⟩ : CellAt (lAlloc L u "sum" 8 m₀).1 m₀.next 8 8 := by
      rw [lAlloc_sum hT]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    exact ⟨blk, by rw [alloc_blocks_ne (by simp [Mem.alloc]), hblk], hrest⟩
  have hcellI : CellAt (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1 (m₀.next + 1) 4 4 := by
    rw [lAlloc_i hT]
    have : (lAlloc L u "sum" 8 m₀).1.next = m₀.next + 1 := by simp [Mem.alloc]
    rw [← this]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
  have hold₂ : ∀ c, c < m₀.next → (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1.blocks c = m₀.blocks c := by
    intro c hc
    rw [lAlloc_i hT, alloc_blocks_ne (by simp [Mem.alloc]; bomega), lAlloc_sum hT, alloc_blocks_ne (by bomega)]
  have hext₂ : (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1.extDefs = m₀.extDefs := by
    rw [lAlloc_i hT, lAlloc_sum hT]; rfl
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  generalize (lAlloc L u "i" 4 (lAlloc L u "sum" 8 m₀).1).1 = M₂ at hokI hnx₂ hblk₂ hcellS hcellI hold₂ hext₂ ⊢
  generalize hb : m₀.next = b at hk hnx₂ hblk₂ hcellS hcellI hold₂ hfr ⊢
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned long sum = 0;`
  refine reach_of_rule (exec_initInt (mA_sum u b) (mA_localVar u b (.inl rfl)) (mLV_sum_int hT) hcellS
    (pv_cUL0 hT _ _)) hP₀ ?_
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i;`
  refine Exec.reach (exec_initNone_post (mA_i u b) (mA_localVar u b (.inr rfl)) (by rw [mLV_i]; rfl)
    (by rw [mLV_i, hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₄, hr, rfl⟩
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `i = 0;`
  have hcellI₄ : CellAt M₄ (b + 1) 4 4 := resetOf_cellAt hr (cellAt_storeMem_ne (by bomega) hcellI)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, l[2]!, rfl, refBlock_i, rfl, declVol_i,
    access_int hT⟩, hcellI₄, pv_cI 0 _⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- The memory at the first loop.
  obtain ⟨blkS, hbS, haS, hsS⟩ := hblk₂ b (.inl rfl)
  obtain ⟨blkI, hbI, haI, hsI⟩ := hblk₂ (b + 1) (.inr rfl)
  obtain ⟨blkS₃, hbS₃, haS₃, hsS₃⟩ := storeMem_flags hbS 8 0
  have hbI₃ : (storeMem M₂ b 8 0).blocks (b + 1) = some blkI := by rw [storeMem_blocks_ne (by bomega), hbI]
  obtain ⟨blkI₄, hbI₄, haI₄, hsI₄⟩ := resetOf_flags hr hbI₃
  have hbS₄ : M₄.blocks b = some blkS₃ := by rw [resetOf_blocks_ne hr (by bomega), hbS₃]
  have hok₃ : MemOK (storeMem M₂ b 8 0) := hokI.storeMem (fun blk h => by rw [hbS] at h; cases h; exact hsS) 8 0
  have hok₄ : MemOK M₄ := hok₃.resetOf (fun blk h => by rw [hbI₃] at h; cases h; exact hsI) hr
  generalize hM₅ : storeMem M₄ (b + 1) 4 0 = M₅
  have hold₅ : ∀ c, c < b → M₅.blocks c = m₀.blocks c := fun c hc => by
    rw [← hM₅, storeMem_blocks_ne (by bomega), resetOf_blocks_ne hr (by bomega), storeMem_blocks_ne (by bomega),
      hold₂ c hc]
  have ⟨_, blkn, hbn, _⟩ := hnc₀
  have hi₀ : MInv L E u bp bc br bn b (iter 0 1) 0 0 M₅ := {
    target := hT
    ok := by rw [← hM₅]; exact hok₄.storeMem (fun blk h => by rw [hbI₄] at h; cases h; rw [hsI₄, hsI]) 4 0
    ext := hext₀.of_ext (by rw [← hM₅, storeMem_extDefs', resetOf_extDefs hr, storeMem_extDefs', hext₂])
    pb := by
      obtain ⟨⟨blk, hb₁, ha, hk'⟩, blk', hb₂, ha', hk''⟩ := hpb₀
      exact ⟨⟨blk, by rw [hold₅ _ (hfr hb₁), hb₁], ha, hk'⟩, blk', by rw [hold₅ _ (hfr hb₂), hb₂], ha', hk''⟩
    rb := by
      obtain ⟨blk, hb₁, ha, hk'⟩ := hrb₀
      exact ⟨blk, by rw [hold₅ _ (hfr hb₁), hb₁], ha, hk'⟩
    nc := hnc₀.of_blocks (hold₅ _ (hfr hbn))
    lt := by
      obtain ⟨⟨blk, hb₁, -⟩, blk', hb₂, -⟩ := hpb₀
      obtain ⟨blk'', hb₃, -⟩ := hrb₀
      exact ⟨hfr hb₁, hfr hb₂, hfr hb₃, hfr hbn⟩
    dis := hdis
    next := by rw [← hM₅, storeMem_next, resetOf_next hr, storeMem_next, hnx₂]; bomega
    cs := by
      rw [← hM₅, cellVal_storeMem_ne (show b ≠ b + 1 by bomega)]
      simp only [cellVal, resetOf_blocks_ne hr (show b ≠ b + 1 by bomega)]
      rw [← cellVal, cellVal_storeMem' hcellS]; rfl
    ci := by rw [← hM₅, cellVal_storeMem' hcellI₄]; rfl
    sblk := ⟨blkS₃, by rw [← hM₅, storeMem_blocks_ne (show b ≠ b + 1 by bomega), hbS₄], haS₃.trans haS,
      hsS₃.trans hsS⟩
    iblk := by
      obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hbI₄ 4 0
      exact ⟨blk', by rw [← hM₅]; exact hb', ha'.trans (haI₄.trans haI), hs'.trans (hsI₄.trans hsI)⟩ }
  -- The first loop.
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop1_spec (rT := rT) (rP := rP) (puT := puT) (puP := puP) (pcT := pcT) (pcP := pcP) (l := l) hLp hLr hW
    log₀ (fun p hp => hP p (hout ▸ hp.append _)) (fun evs₁ M hw₁ hi₁ => ?_) 10 0 rfl _ [] hi₀ .nil
  have h₂ : output = (firstLine ++ decimal (value x₇)) ++ (['\n'] ++ (decimal (sumVals 100000 x₇) ++ ['\n'])) := by
    rw [hout, List.append_assoc]
  have h₃ : output = (firstLine ++ decimal (value x₇) ++ ['\n']) ++ (decimal (sumVals 100000 x₇) ++ ['\n']) := by
    rw [hout]; simp only [List.append_assoc]
  have h₄ : output = (firstLine ++ decimal (value x₇) ++ ['\n'] ++ decimal (sumVals 100000 x₇)) ++ (['\n'] ++ []) := by
    rw [hout]; simp only [List.append_assoc, List.append_nil]
  have hPa : P (log₀ ++ evs₁) := pre_nil hP hout hw₁ rfl
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  -- `print_uint((unsigned long)rand_seeded(1, 7u));`
  have hy : step (seedOf 1 7 (iter 10 1)) = x₇ := by simp [seedOf, hx₇]
  refine reach_puRand hLp hLr hW hi₁ (iter_lt 10 1 (by decide)) (r := 1) (sd := 7) (by decide) (by decide)
    (by decide) hy (pv_args1 _ _) (args1_ty _ _) (pre_seg hP hout hw₁ rfl) fun evs₂ M₂ hw₂ hi₂ => ?_
  have hw₁₂ : Writes (firstLine ++ decimal (value x₇)) (evs₁ ++ evs₂) := hw₁.append hw₂
  have hl₂ : log₀ ++ evs₁ ++ evs₂ = log₀ ++ (evs₁ ++ evs₂) := List.append_assoc _ _ _
  have hPb := pre_nil hP h₂ hw₁₂ hl₂
  refine reach_of_rule exec_nullSeq hPb ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPb ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolvePc) (v := 10) rfl _ .src) hPb ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_pcReady hLp hW hi₂ rfl charArg_nl hfa (pre_seg hP h₂ hw₁₂ hl₂) fun evs₃ M₃ hw₃ hi₃ => ?_
  have hw₁₃ : Writes (firstLine ++ decimal (value x₇) ++ ['\n']) (evs₁ ++ evs₂ ++ evs₃) := hw₁₂.append hw₃
  have hl₃ : log₀ ++ evs₁ ++ evs₂ ++ evs₃ = log₀ ++ (evs₁ ++ evs₂ ++ evs₃) := by simp only [List.append_assoc]
  have hPc := pre_nil hP h₃ hw₁₃ hl₃
  -- The second loop.
  refine reach_of_rule exec_nullSeq hPc (reach_of_rule exec_block_nil hPc (reach_of_rule exec_nullSeq hPc ?_))
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, l[44]!, rfl, refBlock_i, rfl, declVol_i,
    access_int hT⟩, cellAt_of_cellVal hi₃.ci, pv_cI 0 _⟩) hPc (reach_of_rule exec_nullSeq hPc ?_)
  have hi₄ : MInv L E u bp bc br bn b (iter 0 x₇) (sumVals 0 x₇) 0 (storeMem M₃ (b + 1) 4 0) :=
    hi₃.storeI (i' := 0) (by decide)
  refine Exec.reach (loop2_spec (rT := rT) (rP := rP) (l := l) hLr hx₇lt
    (Q := fun st => ∃ M', st = .stmt .null _ (mA u b) [] M' ∧
      MInv L E u bp bc br bn b (iter 100000 x₇) (sumVals 100000 x₇) 100000 M')
    (fun M' hi' => .done ⟨M', rfl, hi'⟩) 100000 0 rfl _ hi₄) hPc ?_
  rintro _ ⟨M₆, rfl, hi₆⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPc ?_
  -- `print_uint(sum);`
  refine only_exprS.reach hPc ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolve) (pv_rdS hT hi₆.cs _ _) _ .src) hPc ?_
  rintro _ ⟨fpa', hfa', rfl⟩
  refine reach_puReady hLp hW hi₆ rfl (sumVals_lt x₇ (Nat.le_refl _)) hfa' (pre_seg hP h₃ hw₁₃ hl₃)
    fun evs₄ M₇ hw₄ hi₇ => ?_
  have hw₁₄ := hw₁₃.append hw₄
  have hl₄ : log₀ ++ evs₁ ++ evs₂ ++ evs₃ ++ evs₄ = log₀ ++ (evs₁ ++ evs₂ ++ evs₃ ++ evs₄) := by
    simp only [List.append_assoc]
  have hPd := pre_nil hP h₄ hw₁₄ hl₄
  refine reach_of_rule exec_nullSeq hPd ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPd ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hLp.resolvePc) (v := 10) rfl _ .src) hPd ?_
  rintro _ ⟨fpa'', hfa'', rfl⟩
  refine reach_pcReady hLp hW hi₇ rfl charArg_nl hfa'' (pre_seg hP h₄ hw₁₄ hl₄) fun evs₅ M₈ hw₅ hi₈ => ?_
  have hw : Writes output (evs₁ ++ evs₂ ++ evs₃ ++ evs₄ ++ evs₅) := by
    rw [hout]; have := hw₁₄.append hw₅; simpa only [List.append_assoc] using this
  have hPe := hP _ (WritesPre.done hw)
  -- `return 0;`
  obtain ⟨blkS', hbS', haS', -⟩ := hi₈.sblk
  obtain ⟨blkI', hbI', haI', -⟩ := hi₈.iblk
  have hfin := hk _ _ (.seq [.ret (some (cI 0 l[72]!))] (.endBlock [b, b + 1] (.endBlock [] .stop))) hw
    (by simpa [Cont.scopes] using hi₈.ok.freeAll_two hbS' haS' hbI' haI' (by bomega))
  simp only [List.append_assoc] at hPe hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPe hfin
end

end TrackerTheorems.Lcg
