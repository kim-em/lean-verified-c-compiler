/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Loops

/-!
# `main` makes the calls of `putchar` for `output`

`MainSpec`: from its entry, in a memory that is sound, with no
definition of `putchar` fixed but one the calls may fix, the blocks of
`print_ulong`, `putchar` and `next_digit` live and the globals' cells in
place (`GCells`), every execution of `main`'s body makes the calls of
`putchar` for `output` (each answered as the contract allows) and
reaches its `return 0`, the continuation going on from there, or the
environment, in control during a call of `putchar`, idles there for
ever or breaks its contract. `main_spec` proves it, for every link and
environment with `DLink`. The steps:

* `v`, `sum` and `i` are allocated, `v` set to 1 and `sum` to 0;
* the first loop writes the first line (`loop1_spec`);
* the second loop sums the squares, silently (`loop2_spec`);
* `print_ulong(sum)` writes the sum (`reach_puReady`), then
  `putchar('\n')`, then `return 0`.
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **`main`'s specification** (module documentation). -/
def MainSpec (L : Linked) (E : EnvSpec) (u bB bL bP bc bn bp : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (log₀ : List Event) (m₀ : Mem), MemOK m₀ → ExtInv L E u pcFty m₀ → DBlocks u bp bc bn m₀ →
      GCells bB bL bP m₀ →
      (∀ p, WritesPre output p → P (log₀ ++ p)) →
      (∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
        Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀)

/-- The block of `main`'s local `x`, of `n` bytes, allocated in `M`. -/
abbrev lAlloc (L : Linked) (u : Nat) (x : String) (n : Nat) (M : Mem) : Mem × BlockId :=
  M.alloc n (localAlign L.target (L.comps u) (L.enums u) (mLV x)) (L.declTy u (mLV x).type)
    (.object true) .unit (regLikeIn mainBody (mLV x))

/-- The three allocations. -/
abbrev lAll (L : Linked) (u : Nat) (M : Mem) : Mem :=
  (lAlloc L u "i" 4 (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).1).1

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem lAlloc_v (M : Mem) :
    lAlloc L u "v" 8 M = M.alloc 8 8 (L.declTy u (mLV "v").type) (.object true) .unit
      (regLikeIn mainBody (mLV "v")) := by
  simp only [lAlloc, mLV_v]; rw [hT]; rfl

theorem lAlloc_sum (M : Mem) :
    lAlloc L u "sum" 8 M = M.alloc 8 8 (L.declTy u (mLV "sum").type) (.object true) .unit
      (regLikeIn mainBody (mLV "sum")) := by
  simp only [lAlloc, mLV_sum]; rw [hT]; rfl

theorem lAlloc_i (M : Mem) :
    lAlloc L u "i" 4 M = M.alloc 4 4 (L.declTy u (mLV "i").type) (.object true) .unit
      (regLikeIn mainBody (mLV "i")) := by
  simp only [lAlloc, mLV_i]; rw [hT]; rfl

/-- `main`'s locals allocated, `v` at `M.next`, then `sum`, then `i`. -/
theorem allocLocals_main {M : Mem} (hpl₁ : ∃ pl, Consistent (lAlloc L u "v" 8 M).1 pl)
    (hpl₂ : ∃ pl, Consistent (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).1 pl)
    (hpl₃ : ∃ pl, Consistent (lAll L u M) pl) :
    AllocLocals L (Act.start u mainDecl mainBody) M ["v", "sum", "i"] (mA u M.next) (lAll L u M)
      [M.next, M.next + 1, M.next + 2] := by
  have h : AllocLocals L (Act.start u mainDecl mainBody) M ["v", "sum", "i"]
      ((((Act.start u mainDecl mainBody).bind "v" (lAlloc L u "v" 8 M).2).bind "sum"
        (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).2).bind "i"
        (lAlloc L u "i" 4 (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).1).2)
      (lAll L u M)
      [(lAlloc L u "v" 8 M).2, (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).2,
        (lAlloc L u "i" 4 (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).1).2] :=
    AllocLocals.cons (mLV_eq u (.inl rfl)) (by rw [mLV_v, hT]; rfl) hpl₁
    (AllocLocals.cons (mLV_eq u (.inr (.inl rfl))) (by rw [mLV_sum, hT]; rfl) hpl₂
      (AllocLocals.cons (mLV_eq u (.inr (.inr rfl))) (by rw [mLV_i, hT]; rfl) hpl₃ .nil))
  have e₁ : (lAlloc L u "v" 8 M).2 = M.next := by simp [Mem.alloc]
  have e₂ : (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).2 = M.next + 1 := by simp [Mem.alloc]
  have e₃ : (lAlloc L u "i" 4 (lAlloc L u "sum" 8 (lAlloc L u "v" 8 M).1).1).2 = M.next + 2 := by simp [Mem.alloc]
  rw [e₁, e₂, e₃] at h
  exact h
end

/-- The facts about the memory from the allocation of `main`'s locals
to the first loop: below `b` the blocks of `m₀`, the locals' blocks
live and not shared, their cells in place. -/
structure LF (m₀ : Mem) (b : BlockId) (M : Mem) : Prop where
  ok : MemOK M
  old : ∀ c, c < b → M.blocks c = m₀.blocks c
  next : M.next = b + 3
  ext : M.extCalls = m₀.extCalls
  blks : ∀ c, b ≤ c → c ≤ b + 2 → ∃ blk, M.blocks c = some blk ∧ blk.alive = true ∧ blk.shared = false
  cv : CellAt M b 8 8
  cs : CellAt M (b + 1) 8 8
  ci : CellAt M (b + 2) 4 4

namespace LF
variable {m₀ M M' : Mem} {b : BlockId}

theorem store (h : LF m₀ b M) {c : BlockId} (h1 : b ≤ c) (h2 : c ≤ b + 2) (n : Nat) (w : Int)
    (hn : (c = b → n = 8) ∧ (c = b + 1 → n = 8) ∧ (c = b + 2 → n = 4)) : LF m₀ b (storeMem M c n w) := by
  obtain ⟨blk, hb, ha, hs⟩ := h.blks c h1 h2
  have hcell : ∀ c' n' al, CellAt M c' n' al → (c' = c → n' = n) → CellAt (storeMem M c n w) c' n' al :=
    fun c' n' al hc e => by
      by_cases e' : c' = c
      · subst e'; rw [e rfl] at hc ⊢; exact cellAt_storeMem hc
      · exact cellAt_storeMem_ne e' hc
  refine ⟨h.ok.storeMem (fun blk' hb' => by rw [hb] at hb'; cases hb'; exact hs) n w,
    fun c' hc' => by rw [storeMem_blocks_ne (by bomega)]; exact h.old c' hc', by rw [storeMem_next]; exact h.next,
    by rw [storeMem_extCalls']; exact h.ext, fun c' h1' h2' => ?_,
    hcell _ _ _ h.cv fun e => (hn.1 e.symm).symm, hcell _ _ _ h.cs fun e => (hn.2.1 e.symm).symm,
    hcell _ _ _ h.ci fun e => (hn.2.2 e.symm).symm⟩
  by_cases e : c' = c
  · subst e
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb n w
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
  · rw [storeMem_blocks_ne e]; exact h.blks c' h1' h2'

theorem reset (h : LF m₀ b M) (hr : ResetOf M (b + 2) 4 M') : LF m₀ b M' := by
  obtain ⟨blk, hb, ha, hs⟩ := h.blks (b + 2) (by bomega) (Nat.le_refl _)
  refine ⟨h.ok.resetOf (fun blk' hb' => by rw [hb] at hb'; cases hb'; exact hs) hr,
    fun c' hc' => by rw [resetOf_blocks_ne hr (by bomega)]; exact h.old c' hc', by rw [resetOf_next hr]; exact h.next,
    by rw [resetOf_extCalls hr]; exact h.ext, fun c' h1' h2' => ?_, resetOf_cellAt hr h.cv, resetOf_cellAt hr h.cs,
    resetOf_cellAt hr h.ci⟩
  by_cases e : c' = b + 2
  · subst e
    obtain ⟨blk', hb', ha', hs'⟩ := resetOf_flags hr hb
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
  · rw [resetOf_blocks_ne hr e]; exact h.blks c' h1' h2'
end LF

theorem pv_cI {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (k : Int) (l : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (cI k l) = some k := rfl

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {P : List Event → Prop}
  {W Q : State × List Event → Prop}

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
documentation, `MainSpec`). -/
theorem main_spec (hL : DLink L E u bB bL bP bc bn bp) : MainSpec L E u bB bL bP bc bn bp := by
  intro P W Q hW log₀ m₀ hok₀ hext₀ hdb₀ hgc₀ hP hk
  haveI := hL.pre
  have hT := hL.target
  have hout : output = firstLine ++ (decimal (sumSq 100000) ++ ['\n']) := rfl
  obtain ⟨puT, puP, pcT, pcP, l, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  -- The block: `v`, `sum` and `i` allocated.
  have hok₁ : MemOK (lAlloc L u "v" 8 m₀).1 := by
    rw [lAlloc_v hT]; exact hok₀.alloc (by decide) (by decide)
  have hok₂ : MemOK (lAlloc L u "sum" 8 (lAlloc L u "v" 8 m₀).1).1 := by
    rw [lAlloc_sum hT]; exact hok₁.alloc (by decide) (by decide)
  have hok₃ : MemOK (lAll L u m₀) := by
    rw [lAll, lAlloc_i hT]; exact hok₂.alloc (by decide) (by decide)
  refine reach_of_rule (exec_block (allocLocals_main hT hok₁.minv.consistent hok₂.minv.consistent
    hok₃.minv.consistent)) hP₀ ?_
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  have hlf : LF m₀ m₀.next (lAll L u m₀) := by
    have n₁ : (lAlloc L u "v" 8 m₀).1.next = m₀.next + 1 := by simp [Mem.alloc]
    have n₂ : (lAlloc L u "sum" 8 (lAlloc L u "v" 8 m₀).1).1.next = m₀.next + 2 := by simp [Mem.alloc]
    refine ⟨hok₃, fun c hc => ?_, by simp [Mem.alloc], by rw [lAll, lAlloc_i hT, lAlloc_sum hT, lAlloc_v hT]; rfl,
      fun c h1 h2 => ?_, ?_, ?_, ?_⟩
    · rw [lAll, lAlloc_i hT, alloc_blocks_ne (by rw [n₂]; bomega), lAlloc_sum hT,
        alloc_blocks_ne (by rw [n₁]; bomega), lAlloc_v hT, alloc_blocks_ne (by bomega)]
    · rw [lAll, lAlloc_i hT, lAlloc_sum hT, lAlloc_v hT]
      have : c = m₀.next ∨ c = m₀.next + 1 ∨ c = m₀.next + 2 := by bomega
      have e₂ : m₀.next ≠ m₀.next + 1 + 1 := by bomega
      rcases this with rfl | rfl | rfl <;> simp [Mem.alloc, Mem.update, e₂]
    · rw [lAll, lAlloc_i hT, lAlloc_sum hT]
      obtain ⟨blk, hblk, hrest⟩ : CellAt (lAlloc L u "v" 8 m₀).1 m₀.next 8 8 := by
        rw [lAlloc_v hT]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
          (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
      refine ⟨blk, ?_, hrest⟩
      rw [alloc_blocks_ne (by simp [Mem.alloc] <;> bomega), alloc_blocks_ne (by simp [Mem.alloc] <;> bomega), hblk]
    · rw [lAll, lAlloc_i hT]
      obtain ⟨blk, hblk, hrest⟩ : CellAt (lAlloc L u "sum" 8 (lAlloc L u "v" 8 m₀).1).1 (m₀.next + 1) 8 8 := by
        rw [lAlloc_sum hT, ← n₁]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
          (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
      refine ⟨blk, ?_, hrest⟩
      rw [alloc_blocks_ne (by rw [n₂]; bomega), hblk]
    · rw [lAll, lAlloc_i hT, ← n₂]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
          (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)
  generalize lAll L u m₀ = M₃ at hlf ⊢
  generalize hb : m₀.next = b at hk hlf hfr ⊢
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned long v = 1;`
  refine reach_of_rule (exec_initInt (mA_v u b) (mA_localVar u b (.inl rfl)) (mLV_v_int hT) hlf.cv
    (pv_cA hT 1 (by decide) (by decide) _ _)) hP₀ ?_
  have hlf₁ := hlf.store (c := b) (Nat.le_refl _) (by bomega) 8 1 ⟨fun _ => rfl, fun e => by bomega, fun e => by bomega⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned long sum = 0;`
  refine reach_of_rule (exec_initInt (mA_sum u b) (mA_localVar u b (.inr (.inl rfl))) (mLV_sum_int hT) hlf₁.cs
    (pv_cA hT 0 (by decide) (by decide) _ _)) hP₀ ?_
  have hlf₂ := hlf₁.store (c := b + 1) (by bomega) (by bomega) 8 0
    ⟨fun e => by bomega, fun _ => rfl, fun e => by bomega⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i;`
  refine Exec.reach (exec_initNone_post (mA_i u b) (mA_localVar u b (.inr (.inr rfl))) (by rw [mLV_i]; rfl)
    (by rw [mLV_i, hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₄, hr, rfl⟩
  have hlf₄ := hlf₂.reset hr
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `i = 0;`
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, l[4]!, rfl, refBlock_i, rfl, rfl,
    access_int hT⟩, hlf₄.ci, pv_cI 0 _⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hlf₅ := hlf₄.store (c := b + 2) (by bomega) (Nat.le_refl _) 4 0
    ⟨fun e => by bomega, fun e => by bomega, fun _ => rfl⟩
  -- The memory at the first loop.
  have hold := hlf₅.old
  have hi₀ : MInv L E u bB bL bP bc bn bp b (val 0) 0 0 (storeMem M₄ (b + 2) 4 0) := {
    target := hT
    ok := hlf₅.ok
    ext := hext₀.of_ext hlf₅.ext
    db := by
      obtain ⟨⟨b₁, e₁, a₁, k₁⟩, ⟨b₂, e₂, a₂, k₂⟩, ⟨b₃, e₃, a₃, k₃⟩⟩ := hdb₀
      exact ⟨⟨b₁, by rw [hold _ (hfr e₁), e₁], a₁, k₁⟩, ⟨b₂, by rw [hold _ (hfr e₂), e₂], a₂, k₂⟩,
        ⟨b₃, by rw [hold _ (hfr e₃), e₃], a₃, k₃⟩⟩
    gc := by
      have hg : ∀ c ∈ [bB, bL, bP], c < b := fun c hc => by
        obtain ⟨blk, hblk, -⟩ := hgc₀.priv c hc; exact hfr hblk
      exact hgc₀.of_blocks (hold _ (hg _ (by simp))) (hold _ (hg _ (by simp))) (hold _ (hg _ (by simp)))
    lt := fun c hc => by obtain ⟨blk, hblk, -⟩ := hgc₀.priv c hc; exact hfr hblk
    flt := by
      obtain ⟨⟨b₁, e₁, -⟩, ⟨b₂, e₂, -⟩, ⟨b₃, e₃, -⟩⟩ := hdb₀
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact hfr e₁
      · exact hfr e₂
      · exact hfr e₃
    next := by rw [hlf₅.next]; bomega
    cv := by
      rw [cellVal_storeMem_ne (show b ≠ b + 2 by bomega), cellVal_eqB (resetOf_blocks_ne hr (by bomega)),
        cellVal_storeMem_ne (show b ≠ b + 1 by bomega), cellVal_storeMem' hlf.cv]; rfl
    cs := by
      rw [cellVal_storeMem_ne (show b + 1 ≠ b + 2 by bomega), cellVal_eqB (resetOf_blocks_ne hr (by bomega)),
        cellVal_storeMem' hlf₁.cs]; rfl
    ci := by rw [cellVal_storeMem' hlf₄.ci]; rfl
    blks := hlf₅.blks }
  -- The first loop.
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop1_spec (puT := puT) (puP := puP) (pcT := pcT) (pcP := pcP) (l := l) hL hW
    log₀ (fun p hp => hP p (hout ▸ hp.append _)) (fun evs₁ M hw₁ hi₁ => ?_) 20 0 rfl _ [] hi₀ .nil
  have h₄ : output = (firstLine ++ decimal (sumSq 100000)) ++ (['\n'] ++ []) := by
    rw [hout]; simp only [List.append_assoc, List.append_nil]
  have hPa : P (log₀ ++ evs₁) := pre_nil hP hout hw₁ rfl
  -- The second loop.
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  refine reach_of_rule exec_block_nil hPa (reach_of_rule exec_nullSeq hPa ?_)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, l[38]!, rfl, refBlock_i, rfl, rfl,
    access_int hT⟩, cellAt_of_cellVal hi₁.ci, pv_cI 0 _⟩) hPa (reach_of_rule exec_nullSeq hPa ?_)
  have hi₂ : MInv L E u bB bL bP bc bn bp b (val 20) (sumSq 0) 0 (storeMem M (b + 2) 4 0) :=
    hi₁.storeI (i' := 0) (by decide)
  refine Exec.reach (loop2_spec (l := l) hT
    (Q := fun st => ∃ M', st = .stmt .null _ (mA u b) [] M' ∧
      MInv L E u bB bL bP bc bn bp b (val 20) (sumSq 100000) 100000 M')
    (fun M' hi' => .done ⟨M', rfl, hi'⟩) 100000 0 rfl _ hi₂) hPa ?_
  rintro _ ⟨M₆, rfl, hi₆⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  -- `print_ulong(sum);`
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hL.rPu)
    (pv_rdLoc (by simp) refBlock_sum (access_ulong hT) rfl hi₆.cs _ _) _ .src) hPa ?_
  rintro _ ⟨fpa', hfa', rfl⟩
  refine reach_puReady hL hW hi₆ rfl (sumSq_lt (Nat.le_refl _)) hfa' (pre_seg hP hout hw₁ rfl)
    fun evs₂ M₇ hw₂ hi₇ => ?_
  have hw₁₂ := hw₁.append hw₂
  have hl₂ : log₀ ++ evs₁ ++ evs₂ = log₀ ++ (evs₁ ++ evs₂) := List.append_assoc _ _ _
  have hPd := pre_nil hP h₄ hw₁₂ hl₂
  refine reach_of_rule exec_nullSeq hPd ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPd ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hL.rPc) (v := 10) rfl _ .src) hPd ?_
  rintro _ ⟨fpa'', -, rfl⟩
  refine reach_pcReady hL hW hi₇ rfl charArg_nl (pre_seg hP h₄ hw₁₂ hl₂) fun evs₃ M₈ hw₃ hi₈ => ?_
  have hw : Writes output (evs₁ ++ evs₂ ++ evs₃) := by
    rw [hout]; have := hw₁₂.append hw₃; simpa only [List.append_assoc] using this
  have hPe := hP _ (WritesPre.done hw)
  -- `return 0;`
  have hfin := hk _ M₈ (.seq [.ret (some (cI 0 l[66]!))] (.endBlock [b, b + 1, b + 2] (.endBlock [] .stop))) (mA u b)
    hw rfl rfl (by
      simp only [Cont.scopes, List.append_nil]
      obtain ⟨b₀, h₀, a₀, -⟩ := hi₈.blks b (Nat.le_refl _) (by bomega)
      obtain ⟨b₁, h₁, a₁, -⟩ := hi₈.blks (b + 1) (by bomega) (by bomega)
      obtain ⟨b₂, h₂, a₂, -⟩ := hi₈.blks (b + 2) (by bomega) (Nat.le_refl _)
      have h₁' : (M₈.free b b₀).blocks (b + 1) = some b₁ := by simp [Mem.free, Mem.update, h₁]
      have h₂' : (M₈.free b b₀).blocks (b + 2) = some b₂ := by simp [Mem.free, Mem.update, h₂]
      rw [Mem.freeAll, h₀]
      exact (hi₈.ok.free h₀ a₀).freeAll_two h₁' a₁ h₂' a₂ (by bomega))
  simp only [List.append_assoc] at hPe hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPe hfin
end

end TrackerTheorems.Digits
