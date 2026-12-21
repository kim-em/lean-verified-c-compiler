/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Loop

/-!
# `main` makes the calls of `putchar` for `output`

`main_spec : MainSpecOK`: from its entry, every execution of `main`'s
body makes the calls of `putchar` for `output` and reaches its
`return 0`, or the environment, in control during a call of `putchar`,
idles there for ever or breaks its contract. The steps:

* `i` is allocated (`allocLocals_main`); `int i;` leaves its value
  indeterminate (C17 6.7.9p10; the model's `ResetOf` either keeps the
  fresh block's `.undef` bytes or resets them);
* `i = 0;`, then the first loop links cells 0 to 62, silently
  (`loop1_spec`);
* `pool[N - 1].is_link = 0;` and `pool[N - 1].v.num = 42;` end the
  chain (`Chain.of_stores`);
* `i = 0;`, then the second loop attempts the output with `putchar`
  (`loop2_spec`);
* `return 0`.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The block of `main`'s local `i`, allocated in `M`. -/
abbrev lAlloc (L : Linked) (u : Nat) (M : Mem) : Mem × BlockId :=
  M.alloc 4 (localAlign L.target (L.comps u) mLV) (L.declTy u mLV.type) (volRanges L.target (L.comps u) 4 mLV.type)
    (.object true) .unit (regLikeIn mainBody mLV)

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem lAlloc_eq (M : Mem) :
    lAlloc L u M = M.alloc 4 4 (L.declTy u mLV.type) [] (.object true) .unit (regLikeIn mainBody mLV) := by
  simp only [lAlloc, mLV_type]
  rw [hT]; rfl

/-- `main`'s local allocated, `i` at `M.next`. -/
theorem allocLocals_main {M : Mem} (hpl : ∃ pl, Consistent (lAlloc L u M).1 pl) :
    AllocLocals L (Act.start u mainDecl mainBody) M ["i"] (mA u M.next) (lAlloc L u M).1 [M.next] := by
  have h : AllocLocals L (Act.start u mainDecl mainBody) M ["i"]
      ((Act.start u mainDecl mainBody).bind "i" (lAlloc L u M).2) (lAlloc L u M).1 [(lAlloc L u M).2] :=
    AllocLocals.cons (mLV_eq u) (by rw [mLV_type, hT]; rfl) hpl .nil
  have e : (lAlloc L u M).2 = M.next := by simp [Mem.alloc]
  rw [e] at h
  exact h
end

/-- **`main` makes the calls of `putchar` for `output`** (`MainSpec`,
module documentation), given `print_long`'s and `sum_chain`'s
specifications. -/
theorem main_spec : MainSpecOK := by
  intro L E u bpool bs bp bc N hL hp hS P W Q hW log₀ m₀ hok₀ hext₀ hpb₀ hsb₀ hpool₀ hN₀ hP hk
  haveI := hL.pl.pre
  have hT := hL.pl.target
  have hpr : L.prog u = program := by simp [Linked.prog, hL.unit]
  have hcm : L.comps u = program.composites := by simp [Linked.comps, hL.unit]
  have hglob : ∀ d ∈ [bpool, bs, bp, bc], d < N := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hL.globals _ _ hL.resolvePool
    · exact hL.globals _ _ hL.sum.resolve
    · exact hL.globals _ _ hL.pl.resolve
    · exact hL.globals _ _ hL.pl.resolvePc
  obtain ⟨pT, pP, sT, sP, cT, cP, lz, lc, ln, ls, la, lra, lb, lrb, li, l', lk, lkn, ln', lnn, lz', lc', ls', lp,
    lps, lpr, lpa, lnl, a₁, a₂, b₁, k₁, k₂, n₁, n₂, n₃, r₁, r₂, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], rfl, .nil, .inl rfl⟩
  -- The block: `i` allocated.
  have hokA : MemOK (lAlloc L u m₀).1 := by
    rw [lAlloc_eq hT]; exact hok₀.alloc (by decide) (by decide)
  refine reach_of_rule (exec_block (allocLocals_main hT hokA.minv.consistent)) hP₀ ?_
  have hnx₂ : (lAlloc L u m₀).1.next = m₀.next + 1 := by simp [Mem.alloc]
  obtain ⟨blkA, hbA, haA, hsA⟩ : ∃ blk, (lAlloc L u m₀).1.blocks m₀.next = some blk ∧ blk.alive = true ∧
      blk.shared = false := by
    rw [lAlloc_eq hT]; simp [Mem.alloc, Mem.update]
  have hcellA : CellAt (lAlloc L u m₀).1 m₀.next 4 4 := by
    rw [lAlloc_eq hT]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyConstFree_declared rfl rfl)
  have hold₂ : ∀ c, c < m₀.next → (lAlloc L u m₀).1.blocks c = m₀.blocks c := fun c hc => by
    rw [lAlloc_eq hT, alloc_blocks_ne (by bomega)]
  have hext₂ : (lAlloc L u m₀).1.extDefs = m₀.extDefs := by rw [lAlloc_eq hT]; rfl
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  generalize (lAlloc L u m₀).1 = M₂ at hokA hnx₂ hbA hcellA hold₂ hext₂ ⊢
  generalize hb : m₀.next = b at hN₀ hnx₂ hbA hcellA hold₂ hfr ⊢
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i;`
  refine Exec.reach (exec_initNone_post (mA_i u b) (mA_localVar u b) (by rw [mLV_type]; rfl)
    (by rw [mLV_type, hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₃, hr, rfl⟩
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `i = 0;`
  have hcellA₃ : CellAt M₃ b 4 4 := resetOf_cellAt hr hcellA
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tI, lz[0]!, rfl, mA_i u b, rfl,
    declVol_mA, access_tI' hT⟩, hcellA₃, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- The first loop's memory at its start.
  obtain ⟨blkA₃, hbA₃, haA₃, hsA₃⟩ := resetOf_flags hr hbA
  have hok₃ : MemOK M₃ := hokA.resetOf (fun blk h => by rw [hbA] at h; cases h; exact hsA) hr
  have hold₄ : ∀ c, c < b → (storeMem M₃ b 4 0).blocks c = m₀.blocks c := fun c hc => by
    rw [storeMem_blocks_ne (by bomega), resetOf_blocks_ne hr (by bomega), hold₂ c hc]
  have hi₀ : CInv L E u bpool bs bp bc N b ((0 : Nat) : Int) (storeMem M₃ b 4 0) := {
    target := hT
    ok := hok₃.storeMem (fun blk h => by rw [hbA₃] at h; cases h; rw [hsA₃, hsA]) 4 0
    ext := hext₀.of_ext (by rw [storeMem_extDefs', resetOf_extDefs hr, hext₂])
    pb := by
      obtain ⟨⟨blk, hb₁, ha, hk'⟩, ⟨blk', hb₂, ha', hk''⟩⟩ := hpb₀
      exact ⟨⟨blk, by rw [hold₄ _ (hfr hb₁), hb₁], ha, hk'⟩, ⟨blk', by rw [hold₄ _ (hfr hb₂), hb₂], ha', hk''⟩⟩
    sb := by
      obtain ⟨blk, hb₁, ha, hk'⟩ := hsb₀
      exact ⟨blk, by rw [hold₄ _ (hfr hb₁), hb₁], ha, hk'⟩
    pool := by
      obtain ⟨blk, hb₁, hpo⟩ := hpool₀
      exact ⟨blk, by rw [hold₄ _ (hfr hb₁), hb₁], hpo⟩
    glob := hglob
    hN := hN₀
    next := by rw [storeMem_next, resetOf_next hr, hnx₂]; bomega
    ci := by rw [cellVal_storeMem' hcellA₃]; rfl
    iblk := by
      obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hbA₃ 4 0
      exact ⟨blk', hb', ha'.trans (haA₃.trans haA), hs'.trans (hsA₃.trans hsA)⟩ }
  -- The first loop.
  refine Exec.reach (loop1_spec (lc := lc) (ln := ln) (ls := ls) (la := la) (lra := lra) (lb := lb) (lrb := lrb)
    (li := li) (l' := l') (a₁ := a₁) (a₂ := a₂) (b₁ := b₁) hL
    (Q := fun st => ∃ M', st = .stmt .null _ (mA u b) [] M' ∧ CInv L E u bpool bs bp bc N b 63 M' ∧
      Links bpool M' 63)
    (fun M' hi' hl' => .done ⟨M', rfl, hi', hl'⟩) 63 0 rfl _ hi₀ Links.zero) hP₀ ?_
  rintro _ ⟨M₆, rfl, hi₆, hl₆⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₀ ?_
  rw [show M₆.freeAll [] = M₆ from rfl]
  -- `pool[N - 1].is_link = 0;`
  have hr₀ : refBlock (mX L u b) (.global "pool" none) = some bpool := hL.resolvePool
  have h63 : pureVal (mX L u b) M₆ (n1E lkn) = some ((63 : Nat) : Int) := pv_n1E lkn
  have hs₁ : SlotAt M₆ bpool (16 * 63) 4 4 :=
    hi₆.pool.slot (by decide) (by decide) ⟨4 * 63, by omega⟩ (by decide) (by omega)
  have ha₁ := asgL_int (rhs := cI 0 k₁) (v := 0) (loc_isLinkE hT hpr hcm hr₀ hi₆.pool h63 (by omega) lk)
    (volFree_isLinkE63 hL.unit _ lk) rfl (access_tI' hT) hs₁ rfl
  refine reach_of_rule (exec_assignLStmt ha₁) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- `pool[N - 1].v.num = 42;`
  generalize hM₇ : setMem M₆ bpool (16 * 63) ((bytesOfInt 4 0).map VerifiedCC.Spike.AByte.int) = M₇
  have hi₇ : CInv L E u bpool bs bp bc N b 63 M₇ := hM₇ ▸ hi₆.setPool _ _
  have h63' : pureVal (mX L u b) M₇ (n1E ln') = some ((63 : Nat) : Int) := pv_n1E ln'
  have hs₂ : SlotAt M₇ bpool (16 * 63 + 8) 8 8 :=
    hi₇.pool.slot (by decide) (by decide) ⟨2 * 63 + 1, by omega⟩ (by decide) (by omega)
  have ha₂ := asgL_int (loc_numE hT hpr hcm hr₀ hi₇.pool h63' (by omega) lnn) (volFree_numE63 hL.unit _ lnn) rfl
    (access_tL hT) hs₂ (pv_cvL hT (.inl rfl) (v := 42) (by decide) (by decide) n₁ n₂)
  refine reach_of_rule (exec_assignLStmt ha₂) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  generalize hM₈ : setMem M₇ bpool (16 * 63 + 8) ((bytesOfInt 8 42).map VerifiedCC.Spike.AByte.int) = M₈
  have hi₈ : CInv L E u bpool bs bp bc N b 63 M₈ := hM₈ ▸ hi₇.setPool _ _
  have hch₈ : Chain bpool M₈ := by rw [← hM₈, ← hM₇]; exact Chain.of_stores hl₆ hi₆.pool
  -- The second loop.
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tI, lz'[0]!, rfl, mA_i u b, rfl,
    declVol_mA, access_tI' hT⟩, cellAt_of_cellVal hi₈.ci, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hi₉ : CInv L E u bpool bs bp bc N b ((9 * 0 : Nat) : Int) (storeMem M₈ b 4 0) :=
    hi₈.storeI (x' := 0) (by simp only [Fits, ↓reduceIte]; omega)
  have hne : b ≠ bpool := by have := hglob bpool (by simp); bomega
  have hch₉ : Chain bpool (storeMem M₈ b 4 0) := hch₈.of_blocks (storeMem_blocks_ne hne.symm)
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop2_spec (pT := pT) (pP := pP) (sT := sT) (sP := sP) (cT := cT) (cP := cP) (lc := lc') (ls := ls')
    (lp := lp) (lps := lps) (lpr := lpr) (lpa := lpa) (lnl := lnl) hL hp hS hW log₀
    (fun p hp' => hP p (output_eq_out2 ▸ hp')) (fun evs M hw hi => ?_) 8 0 rfl _ [] hi₉ hch₉ .nil
  have hw' : Writes output evs := output_eq_out2 ▸ hw
  have hPc : P (log₀ ++ evs) := hP _ (WritesPre.done hw')
  obtain ⟨blkI, hbI, haI, -⟩ := hi.iblk
  have hfin := hk evs M (.seq [ret0 r₂] (.endBlock [b] (.endBlock [] .stop))) (mA u b) hw' rfl rfl
    (by simpa [Cont.scopes] using hi.ok.freeAll_one hbI haI)
  exact reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq (exec_ret rfl h)))) hPc hfin

end TrackerTheorems.Cells
