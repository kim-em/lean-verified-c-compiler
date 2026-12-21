/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Fill
import TrackerTheorems.Heapsort.Check
import TrackerTheorems.Heapsort.PrintLoop
import TrackerTheorems.Heapsort.BuildSort

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* the locals are allocated (`allocLocals_memOK`) and declared: `seed`
  set to `2463534242`, `serials` and `sum` to 0, `i` and `n` with no
  value (`Base` tracks the memory until `MInv` holds);
* the fill loop writes the records `initL` (`fill_spec`);
* the build loop makes the heap (`build_block`), the sort loop sorts it
  (`sort_block`): the heap then holds `sorted`;
* the check loop never returns 1, and leaves `serialSum` and
  `fingerprint` in `serials` and `sum` (`check_spec`);
* the print loop writes line 0 (`print_loop`), then `print_uint(serials)`,
  `putchar(' ')`, `print_uint(sum)`, `putchar('\n')` write line 1, and
  `return 0`.

Up to the print loop the body makes no event: those steps are silent
segments (`Exec`). No term of `sorted`, `serialSum` or `fingerprint` is
evaluated: they are kept as names, and only the facts of `Text.lean`
are used of them.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The memory before `MInv` -/

/-- **The memory from the locals' allocation until `MInv` holds**: the
blocks below `b` those of `m₀`, sound, with `m₀`'s definitions, the
locals' blocks `b`, ..., `b + 4` private cells (8 bytes for the first
three, 4 for `i` and `n`) and the last ones. -/
structure Base (m₀ : Mem) (b : BlockId) (M : Mem) : Prop where
  low : ∀ c, c < b → M.blocks c = m₀.blocks c
  ok : MemOK M
  ext : M.extDefs = m₀.extDefs
  next : M.next = b + 5
  priv : ∀ c, b ≤ c → c < b + 5 → ∀ blk, M.blocks c = some blk → blk.shared = false
  c0 : CellAt M b 8 8
  c1 : CellAt M (b + 1) 8 8
  c2 : CellAt M (b + 2) 8 8
  c3 : CellAt M (b + 3) 4 4
  c4 : CellAt M (b + 4) 4 4

section
variable {m₀ M : Mem} {b : BlockId}

theorem Base.store (h : Base m₀ b M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 5) (nb : Nat) (v : Int) :
    Base m₀ b (storeMem M c nb v) where
  low c' hc' := by rw [storeMem_blocks_ne (by bomega)]; exact h.low c' hc'
  ok := h.ok.storeMem (h.priv c h1 h2) _ _
  ext := by rw [storeMem_extDefs']; exact h.ext
  next := by rw [storeMem_next]; exact h.next
  priv c' h1' h2' blk hb' := by
    by_cases e : c' = c
    · subst e
      cases hb₀ : M.blocks c' with
      | none => simp [storeMem, hb₀] at hb'
      | some blk₀ =>
        obtain ⟨blk'', hb'', -, hs⟩ := storeMem_flags hb₀ nb v
        rw [hb'] at hb''; cases hb''; rw [hs]; exact h.priv _ h1' h2' blk₀ hb₀
    · exact h.priv c' h1' h2' blk (by rw [← storeMem_blocks_ne e]; exact hb')
  c0 := by rw [storeMem_eq_setMem]; exact cellAt_setMem h.c0
  c1 := by rw [storeMem_eq_setMem]; exact cellAt_setMem h.c1
  c2 := by rw [storeMem_eq_setMem]; exact cellAt_setMem h.c2
  c3 := by rw [storeMem_eq_setMem]; exact cellAt_setMem h.c3
  c4 := by rw [storeMem_eq_setMem]; exact cellAt_setMem h.c4

theorem Base.reset (h : Base m₀ b M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 5) {nb : Nat} {M' : Mem}
    (hr : ResetOf M c nb M') : Base m₀ b M' where
  low c' hc' := by rw [resetOf_blocks_ne hr (by bomega)]; exact h.low c' hc'
  ok := h.ok.resetOf (h.priv c h1 h2) hr
  ext := by rw [resetOf_extDefs hr]; exact h.ext
  next := by rw [resetOf_next hr]; exact h.next
  priv c' h1' h2' blk hb' := by
    by_cases e : c' = c
    · subst e
      cases hb₀ : M.blocks c' with
      | none => rcases hr with rfl | ⟨blk₀, hb₁, -⟩
                · rw [hb₀] at hb'; cases hb'
                · rw [hb₀] at hb₁; cases hb₁
      | some blk₀ =>
        obtain ⟨blk'', hb'', -, hs⟩ := resetOf_flags hr hb₀
        rw [hb'] at hb''; cases hb''; rw [hs]; exact h.priv _ h1' h2' blk₀ hb₀
    · exact h.priv c' h1' h2' blk (by rw [← resetOf_blocks_ne hr e]; exact hb')
  c0 := resetOf_cellAt hr h.c0
  c1 := resetOf_cellAt hr h.c1
  c2 := resetOf_cellAt hr h.c2
  c3 := resetOf_cellAt hr h.c3
  c4 := resetOf_cellAt hr h.c4
end

/-- **The end of a scope of distinct live blocks** keeps the memory sound. -/
theorem memOK_freeAll : ∀ (bs : List BlockId) {M : Mem}, bs.Nodup → (∀ c ∈ bs, ∃ blk, M.blocks c = some blk ∧
    blk.alive = true) → MemOK M → MemOK (M.freeAll bs)
  | [], _, _, _, h => h
  | c :: bs, M, hn, hal, h => by
    obtain ⟨blk, hb, ha⟩ := hal c (by simp)
    simp only [Mem.freeAll, hb]
    have hn' := List.nodup_cons.mp hn
    refine memOK_freeAll bs hn'.2 (fun c' hc' => ?_) (h.free hb ha)
    have hne : c' ≠ c := fun e => hn'.1 (e ▸ hc')
    obtain ⟨blk', hb', ha'⟩ := hal c' (by simp [hc'])
    exact ⟨blk', by simp [Mem.free, Mem.update, hne, hb'], ha'⟩

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide
theorem charArg_sp : charArg ' ' = BitVec.ofInt 32 32 := by decide

section
variable {P : List Event → Prop}

/-- The traces of a write in progress, from those of `output`'s:
`output` is `pre ++ seg ++ rest`, `pre` written in the trace so far. -/
theorem mpre_seg {log₀ : List Event} (hP : ∀ p, WritesPre output p → P (log₀ ++ p)) {pre seg rest : List Char}
    (h : output = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs) (hlog : log = log₀ ++ evs) :
    ∀ p, WritesPre seg p → P (log ++ p) := fun p hp => by
  rw [hlog, List.append_assoc]; exact hP _ (h ▸ (hp.append rest).prepend hw)

/-- The trace so far is allowed. -/
theorem mpre_nil {log₀ : List Event} (hP : ∀ p, WritesPre output p → P (log₀ ++ p)) {pre seg rest : List Char}
    (h : output = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs) (hlog : log = log₀ ++ evs) :
    P log := by
  simpa using mpre_seg hP h hw hlog [] ⟨[], seg, [], (List.nil_append _).symm, .nil, .inl rfl⟩
end

theorem sorted_eq : sorted = downL (buildL 5000 initL 2500) 4999 := rfl

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation, `MainSpec`). -/
theorem main_spec : MainSpecOK := by
  intro L E u bp bc bs bh hL hs P W Q hW log₀ m₀ hok₀ hext₀ hpb₀ hsb₀ hhh₀ hP hk
  have hLp := hL.pl
  have hLs := hL.sift
  have hdis := hL.dis
  haveI := hLp.pre
  have hT := hLp.target
  have hout : output = line0 ++ (decimal serialSum ++ ([' '] ++ (decimal fingerprint ++ ['\n']))) := by
    rw [output, line1]; simp only [List.append_assoc]
  obtain ⟨sT, sP, puT, puP, pcT, pcP, lS, f₀, fc, fs, fh₁, fk, fh₂, fsr, f₁, f₂, b₀, bc', b₁, b₂, ba, bs', s₀, sc,
    s₁, s₂, st, sa, sh₁, sb', sh₂, sh₃, sd, sh₄, ss, ss', c₀, cc, c₁, c₂, ck, ch₁, ch₂, cr, ca, ch₃, cm, ch₄, p₀, pc,
    p₁, p₂, px, ph, pv, pp, ps, pq, lE, e₁, e₂, e₃, e₄, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  -- The block: the locals allocated.
  have hobj : ∀ x ∈ mNames, ∃ lv n al, (Act.start u mainDecl mainBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mainDecl mainBody).unit) lv n al := by
    intro x hx
    have hx' := hx
    simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, 8, 8, mLV_eq u hx, (mLV_ul_int hT (.inl rfl)).obj.local _⟩
    · exact ⟨_, 8, 8, mLV_eq u hx, (mLV_ul_int hT (.inr (.inl rfl))).obj.local _⟩
    · exact ⟨_, 8, 8, mLV_eq u hx, (mLV_ul_int hT (.inr (.inr rfl))).obj.local _⟩
    · exact ⟨_, 4, 4, mLV_eq u hx, (mLV_i_int hT (.inl rfl)).obj.local _⟩
    · exact ⟨_, 4, 4, mLV_eq u hx, (mLV_i_int hT (.inr rfl)).obj.local _⟩
  obtain ⟨m₁, hal, hpush, hcell, hok₁⟩ := allocLocals_memOK hobj hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  have hbase : Base m₀ m₀.next m₁ := {
    low := hpush.old
    ok := hok₁
    ext := hpush.ext
    next := hpush.next
    priv := fun c h1 h2 blk hb' => by
      obtain ⟨blk', hb'', hs', -⟩ := hpush.new c h1 h2
      rw [hb'] at hb''; cases hb''; exact hs'
    c0 := by simpa using hcell 0 (by decide) (mLV_eq u (by simp)) ((mLV_ul_int hT (.inl rfl)).obj.local _)
    c1 := hcell 1 (by decide) (mLV_eq u (by simp)) ((mLV_ul_int hT (.inr (.inl rfl))).obj.local _)
    c2 := hcell 2 (by decide) (mLV_eq u (by simp)) ((mLV_ul_int hT (.inr (.inr rfl))).obj.local _)
    c3 := hcell 3 (by decide) (mLV_eq u (by simp)) ((mLV_i_int hT (.inl rfl)).obj.local _)
    c4 := hcell 4 (by decide) (mLV_eq u (by simp)) ((mLV_i_int hT (.inr rfl)).obj.local _) }
  have hlt : bp < m₀.next ∧ bc < m₀.next ∧ bs < m₀.next ∧ bh < m₀.next := by
    obtain ⟨⟨blk, hb₁, -⟩, blk', hb₂, -⟩ := hpb₀
    obtain ⟨blk'', hb₃, -⟩ := hsb₀
    obtain ⟨blk₄, hb₄, -⟩ := hhh₀
    exact ⟨hfr hb₁, hfr hb₂, hfr hb₃, hfr hb₄⟩
  generalize m₁ = M₁ at hbase hal ⊢
  generalize hb : m₀.next = b at hbase hlt ⊢
  have hA := mA_start (u := u) (b := b)
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned long seed = 2463534242UL, serials = 0, sum = 0;`
  refine reach_of_rule (exec_initInt hA.seed (mA_localVar u b (by simp)) (mLV_ul_int hT (.inl rfl)) hbase.c0
    (v := 2463534242) rfl) hP₀ ?_
  have hB₂ := hbase.store (Nat.le_refl _) (by bomega) 8 2463534242
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_of_rule (exec_initInt hA.serials (mA_localVar u b (by simp)) (mLV_ul_int hT (.inr (.inl rfl))) hB₂.c1
    (mpv_cUL0 hT _ _)) hP₀ ?_
  have hB₃ := hB₂.store (c := b + 1) (by bomega) (by bomega) 8 0
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_of_rule (exec_initInt hA.sum (mA_localVar u b (by simp)) (mLV_ul_int hT (.inr (.inr rfl))) hB₃.c2
    (mpv_cUL0 hT _ _)) hP₀ ?_
  have hB₄ := hB₃.store (c := b + 2) (by bomega) (by bomega) 8 0
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i, n;`
  refine Exec.reach (exec_initNone_post hA.i (mA_localVar u b (by simp)) (by rw [mLV_i (.inl rfl)]; rfl)
    (by rw [mLV_i (.inl rfl), hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₅, hr₅, rfl⟩
  have hB₅ := hB₄.reset (c := b + 3) (by bomega) (by bomega) hr₅
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post hA.n (mA_localVar u b (by simp)) (by rw [mLV_i (.inr rfl)]; rfl)
    (by rw [mLV_i (.inr rfl), hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₆, hr₆, rfl⟩
  have hB₆ := hB₅.reset (c := b + 4) (by bomega) (by bomega) hr₆
  -- The values of `seed`, `serials` and `sum` there.
  have hcx : cellVal M₆ b 8 false 8 = some ((2463534242 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₆ (by bomega)), cellVal_eqB (resetOf_blocks_ne hr₅ (by bomega)),
      cellVal_storeMem_ne (by bomega), cellVal_storeMem_ne (by bomega), cellVal_storeMem' hbase.c0]
    rfl
  have hcsr : cellVal M₆ (b + 1) 8 false 8 = some ((0 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₆ (by bomega)), cellVal_eqB (resetOf_blocks_ne hr₅ (by bomega)),
      cellVal_storeMem_ne (by bomega), cellVal_storeMem' hB₂.c1]
    rfl
  have hcsm : cellVal M₆ (b + 2) 8 false 8 = some ((0 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₆ (by bomega)), cellVal_eqB (resetOf_blocks_ne hr₅ (by bomega)),
      cellVal_storeMem' hB₃.c2]
    rfl
  -- The fill loop's block: `i = 0;`, then the loop.
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, f₀[0]!, rfl, hA.i, rfl, hA.declVol (by simp),
    access_int hT⟩, hB₆.c3, mpv_cI 0 _⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hB₇ := hB₆.store (c := b + 3) (by bomega) (by bomega) 4 0
  have hi₀ : MInv L E u bp bc bs bh b (seedPre 0) 0 0 ((0 : Nat) : Int) none (fillA 0) (storeMem M₆ (b + 3) 4 0) := {
    target := hT
    ok := hB₇.ok
    ext := hext₀.of_ext hB₇.ext
    pb := by
      obtain ⟨⟨blk, hb₁, ha, hk'⟩, blk', hb₂, ha', hk''⟩ := hpb₀
      exact ⟨⟨blk, by rw [hB₇.low _ hlt.1, hb₁], ha, hk'⟩, blk', by rw [hB₇.low _ hlt.2.1, hb₂], ha', hk''⟩
    sb := by
      obtain ⟨blk, hb₁, ha, hk'⟩ := hsb₀
      exact ⟨blk, by rw [hB₇.low _ hlt.2.2.1, hb₁], ha, hk'⟩
    hh := (hhh₀.of_blocks (hB₇.low _ hlt.2.2.2)).congr fillA_zero
    fits := fits_fillA 0
    lt := hlt
    dis := hdis
    next := by rw [hB₇.next]; bomega
    cx := by rw [cellVal_storeMem_ne (by bomega)]; exact hcx
    csr := by rw [cellVal_storeMem_ne (by bomega)]; exact hcsr
    csm := by rw [cellVal_storeMem_ne (by bomega)]; exact hcsm
    ci := by rw [cellVal_storeMem' hB₆.c3]; rfl
    cn := hB₇.c4
    vn := fun _ h => by cases h
    priv := hB₇.priv }
  refine Exec.reach (fill_spec (lc := fc) (ls := fs) (lh₁ := fh₁) (lk := fk) (lh₂ := fh₂) (lsr := fsr) (l₁ := f₁)
    (l₂ := f₂) hLs hA (Q := fun st => ∃ M, st = .stmt .null _ (mA u b) [] M ∧
      MInv L E u bp bc bs bh b (seedPre 5000) 0 0 5000 none initL M)
    (fun M hi => .done ⟨M, rfl, hi⟩) 5000 0 rfl _ hi₀) hP₀ ?_
  rintro _ ⟨M₈, rfl, hi₈⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₀ ?_
  -- The build loop's block.
  refine Exec.reach (build_block (sT := sT) (sP := sP) (b₀ := b₀) (lc := bc') (l₁ := b₁) (l₂ := b₂) (la := ba)
    (ls := bs') hLs hs hA hi₈ (Q := fun st => ∃ A M, st = .stmt .null _ A [] M ∧ MA u b A ∧
      MInv L E u bp bc bs bh b (seedPre 5000) 0 0 (-1) none (buildL 5000 initL 2500) M)
    (fun A M hA' hi => .done ⟨A, M, rfl, hA', hi⟩)) hP₀ ?_
  rintro _ ⟨A₉, M₉, rfl, hA₉, hi₉⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- The sort loop's block.
  refine Exec.reach (sort_block (sT := sT) (sP := sP) (s₀ := s₀) (lc := sc) (l₁ := s₁) (l₂ := s₂) (lt := st)
    (la := sa) (lh₁ := sh₁) (lb := sb') (lh₂ := sh₂) (lh₃ := sh₃) (ld := sd) (lh₄ := sh₄) (ls := ss) (ls' := ss')
    hLs hs hA₉ hi₉ (Q := fun st => ∃ A M, st = .stmt .null _ A [] M ∧ MA u b A ∧
      MInv L E u bp bc bs bh b (seedPre 5000) 0 0 (-1) (some 0) sorted M)
    (fun A M hA' hi => .done ⟨A, M, rfl, hA', by rw [sorted_eq]; exact hi⟩)) hP₀ ?_
  rintro _ ⟨A₁₀, M₁₀, rfl, hA₁₀, hi₁₀⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- The check loop's block: `i = 0;`, then the loop.
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, c₀[0]!, rfl, hA₁₀.i, rfl,
    hA₁₀.declVol (by simp), access_int hT⟩, cellAt_of_cellVal hi₁₀.ci, mpv_cI 0 _⟩) hP₀
    (reach_of_rule exec_nullSeq hP₀ ?_)
  have hi₁₁ := hi₁₀.storeI (i' := ((0 : Nat) : Int)) (by omega) (by omega)
  refine Exec.reach (check_spec (lc := cc) (l₁ := c₁) (l₂ := c₂) (lk := ck) (lh₁ := ch₁) (lh₂ := ch₂) (lr := cr)
    (la := ca) (lh₃ := ch₃) (lm := cm) (lh₄ := ch₄) hLs hA₁₀ (Q := fun st => ∃ M, st = .stmt .null _ A₁₀ [] M ∧
      MInv L E u bp bc bs bh b (seedPre 5000) serialSum fingerprint 5000 (some 0) sorted M)
    (fun M hi => .done ⟨M, rfl, hi⟩) 5000 0 rfl _ hi₁₁) hP₀ ?_
  rintro _ ⟨M₁₂, rfl, hi₁₂⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₀ ?_
  -- The print loop's block: `i = 0;`, then the loop.
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, p₀[0]!, rfl, hA₁₀.i, rfl,
    hA₁₀.declVol (by simp), access_int hT⟩, cellAt_of_cellVal hi₁₂.ci, mpv_cI 0 _⟩) hP₀
    (reach_of_rule exec_nullSeq hP₀ ?_)
  have hi₁₃ := hi₁₂.storeI (i' := ((0 : Nat) : Int)) (by omega) (by omega)
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine print_loop (puT := puT) (puP := puP) (pcT := pcT) (pcP := pcP) (lc := pc) (l₁ := p₁) (l₂ := p₂) (lx := px)
    (lh := ph) (lv := pv) (lp := pp) (ls := ps) (lq := pq) hLp hLs hA₁₀ hW log₀
    (fun p hp => hP p (hout ▸ hp.append _)) (fun evs₁ M hw₁ hi₁₄ => ?_) 10 0 rfl _ [] hi₁₃ .nil
  have h₂ : output = (line0 ++ decimal serialSum) ++ ([' '] ++ (decimal fingerprint ++ ['\n'])) := by
    rw [hout, List.append_assoc]
  have h₃ : output = (line0 ++ decimal serialSum ++ [' ']) ++ (decimal fingerprint ++ ['\n']) := by
    rw [hout]; simp only [List.append_assoc]
  have h₄ : output = (line0 ++ decimal serialSum ++ [' '] ++ decimal fingerprint) ++ (['\n'] ++ []) := by
    rw [hout]; simp only [List.append_assoc, List.append_nil]
  have hPa : P (log₀ ++ evs₁) := mpre_nil hP hout hw₁ rfl
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  -- `print_uint(serials);`
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hA₁₀ hLp.resolve)
    (mpv_rdUL hT hA₁₀ (.inr (.inl rfl)) hA₁₀.serials hi₁₄.csr _ _) _ .src) hPa ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_puReadyM hLp hW hA₁₀ hi₁₄ rfl serialSum_lt hfa (mpre_seg hP hout hw₁ rfl)
    fun evs₂ M₂ hw₂ hi₂ => ?_
  have hw₁₂ : Writes (line0 ++ decimal serialSum) (evs₁ ++ evs₂) := hw₁.append hw₂
  have hl₂ : log₀ ++ evs₁ ++ evs₂ = log₀ ++ (evs₁ ++ evs₂) := List.append_assoc _ _ _
  have hPb := mpre_nil hP h₂ hw₁₂ hl₂
  refine reach_of_rule exec_nullSeq hPb ?_
  -- `putchar(' ');`
  refine only_exprS.reach hPb ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hA₁₀ hLp.resolvePc) (v := 32) rfl _ .src) hPb ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_pcReadyM hLp hW hA₁₀ hi₂ rfl charArg_sp hfa (mpre_seg hP h₂ hw₁₂ hl₂) fun evs₃ M₃ hw₃ hi₃ => ?_
  have hw₁₃ : Writes (line0 ++ decimal serialSum ++ [' ']) (evs₁ ++ evs₂ ++ evs₃) := hw₁₂.append hw₃
  have hl₃ : log₀ ++ evs₁ ++ evs₂ ++ evs₃ = log₀ ++ (evs₁ ++ evs₂ ++ evs₃) := by simp only [List.append_assoc]
  have hPc := mpre_nil hP h₃ hw₁₃ hl₃
  refine reach_of_rule exec_nullSeq hPc ?_
  -- `print_uint(sum);`
  refine only_exprS.reach hPc ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hA₁₀ hLp.resolve)
    (mpv_rdUL hT hA₁₀ (.inr (.inr rfl)) hA₁₀.sum hi₃.csm _ _) _ .src) hPc ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_puReadyM hLp hW hA₁₀ hi₃ rfl (by have := fingerprint_lt; omega) hfa (mpre_seg hP h₃ hw₁₃ hl₃)
    fun evs₄ M₄ hw₄ hi₄ => ?_
  have hw₁₄ := hw₁₃.append hw₄
  have hl₄ : log₀ ++ evs₁ ++ evs₂ ++ evs₃ ++ evs₄ = log₀ ++ (evs₁ ++ evs₂ ++ evs₃ ++ evs₄) := by
    simp only [List.append_assoc]
  have hPd := mpre_nil hP h₄ hw₁₄ hl₄
  refine reach_of_rule exec_nullSeq hPd ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPd ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_global_m hA₁₀ hLp.resolvePc) (v := 10) rfl _ .src) hPd ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_pcReadyM hLp hW hA₁₀ hi₄ rfl charArg_nl hfa (mpre_seg hP h₄ hw₁₄ hl₄) fun evs₅ M₅' hw₅ hi₅ => ?_
  have hw : Writes output (evs₁ ++ evs₂ ++ evs₃ ++ evs₄ ++ evs₅) := by
    rw [hout]; have := hw₁₄.append hw₅; simpa only [List.append_assoc] using this
  have hPe := hP _ (WritesPre.done hw)
  -- `return 0;`
  have hfree : MemOK (M₅'.freeAll (List.range' b 5)) := by
    refine memOK_freeAll _ List.nodup_range' (fun c hc => ?_) hi₅.ok
    obtain ⟨k, hk5, rfl⟩ := List.mem_range'.mp hc
    simpa using hi₅.alive hk5
  have hfin := hk _ _ (.seq [.ret (some (cI 0 lE[7]!))] (.endBlock (List.range' b 5) (.endBlock [] .stop))) A₁₀ hw
    hA₁₀.fn hA₁₀.resDest (by simpa [Cont.scopes] using hfree)
  simp only [List.append_assoc] at hPe hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPe hfin

end TrackerTheorems.Heapsort
