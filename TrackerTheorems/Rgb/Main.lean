/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Loop1
import TrackerTheorems.Rgb.Loop2

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `a` and `sum` are allocated, and `sum` is set to 0;
* the first loop writes the first line (`loop1_spec`);
* the second loop computes the checksum, silently (`loop2_spec`);
* `print_rgb(sum & 0xffffffu)` writes the checksum's colour
  (`PrintSpec`);
* `putchar('\n')`, then `return 0`.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The block of `main`'s local `x`, allocated in `M`. -/
abbrev lAlloc (L : Linked) (u : Nat) (x : String) (M : Mem) : Mem × BlockId :=
  M.alloc 4 (localAlign L.target (L.comps u) (mLV x)) (L.declTy u (mLV x).type) (volRanges L.target (L.comps u) 4 (mLV x).type)
    (localKind (mLV x).type) .unit (regLikeIn mainBody (mLV x))

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem lAlloc_eq {x : String} (hx : x = "a" ∨ x = "sum") (M : Mem) :
    lAlloc L u x M = M.alloc 4 4 (L.declTy u (mLV x).type) [] (.object true) .unit (regLikeIn mainBody (mLV x)) := by
  simp only [lAlloc, mLV_type hx]
  rw [hT]; rcases hx with rfl | rfl <;> rfl

/-- `main`'s locals allocated, `a` at `M.next` and `sum` after it. -/
theorem allocLocals_main {M : Mem} (hpl₁ : ∃ pl, Consistent (lAlloc L u "a" M).1 pl)
    (hpl₂ : ∃ pl, Consistent (lAlloc L u "sum" (lAlloc L u "a" M).1).1 pl) :
    AllocLocals L (Act.start u mainDecl mainBody) M ["a", "sum"] (mA u M.next)
      (lAlloc L u "sum" (lAlloc L u "a" M).1).1 [M.next, M.next + 1] := by
  have h : AllocLocals L (Act.start u mainDecl mainBody) M ["a", "sum"]
      (((Act.start u mainDecl mainBody).bind "a" (lAlloc L u "a" M).2).bind "sum"
        (lAlloc L u "sum" (lAlloc L u "a" M).1).2)
      (lAlloc L u "sum" (lAlloc L u "a" M).1).1 [(lAlloc L u "a" M).2, (lAlloc L u "sum" (lAlloc L u "a" M).1).2] :=
    AllocLocals.cons (mLV_eq u (.inl rfl)) (by rw [mLV_type (.inl rfl), hT]; rfl) hpl₁
      (AllocLocals.cons (mLV_eq u (.inr rfl)) (by rw [mLV_type (.inr rfl), hT]; rfl) hpl₂ .nil)
  have e₁ : (lAlloc L u "a" M).2 = M.next := by simp [Mem.alloc]
  have e₂ : (lAlloc L u "sum" (lAlloc L u "a" M).1).2 = M.next + 1 := by simp [Mem.alloc]
  rw [e₁, e₂] at h
  exact h
end

theorem memOK_freeAll_two {m : Mem} (h : MemOK m) {b c : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (ha : blk.alive = true) (hc : m.blocks c = some blk') (ha' : blk'.alive = true) (hne : c ≠ b) :
    MemOK (m.freeAll [b, c]) := by
  have hc' : (m.free b blk).blocks c = some blk' := by simp [Mem.free, Mem.update, hne, hc]
  simp only [Mem.freeAll, hb]
  exact (h.free hb ha).freeAll_one hc' ha'

section
variable {L : Linked} {E : EnvSpec} {u bb bp bc bh N : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, and the blocks of
`print_rgb`, `putchar`, `hex` and `blend` live), with the traces of
those calls in progress allowed (`P`) and every state waiting in a call
of `putchar` allowed (`W`), a derivation of `Reach` from its entry to
its `return 0`, the calls made (`Writes output`), each having returned
as the contract allows, from which the continuation `hk` goes on; the
states waiting in a call (where the environment may idle, or break its
contract) are its allowed waits. -/
theorem main_spec (hL : Link L u bb N) (hLp : PrLink L E u bp bc bh) (hp : PrintSpec L E u bp bc bh)
    (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀)
    (hpb₀ : PrBlocks u bp bc bh m₀) (hbl₀ : BlendBlock u bb m₀) (hN₀ : N ≤ m₀.next)
    (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output evs → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mA u m₀.next) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hLp.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  have hlt : ∀ b', b' ∈ [bb, bp, bc, bh] → b' < N := by
    intro b' hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    · exact hL.globals _ _ hL.resolve
    · exact hL.globals _ _ hLp.resolve
    · exact hL.globals _ _ hLp.resolvePc
    · exact hL.globals _ _ hLp.resolveHex
  obtain ⟨pT', pP, bT, bP, cT, cP, lz, l₁, l₂, lp, lb, lq, lc, lz', m₁, m₂, ls, lm, lb', lf, ll, lg, li, r₁, r₂,
    hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], rfl, .nil, .inl rfl⟩
  -- The block: `a` and `sum` allocated.
  have hokA : MemOK (lAlloc L u "a" m₀).1 := by
    rw [lAlloc_eq hT (.inl rfl)]; exact hok₀.alloc (by decide) (by decide)
  have hokS : MemOK (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1 := by
    rw [lAlloc_eq hT (.inr rfl)]; exact hokA.alloc (by decide) (by decide)
  refine reach_of_rule (exec_block (allocLocals_main hT hokA.minv.consistent hokS.minv.consistent)) hP₀ ?_
  have hnx₂ : (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1.next = m₀.next + 2 := by simp [Mem.alloc]
  have hblk₂ : ∀ c, c = m₀.next ∨ c = m₀.next + 1 → ∃ blk, (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1.blocks c = some blk ∧
      blk.alive = true ∧ blk.shared = false := by
    rintro c (rfl | rfl)
    · rw [lAlloc_eq hT (.inr rfl), alloc_blocks_ne (by simp [Mem.alloc]), lAlloc_eq hT (.inl rfl)]
      simp [Mem.alloc, Mem.update]
    · rw [lAlloc_eq hT (.inr rfl), lAlloc_eq hT (.inl rfl)]
      simp [Mem.alloc, Mem.update]
  have hcellA : CellAt (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1 m₀.next 4 4 := by
    rw [lAlloc_eq hT (.inr rfl)]
    obtain ⟨blk, hblk, hrest⟩ : CellAt (lAlloc L u "a" m₀).1 m₀.next 4 4 := by
      rw [lAlloc_eq hT (.inl rfl)]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
    exact ⟨blk, by rw [alloc_blocks_ne (by simp [Mem.alloc]), hblk], hrest⟩
  have hcellS : CellAt (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1 (m₀.next + 1) 4 4 := by
    rw [lAlloc_eq hT (.inr rfl)]
    have : (lAlloc L u "a" m₀).1.next = m₀.next + 1 := by simp [Mem.alloc]
    rw [← this]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
  have hold₂ : ∀ c, c < m₀.next → (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1.blocks c = m₀.blocks c := fun c hc => by
    rw [lAlloc_eq hT (.inr rfl), alloc_blocks_ne (by simp [Mem.alloc]; bomega), lAlloc_eq hT (.inl rfl),
      alloc_blocks_ne (by bomega)]
  have hext₂ : (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1.extDefs = m₀.extDefs := by
    rw [lAlloc_eq hT (.inr rfl), lAlloc_eq hT (.inl rfl)]; rfl
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  generalize (lAlloc L u "sum" (lAlloc L u "a" m₀).1).1 = M₂ at hokS hnx₂ hblk₂ hcellA hcellS hold₂ hext₂ ⊢
  generalize hb : m₀.next = b at hk hN₀ hnx₂ hblk₂ hcellA hcellS hold₂ hfr ⊢
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned a;`
  refine Exec.reach (exec_initNone_post (mA_a u b) (mA_localVar u b (.inl rfl)) (by rw [mLV_type (.inl rfl)]; rfl)
    (by rw [mLV_type (.inl rfl), hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₃, hr, rfl⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned sum = 0;`
  have hcellS₃ : CellAt M₃ (b + 1) 4 4 := by
    obtain ⟨blk, hblk, hrest⟩ := hcellS
    exact ⟨blk, by rw [resetOf_blocks_ne hr (by bomega), hblk], hrest⟩
  have hcellA₃ : CellAt M₃ b 4 4 := resetOf_cellAt hr hcellA
  refine reach_of_rule (exec_initInt (mA_sum u b) (mA_localVar u b (.inr rfl)) (mLV_int hT (.inr rfl)) hcellS₃
    (pv_cvI hT (k := .assign) rfl (by decide) (by decide) _ _)) hP₀ ?_
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `a = 0;`
  have hcellA₄ : CellAt (storeMem M₃ (b + 1) 4 0) b 4 4 := cellAt_storeMem_ne (by bomega) hcellA₃
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "a", tU, lz[0]!, rfl, mA_a u b, rfl,
    declVol_mA (.inl rfl), access_tU hT⟩, hcellA₄, pv_cvI hT (k := .assign) rfl (by decide) (by decide) _ _⟩)
    hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- The first loop's memory at its start.
  have hrA : ∀ {blk}, M₂.blocks b = some blk → blk.shared = false := fun h => by
    obtain ⟨blk', hb', -, hs⟩ := hblk₂ b (.inl rfl); rw [h] at hb'; cases hb'; exact hs
  obtain ⟨blkA, hbA, haA, hsA⟩ := hblk₂ b (.inl rfl)
  obtain ⟨blkS, hbS, haS, hsS⟩ := hblk₂ (b + 1) (.inr rfl)
  obtain ⟨blkA₃, hbA₃, haA₃, hsA₃⟩ := resetOf_flags hr hbA
  have hbS₃ : M₃.blocks (b + 1) = some blkS := by rw [resetOf_blocks_ne hr (by bomega), hbS]
  have hok₃ : MemOK M₃ := hokS.resetOf (fun blk h => hrA h) hr
  have hokS₄ : MemOK (storeMem M₃ (b + 1) 4 0) :=
    hok₃.storeMem (fun blk h => by rw [hbS₃] at h; cases h; exact hsS) 4 0
  obtain ⟨blkS₄, hbS₄, haS₄, hsS₄⟩ := storeMem_flags hbS₃ 4 0
  have hbA₄ : (storeMem M₃ (b + 1) 4 0).blocks b = some blkA₃ := by rw [storeMem_blocks_ne (by bomega), hbA₃]
  generalize hM₅ : storeMem (storeMem M₃ (b + 1) 4 0) b 4 0 = M₅
  have hold₅ : ∀ c, c < b → M₅.blocks c = m₀.blocks c := fun c hc => by
    rw [← hM₅, storeMem_blocks_ne (by bomega), storeMem_blocks_ne (by bomega), resetOf_blocks_ne hr (by bomega),
      hold₂ c hc]
  have hi₀ : RInv L E u bb bp bc bh N b (51 * 0) 0 M₅ := {
    target := hT
    ok := by rw [← hM₅]; exact hokS₄.storeMem (fun blk h => by rw [hbA₄] at h; cases h; rw [hsA₃, hsA]) 4 0
    ext := hext₀.of_ext (by rw [← hM₅, storeMem_extDefs', storeMem_extDefs', resetOf_extDefs hr, hext₂])
    pb := by
      obtain ⟨⟨blk, hb₁, ha, hk'⟩, ⟨blk', hb₂, ha', hk''⟩, blk'', hb₃, hrest⟩ := hpb₀
      exact ⟨⟨blk, by rw [hold₅ _ (hfr hb₁), hb₁], ha, hk'⟩, ⟨blk', by rw [hold₅ _ (hfr hb₂), hb₂], ha', hk''⟩,
        blk'', by rw [hold₅ _ (hfr hb₃), hb₃], hrest⟩
    bl := by
      obtain ⟨blk, hb₁, ha, hk'⟩ := hbl₀
      exact ⟨blk, by rw [hold₅ _ (hfr hb₁), hb₁], ha, hk'⟩
    hN := hN₀
    next := by rw [← hM₅, storeMem_next, storeMem_next, resetOf_next hr, hnx₂]; bomega
    ca := by
      rw [← hM₅, cellVal_storeMem' hcellA₄]; rfl
    cs := by
      rw [← hM₅, cellVal_storeMem_ne (show b + 1 ≠ b by bomega), cellVal_storeMem' hcellS₃]; rfl
    ablk := by
      obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hbA₄ 4 0
      exact ⟨blk', by rw [← hM₅]; exact hb', ha'.trans (haA₃.trans haA), hs'.trans (hsA₃.trans hsA)⟩
    sblk := ⟨blkS₄, by rw [← hM₅, storeMem_blocks_ne (show b + 1 ≠ b by bomega), hbS₄], haS₄.trans haS,
      hsS₄.trans hsS⟩ }
  -- The first loop.
  have hout : output = out1 6 ++ (rgbText (checksum &&& 0xffffff) ++ ['\n']) := by
    rw [output, line0_eq, List.append_assoc]
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop1_spec (pT' := pT') (pP := pP) (bT := bT) (bP := bP) (cT := cT) (cP := cP) (l₁ := l₁) (l₂ := l₂)
    (lp := lp) (lb := lb) (lq := lq) (lc := lc) hL hLp hp hlt hW log₀
    (fun p hp' => hP p (hout ▸ hp'.append _)) (fun evs₁ M hw₁ hi₁ => ?_) 6 0 rfl _ [] hi₀ .nil
  have hPa : P (log₀ ++ evs₁) := hP _ (hout ▸ (WritesPre.done hw₁).append _)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  -- The second loop.
  refine reach_of_rule exec_block_nil hPa (reach_of_rule exec_nullSeq hPa ?_)
  have hcA : CellAt M b 4 4 := cellAt_of_cellVal hi₁.ca
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "a", tU, lz'[0]!, rfl, mA_a u b, rfl,
    declVol_mA (.inl rfl), access_tU hT⟩, hcA, pv_cvI hT (k := .assign) rfl (by decide) (by decide) _ _⟩)
    hPa (reach_of_rule exec_nullSeq hPa ?_)
  have hi₂ : RInv L E u bb bp bc bh N b 0 (sumAfter 0) (storeMem M b 4 0) := hi₁.storeA hlt (x' := 0) (by decide)
  refine Exec.reach (loop2_spec (bT := bT) (bP := bP) (m₁ := m₁) (m₂ := m₂) (ls := ls) (lm := lm) (lb := lb') hL hlt
    (Q := fun st => ∃ M', st = .stmt .null _ (mA u b) [] M' ∧ RInv L E u bb bp bc bh N b 256 checksum M')
    (fun M' hi' => .done ⟨M', rfl, hi'⟩) 256 0 rfl _ hi₂) hPa ?_
  rintro _ ⟨M₆, rfl, hi₆⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  -- `print_rgb(sum & 0xffffffu);`
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock (mX L u b) (.global "print_rgb" none) = some bp from hLp.resolve) (pv_low hT hi₆.cs ll) _ .src)
    hPa ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  have hcv : checksum &&& 16777215 < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine reach_ready1_internal notAsm_discard hfa (pr_callsInternal hLp hi₆.pb)
    ⟨_, pr_callStep hLp rfl hi₆.ok hi₆.pb rfl hcv hfa⟩ hPa fun st hs => ?_
  rw [pr_callStep_inv hLp hi₆.pb hcv hs]
  have hPl : ∀ p, WritesPre (rgbText (checksum &&& 0xffffff) ++ ['\n']) p → P (log₀ ++ evs₁ ++ p) := fun p hp' => by
    rw [List.append_assoc]; exact hP _ (hout ▸ hp'.prepend hw₁)
  refine hp hW _ hcv M₆ (log₀ ++ evs₁) _ hi₆.ok hi₆.ext hi₆.pb (fun p hp' => hPl p (hp'.append _))
    fun evs₂ M₇ a' hw₂ hfn hk₂ hok₂ hext₂ => ?_
  have hi₇ := hi₆.keepsE hk₂ hok₂ hext₂
  have hPb : P (log₀ ++ evs₁ ++ evs₂) := hPl _ ((WritesPre.done hw₂).append _)
  refine reach_of_rule (fun h => exec_retVoid (by rw [hfn]; exact prDecl_noreturn L) h) hPb ?_
  refine reach_of_rule exec_nullSeq hPb ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPb ?_
  obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩, -⟩ := hi₇.pb
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock (mX L u b) (.global "putchar" none) = some bc from hLp.resolvePc) (v := 10) rfl _ .src) hPb ?_
  rintro _ ⟨fpa', hfa', rfl⟩
  refine reach_putchar hW hLp.contract hLp.noret notAsm_discard hfa' ⟨blkc, hbc, halc, hkc⟩ rfl
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi₇.ext.callOK hd₀ rfl _) hok₂.envClosed hPb ?_ ?_
  · intro sp
    rw [List.append_assoc, ← charArg_nl]
    exact hPl _ (WritesPre.call hw₂)
  intro sp hh t' knr rv ops hx hr'
  rw [← charArg_nl] at hr' ⊢
  have hw : Writes output (evs₁ ++ (evs₂ ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp,
      .extRet (some (.mk 32 rv)) ops])) := by
    rw [hout]; exact hw₁.append (hw₂.append (Writes.single hr'))
  have hPc := hP _ (WritesPre.done hw)
  have hi₈ := hi₇.bindExt hx
  -- `return 0;`
  obtain ⟨blkA', hbA', haA', -⟩ := hi₈.ablk
  obtain ⟨blkS', hbS', haS', -⟩ := hi₈.sblk
  have hfin := hk _ _ (.seq [ret0 r₂] (.endBlock [b, b + 1] (.endBlock [] .stop))) hw
    (by simpa [Cont.scopes] using memOK_freeAll_two hi₈.ok hbA' haA' hbS' haS' (by bomega))
  simp only [List.append_assoc] at hPc hfin ⊢
  exact reach_of_rule (fun h => only_discardV.exec (exec_nullSeq (exec_ret rfl h))) hPc hfin
end

end TrackerTheorems.Rgb
