/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.PrintFacts
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Writes

/-!
# `print_rgb` makes the calls of `putchar` for `rgbText v`

`print_rgb`'s specification, `PrintSpec`, holds of every link and
environment with `PrLink` (`printSpecOK`). From its entry, the body
declares `i`, calls `putchar('#')`, and runs its loop
`for (i = 20; i >= 0; i -= 4) putchar(hex[(v >> i) & 15u]);` by
induction on the passes left (`loop_spec`): the invariant (`PrInv`) is
that after `j` passes `i` is `20 - 4 j` and the calls made are those for
`#` and the first `j` digits of `hexOf v` (`hexPre`), the caller's
blocks as they were and the frame's two blocks pushed (`PushedE`). At
the end the frame's blocks die and the caller's memory is kept but for
the record of the external calls (`KeepsE.frame`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The digits -/

/-- The digit the loop's pass `j` prints, `hex[(v >> (20 - 4 j)) & 15u]`. -/
def hexAt (v j : Nat) : Char := hexDigit ((v >>> (20 - 4 * j)) &&& 15)

/-- The digits of the loop's first `j` passes. -/
def hexPre (v j : Nat) : List Char := (List.range j).map (hexAt v)

theorem hexPre_succ (v j : Nat) : hexPre v (j + 1) = hexPre v j ++ [hexAt v j] := by
  simp [hexPre, List.range_succ]

theorem hexOf_eq (v : Nat) : hexOf v = hexPre v 6 := by
  simp [hexOf, hexPre, hexAt, List.range_succ]

theorem hexPre_prefix (v : Nat) {j n : Nat} (h : j ≤ n) : ∃ rest, hexPre v n = hexPre v j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ [hexAt v n], by rw [hexPre_succ, hr, List.append_assoc]⟩

/-! ### The loop's invariant -/

/-- **The memory of `print_rgb`'s loop after `j` passes**, from the
caller's `m` and the argument `v`: sound and with no definition of
`putchar` but one the calls fix; the frame (the parameter's block
`m.next`, pushed at the entry, and `i`'s, `m.next + 1`) pushed onto the
entry memory, up to the definitions bound; `i` equal to `20 - 4 j`, its
block live and private. -/
structure PrInv (L : Linked) (E : EnvSpec) (u : Nat) (m : Mem) (v j : Nat) (M : Mem) : Prop where
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pe : PushedE (prEntry L u m v) M 1
  ci : cellVal M (m.next + 1) 4 true 4 = some (20 - 4 * (j : Int))
  iblk : ∃ blk, M.blocks (m.next + 1) = some blk ∧ blk.alive = true ∧ blk.shared = false

/-- The facts of the entry memory the proof uses. -/
structure PrEntryOK (L : Linked) (u : Nat) (m : Mem) (v : Nat) : Prop where
  pushed : Pushed m (prEntry L u m v) 1
  cv : cellVal (prEntry L u m v) m.next 4 false 4 = some (v : Int)
  vblk : ∃ blk, (prEntry L u m v).blocks m.next = some blk ∧ blk.alive = true

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {m : Mem} {v j : Nat} {M : Mem}

theorem PrInv.old (h : PrInv L E u m v j M) (he : PrEntryOK L u m v) {b : BlockId} (hb : b < m.next) :
    M.blocks b = m.blocks b := by
  rw [h.pe.old (b := b) (by rw [he.pushed.next]; bomega), he.pushed.old b hb]

theorem PrInv.cv (h : PrInv L E u m v j M) (he : PrEntryOK L u m v) : cellVal M m.next 4 false 4 = some (v : Int) := by
  rw [← he.cv]; simp only [cellVal, h.pe.old (b := m.next) (by rw [he.pushed.next]; bomega)]

theorem PrInv.blocks (h : PrInv L E u m v j M) (he : PrEntryOK L u m v) (hf : VerifiedCC.Logic.Mem.Fresh m)
    {bp bc bh : Nat} (hb : PrBlocks u bp bc bh m) : PrBlocks u bp bc bh M := by
  have hlt : ∀ {b blk}, m.blocks b = some blk → b < m.next := fun hb =>
    Nat.lt_of_not_le fun h' => by rw [hf _ h'] at hb; cases hb
  obtain ⟨⟨blk, hb₁, ha, hk⟩, ⟨blk', hb₂, ha', hk'⟩, blk'', hb₃, hrest⟩ := hb
  exact ⟨⟨blk, by rw [h.old he (hlt hb₁), hb₁], ha, hk⟩, ⟨blk', by rw [h.old he (hlt hb₂), hb₂], ha', hk'⟩,
    blk'', by rw [h.old he (hlt hb₃), hb₃], hrest⟩

/-- **A pass**: the call of `putchar`, whose definition it may fix, then
`i -= 4`. -/
theorem PrInv.step (h : PrInv L E u m v j M) (he : PrEntryOK L u m v) {hh : Nat} {t : FunType} {knr : Bool} {x : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int x] hh t knr) (hj : j ≤ 5) :
    PrInv L E u m v (j + 1) (storeMem (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int x]⟩) (m.next + 1) 4 (20 - 4 * ((j + 1 : Nat) : Int)))
    where
  ok := (h.ok.recordExt _ _ _).storeMem
    (fun blk hb => by
      obtain ⟨blk', hb', -, hs⟩ := h.iblk; change M.blocks _ = _ at hb; rw [hb'] at hb; cases hb; exact hs) _ _
  ext := (ExtInv.recordExt rfl hx).of_ext storeMem_extCalls'
  pe := (h.pe.recordExt _ _ _).store (by rw [he.pushed.next]; exact Nat.le_refl _) _ _
  ci := by
    rw [cellVal_storeMem' (cellAt_of_cellVal (m := M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int x]⟩) h.ci)]
    rw [wrapInt_signed (by omega) (by omega) (by decide)]
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags (m := M.recordExt "putchar" hh _) hb 4
      (20 - 4 * ((j + 1 : Nat) : Int))
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`print_rgb`'s loop**, after `j` passes, makes the calls of
`putchar` for the rest of `rgbText v`, or the environment idles or
breaks its contract during one; then the continuation `hk` goes on. -/
theorem loop_spec (hL : PrLink L E u bp bc bh) (hW : ∀ c, PutW c → W c) {m : Mem} {v : Nat}
    (hf : VerifiedCC.Logic.Mem.Fresh m) (he : PrEntryOK L u m v) (hb : PrBlocks u bp bc bh m) {stk : List Frame}
    {K : Cont} {gnT gT : QualType} {lc ls ld : List SrcPos} {d e f : SrcPos} (log : List Event)
    (hP : ∀ p, WritesPre (rgbText v) p → P (log ++ p))
    (hk : ∀ evs M, Writes (rgbText v) evs → PrInv L E u m v 6 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (prBodyAct u m.next) stk M, log ++ evs)) :
    ∀ n j, j + n = 6 → ∀ M evs, PrInv L E u m v j M → Writes ('#' :: hexPre v j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (loopR gnT gT lc ls ld d e f) K (prBodyAct u m.next) stk M, log ++ evs) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  intro n
  induction n with
  | zero =>
    intro j hj M evs hi hw
    obtain rfl : j = 6 := by omega
    have hw' : Writes (rgbText v) evs := by rw [rgbText, hexOf_eq]; exact hw
    have hP₀ : P (log ++ evs) := hP evs (WritesPre.done hw')
    refine reach_of_rule (fun h => exec_for (pureVal_condR hT hi.ci lc) (fun h1 => by simp at h1)
      (fun _ => h)) hP₀ (hk evs M hw' hi)
  | succ n ih =>
    intro j hj M evs hi hw
    have hj5 : j ≤ 5 := by omega
    obtain ⟨rest, hrest⟩ := hexPre_prefix v (show j + 1 ≤ 6 by omega)
    rw [hexPre_succ v j] at hrest
    have hrgb : rgbText v = ('#' :: hexPre v j) ++ [hexAt v j] ++ rest := by
      rw [rgbText, hexOf_eq, hrest]; simp
    have hPl : ∀ p, WritesPre [hexAt v j] p → P (log ++ evs ++ p) := fun p hp => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrgb, List.append_assoc]; exact (hp.append rest).prepend hw
    have hP₀ : P (log ++ evs) := by simpa using hPl [] ⟨[], [hexAt v j], [], rfl, .nil, .inl rfl⟩
    have hci : cellVal M (m.next + 1) 4 true 4 = some ((20 - 4 * j : Nat) : Int) := by
      rw [hi.ci]; congr 1; omega
    refine reach_of_rule (fun h => exec_for (pureVal_condR hT hi.ci lc) (fun _ => h)
      (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine only_exprS.reach hP₀ ?_
    obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩, hhex⟩ := hi.blocks he hf hb
    have hdig := pureVal_digitR (u := u) (b := m.next) hT hL.unit hL.resolveHex hhex (hi.cv he) hci (by omega) ld
    refine Exec.reach (exec_call1 notAsm_discard (show refBlock (prCtx L u m.next) (.global "putchar" none) = some bc
      from hL.resolvePc) hdig _ .src) hP₀ ?_
    rintro _ ⟨fpa, -, rfl⟩
    have hch := (hexBytes_digit ((v >>> (20 - 4 * j)) &&& 15) (Nat.lt_succ_of_le Nat.and_le_right)).2.2.2
    refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi.ext.callOK hd₀ rfl _) hi.ok.envClosed hi.ok.sharedResolved hP₀ ?_ ?_
    · intro sp
      rw [hch]
      have := hPl _ (WritesPre.call (sp := sp) (ch := hexAt v j) Writes.nil)
      simp only [List.nil_append] at this
      exact this
    intro sp hh t' knr rv ops hx hr
    rw [hch] at hr ⊢
    have hw' : Writes ('#' :: hexPre v (j + 1)) (evs ++ [.extCall "putchar" [.mk 32 (charArg (hexAt v j))] sp,
        .extRet (some (.mk 32 rv)) ops]) := by
      rw [hexPre_succ, ← List.cons_append]; exact hw.append (Writes.single hr)
    have hPb : P (log ++ evs ++ [.extCall "putchar" [.mk 32 (charArg (hexAt v j))] sp,
        .extRet (some (.mk 32 rv)) ops]) := by
      have := hPl _ (WritesPre.done (Writes.single (sp := sp) hr))
      simpa only [List.append_assoc] using this
    have hcpd : Cpd (prCtx L u m.next) (M.recordExt "putchar" hh (ExtCallOK.record hx)) (.mk (.var (.local "i")) tI .lvalue ls[0]!)
        (.mk (.intConst 4) tI .rvalue ls[1]!) .sub (.signed 32) tI .usualArith .assign (m.next + 1) 4 true 4
        ((20 - 4 * j : Nat) : Int) 4 ((20 - 4 * j : Nat) - 4 : Int) .int :=
      ⟨⟨.local "i", tI, ls[0]!, rfl, prBodyAct_i u m.next, rfl, rfl, access_tI hT, rfl⟩, hci, rfl, ⟨rfl, rfl⟩,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_tI hT (by omega) (by omega)]; exact intArith_sub_signed ⟨by omega, by omega⟩⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullForCompound hcpd h)) hPb ?_
    rw [convInt_tI hT (by omega) (by omega),
      show (((20 - 4 * j : Nat) : Int) - 4) = 20 - 4 * ((j + 1 : Nat) : Int) by omega]
    have := ih (j + 1) (by omega) _ _ (hi.step he hx hj5) hw'
    simp only [List.append_assoc] at this ⊢; exact this
end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh : Nat}

theorem prEntryOK {m : Mem} {v : Nat} (hT : L.target = Target.x86_64_linux) (hv : v < 2 ^ 32) : PrEntryOK L u m v := by
  have hargs : ArgsFit L.target prBody.params.toList [.int (v : Int)] := by
    rw [prBody_params]; exact .int (prParam_int hT) (fits_unsigned (by simpa using hv)) .nil
  refine ⟨pushArgs_pushed hargs m, ?_, ?_⟩
  · have := pushArgs_cell (dt := L.declTy u) hargs m 0 (by simp) rfl (n := 4) (sg := false) (prParam_int hT)
    simpa using this
  · simp [prEntry, prBody_params, pushArgs, pushVal, pushCell, storeMem, Mem.alloc, Mem.update, Mem.setBytes]

theorem prEntry_eq (m : Mem) (v : Nat) : prEntry L u m v = pushCell m 4 (L.declTy u prParam.var.type) (v : Int) := by
  simp only [prEntry, prBody_params, pushArgs, pushVal]; rfl

/-- **`print_rgb`'s body makes the calls of `putchar` for `rgbText v`**
(`PrintSpec`). -/
theorem printSpec (hL : PrLink L E u bp bc bh) : PrintSpec L E u bp bc bh := by
  intro P W Q hW v hv m log stk hok hext hblk hP hk
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  obtain ⟨fnT, pT, gnT, gT, lc, ls, ld, a, b, c, d, e, f, p, q, r, w, hbody⟩ := prBody_body
  rw [hbody]
  have he := prEntryOK (L := L) (u := u) (m := m) hT hv
  have hnE : (prEntry L u m v).next = m.next + 1 := by rw [he.pushed.next]
  have hokE : MemOK (prEntry L u m v) := by
    rw [prEntry_eq]
    exact (hok.alloc (by decide) (by decide)).storeMem (fun blk hb => by
      simp [Mem.alloc, Mem.update] at hb; rw [← hb]) 4 _
  have hextE : ExtInv L E u pcFty (prEntry L u m v) := hext.of_ext he.pushed.ext
  have hP₀ : P log := by simpa using hP [] ⟨[], rgbText v, [], rfl, .nil, .inl rfl⟩
  -- The block: `i` allocated.
  have hok₁ : MemOK (iAlloc L u (prEntry L u m v)).1 := by
    rw [iAlloc_eq hT]; exact hokE.alloc (by decide) (by decide)
  refine reach_of_rule (exec_block (allocLocals_pr hT (b := m.next) hok₁.minv.consistent)) hP₀ ?_
  rw [hnE]
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i;`
  refine Exec.reach (exec_initNone_post (prBodyAct_i u m.next) (prBodyAct_localVar u m.next)
    (by rw [prLV_type]; rfl) (by rw [prLV_type, hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₂, hr, rfl⟩
  have hpe₁ : PushedE (prEntry L u m v) (iAlloc L u (prEntry L u m v)).1 1 := by
    rw [iAlloc_eq hT]; exact PushedE.of_pushed ((Pushed.refl _).alloc _ _ _ _ _ _)
  have hpe₂ : PushedE (prEntry L u m v) M₂ 1 := hpe₁.resetOf (by rw [hnE]; exact Nat.le_refl _) hr
  have hblk₁ : ∃ blk, (iAlloc L u (prEntry L u m v)).1.blocks (m.next + 1) = some blk ∧ blk.alive = true ∧
      blk.shared = false := by
    rw [iAlloc_eq hT, ← hnE]; simp [Mem.alloc, Mem.update]
  obtain ⟨blk₁, hb₁, ha₁, hs₁⟩ := hblk₁
  have hok₂ : MemOK M₂ := hok₁.resetOf (fun blk hb => by rw [hb₁] at hb; cases hb; exact hs₁) hr
  have hext₂ : ExtInv L E u pcFty M₂ := hextE.of_ext (by rw [resetOf_extCalls hr]; rfl)
  obtain ⟨blk₂, hb₂, ha₂, hs₂⟩ := resetOf_flags hr hb₁
  have hcell₂ : CellAt M₂ (m.next + 1) 4 4 := resetOf_cellAt hr (by rw [← hnE]; exact iAlloc_cellAt hT _)
  -- `putchar('#');`
  have hblks₂ : PrBlocks u bp bc bh M₂ := by
    have hinv : ∀ {b'}, b' < m.next → M₂.blocks b' = m.blocks b' := fun hb' => by
      rw [hpe₂.old (by rw [hnE]; bomega), he.pushed.old _ hb']
    have hlt : ∀ {b' blk}, m.blocks b' = some blk → b' < m.next := fun hb' =>
      Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at hb'; cases hb'
    obtain ⟨⟨blk, hb', ha, hk'⟩, ⟨blk', hb'', ha', hk''⟩, blk'', hb''', hrest⟩ := hblk
    exact ⟨⟨blk, by rw [hinv (hlt hb'), hb'], ha, hk'⟩, ⟨blk', by rw [hinv (hlt hb''), hb''], ha', hk''⟩,
      blk'', by rw [hinv (hlt hb'''), hb'''], hrest⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine only_exprS.reach hP₀ ?_
  obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩, -⟩ := hblks₂
  refine Exec.reach (exec_call1 (v := 35) notAsm_discard
    (show refBlock (prCtx L u m.next) (.global "putchar" none) = some bc from hL.resolvePc) rfl _ .src) hP₀ ?_
  rintro _ ⟨fpa, -, rfl⟩
  have hch : BitVec.ofInt 32 35 = charArg '#' := by decide
  have hPh : ∀ p, WritesPre ['#'] p → P (log ++ p) := fun p hp => by
    refine hP _ ?_
    rw [rgbText, ← List.singleton_append]; exact hp.append _
  refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hext₂.callOK hd₀ rfl _) hok₂.envClosed hok₂.sharedResolved hP₀ ?_ ?_
  · intro sp
    rw [hch]
    simpa using hPh _ (WritesPre.call (sp := sp) (ch := '#') Writes.nil)
  intro sp hh t' knr rv ops hx hr'
  rw [hch] at hr' ⊢
  have hw₁ : Writes ['#'] [.extCall "putchar" [.mk 32 (charArg '#')] sp, .extRet (some (.mk 32 rv)) ops] :=
    Writes.single hr'
  have hP₁ : P (log ++ [.extCall "putchar" [.mk 32 (charArg '#')] sp, .extRet (some (.mk 32 rv)) ops]) :=
    hPh _ (WritesPre.done hw₁)
  -- `i = 20;`
  refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeq (exec_block_nil (exec_nullSeq
    (exec_assignStmt (v := 20) ⟨⟨.local "i", tI, q, rfl, prBodyAct_i u m.next, rfl, rfl, access_tI hT⟩, hcell₂, rfl⟩
      (exec_nullSeq h)))))) hP₁ ?_
  -- The loop.
  have hi₀ : PrInv L E u m v 0 (storeMem (M₂.recordExt "putchar" hh (ExtCallOK.record hx)) (m.next + 1) 4 20) := {
    ok := (hok₂.recordExt _ _ _).storeMem (fun blk hb => by
      change M₂.blocks _ = _ at hb; rw [hb₂] at hb; cases hb; rw [hs₂, hs₁]) _ _
    ext := (ExtInv.recordExt rfl hx).of_ext storeMem_extCalls'
    pe := (hpe₂.recordExt _ _ _).store (by rw [hnE]; exact Nat.le_refl _) _ _
    ci := by
      rw [cellVal_storeMem' (m := M₂.recordExt "putchar" hh (ExtCallOK.record hx)) hcell₂]
      rw [wrapInt_signed (by decide) (by decide) (by decide)]; rfl
    iblk := by
      obtain ⟨blk₃, hb₃, ha₃, hs₃⟩ := storeMem_flags (m := M₂.recordExt "putchar" hh (ExtCallOK.record hx)) hb₂ 4 20
      exact ⟨blk₃, hb₃, ha₃.trans (ha₂.trans ha₁), hs₃.trans (hs₂.trans hs₁)⟩ }
  refine loop_spec (gnT := gnT) (gT := gT) (lc := lc) (ls := ls) (ld := ld) (d := d) (e := e) (f := f)
    hL hW hok.fresh he hblk log hP (fun evs M hw hi => ?_) 6 0 rfl _ _ hi₀ (by simpa [hexPre] using hw₁)
  -- The end: the frame's blocks die.
  have hPe : P (log ++ evs) := hP evs (WritesPre.done hw)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeqEnd (exec_nullEnd (exec_nullEnd
    (only_nullStop.exec h)))))) hPe ?_
  obtain ⟨blki, hbi, hai, -⟩ := hi.iblk
  obtain ⟨blkv, hbv, hav⟩ := he.vblk
  have hbv' : (M.freeAll [m.next + 1]).blocks m.next = some blkv := by
    have : M.blocks m.next = some blkv := by rw [hi.pe.old (by rw [hnE]; bomega), hbv]
    simp [Mem.freeAll, hbi, Mem.free, Mem.update, this]
  have hkp := KeepsE.frame hok.fresh hokE.fresh he.pushed hi.pe hi.ok.fresh
  rw [hnE] at hkp
  exact hk evs _ _ hw (prBodyAct_fn u m.next) hkp ((hi.ok.freeAll_one hbi hai).freeAll_one hbv' hav)
    (hi.ext.of_ext (by simp only [extCalls_freeAll]))
end

/-- **`print_rgb`'s specification holds** (`PrintSpecOK`: of every link
and environment with `PrLink`). -/
theorem printSpecOK : PrintSpecOK := fun hL => printSpec hL

end TrackerTheorems.Rgb
