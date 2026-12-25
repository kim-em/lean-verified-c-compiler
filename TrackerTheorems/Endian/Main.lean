/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.MainInv
import TrackerTheorems.Logic.Observed

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `w`, `total`, `i` and `k` are allocated (`allocLocals_memOK`), `w`
  zeroed (`exec_initW`), `total` set to 0, `i` and `k` indeterminate;
* `w.n = 0x0102030405060708UL;` stores `word0`, whose bytes `w.b`
  then holds low byte first (`cellValAt_setMem_byte`);
* the first loop writes them, two hexadecimal digits each, and a
  newline follows (`loop1`, `reach_putc`);
* the checksum loop leaves `totalTo 1000` in `total`, silently (`loop2`);
* the hexadecimal loop writes its 8 digits (`hexLoop_spec`), then
  `putchar('\n')` and `return 0`.
-/

namespace TrackerTheorems.Endian

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-- The hexadecimal loop, in the form `hexLoop_spec` takes. -/
theorem mFor3_eq : ∃ gnT gT, mFor3 = hxLoop "total" "k" gnT gT [ps 44 16 585, ps 44 16 585, ps 44 21 590, ps 44 18 587]
    [ps 44 24 593, ps 44 29 598, ps 44 26 595]
    [ps 45 13 613, ps 45 13 613, ps 45 16 616, ps 45 16 616, ps 45 16 616, ps 45 16 616, ps 45 18 618, ps 45 18 618,
      ps 45 27 627, ps 45 27 627, ps 45 24 624, ps 45 32 632, ps 45 30 630] (ps 45 5 605) (ps 45 5 605)
    (ps 45 12 612) := ⟨_, _, rfl⟩

/-- `output`, as the hexadecimal loop's lemma takes it. -/
theorem output_hex : (line0To 8 ++ ['\n']) ++ hexText (hexShifts 8) (totalTo 1000) ++ ['\n'] = output := by
  rw [output, hex8, hexShifts_eight, line0]; simp

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {b : BlockId}
  (hT : L.target = Target.x86_64_linux) (hC : L.comps u = program.composites)
include hT hC

/-- **`union word w = { 0 };`** leaves `w`'s 8 bytes zero (`exec_initZeroAgg`). -/
theorem exec_initW {k : Cont} {stk : List Frame} {M : Mem} (hc : CellAt M b 8 8)
    (h : Exec L E log Q (.stmt .null k (mA u b) stk (zeroMem M b 8))) :
    Exec L E log Q (.stmt mInitW k (mA u b) stk M) := by
  obtain ⟨blk, hb, h0, hal, hkd, hsz, hdv, -, hvol⟩ := hc
  have hcs : L.comps (mA u b).unit = program.composites := hC
  have hv : pureVal ⟨L, mA u b⟩ (zeroMem M b 8) (.mk (.conv .assign (.mk (.intConst 0) tI .rvalue (ps 31 20 272))
      false false []) tUL .rvalue (ps 31 20 272)) = some 0 := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [convInt_ulong hT (by decide) (by decide)]
  exact exec_initZeroAgg (lv := mLV "w") (off := 0) (sty := tUL) (kk := 8) (sg := false) (al := 8) (mA_w u b)
    (mA_localVar u b (.inl rfl)) rfl rfl rfl (by rw [hcs, hT]; rfl) hb hal hsz (by rw [hcs, hT]; rfl)
    (by rw [hcs, hT]; rfl) rfl (access_tUL hT)
    ⟨by decide, hal, by simp [Block.isObject, hkd], by omega, .inl hdv, Nat.dvd_zero _, by decide, hvol.1⟩ (by decide) (by rw [hcs]; rfl) hv
    (fun s hs => by simp at hs) h
end

section
variable {L : Linked} {E : EnvSpec} {u bs bc bh N : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with any definition of
`putchar` already fixed one the calls agree with, the blocks of
`sum_bytes` and `putchar` live and `hex`'s holding the digits, all below
`N ≤ m₀.next`), with the traces of those calls in progress allowed (`P`)
and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), from which, with the memory sound once the return
frees the scopes of its continuation, the continuation `hk` goes on. -/
theorem main_spec (hL : SbLink L u) (hH : HexLink L E u bc bh) (hC : L.comps u = program.composites)
    (hrs : L.resolve u "sum_bytes" = some bs) (hg : ∀ s b', L.resolve u s = some b' → b' < N)
    (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u hxPcFty m₀)
    (hsb₀ : SbBlock u bs m₀) (hpc₀ : PcBlock bc m₀) (htb₀ : hxTable bh m₀) (hN₀ : N ≤ m₀.next)
    (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output evs → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mA u m₀.next) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hH.pre
  have hT := hL.target
  have hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N := by
    intro b' hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl
    · exact hg _ _ hrs
    · exact hg _ _ hH.resolvePc
    · exact hg _ _ hH.resolveHex
  rw [mainBody_body]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], rfl, .nil, .inl rfl⟩
  -- The block: `w`, `total`, `i` and `k` allocated.
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK (mainLocals (u := u) hT hC) hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  have hW₁ : MInv L E u bs bc bh N m₀.next M₁ := by
    have hold := hp₁.old
    have hc0 : CellAt M₁ m₀.next 8 8 := by
      simpa using hc₁ 0 (by decide) (mLV_eq u (.inl rfl)) (mLV_w_obj hT hC)
    have hc1 : CellAt M₁ (m₀.next + 1) 4 4 :=
      hc₁ 1 (by decide) (mLV_eq u (.inr (.inl rfl))) ((mLV_total_int hT).obj.local _ _)
    have hc2 : CellAt M₁ (m₀.next + 2) 4 4 :=
      hc₁ 2 (by decide) (mLV_eq u (.inr (.inr (.inl rfl)))) ((mLV_i_int hT).obj.local _ _)
    have hc3 : CellAt M₁ (m₀.next + 3) 4 4 :=
      hc₁ 3 (by decide) (mLV_eq u (.inr (.inr (.inr rfl)))) ((mLV_k_int hT).obj.local _ _)
    obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := hsb₀
    obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := hpc₀
    have hbh : bh < m₀.next := Nat.lt_of_lt_of_le (hlt bh (by simp)) hN₀
    exact {
      target := hT
      ok := hok₁
      ext := hext₀.of_ext hp₁.ext
      sb := ⟨blk₁, by rw [hold _ (hfr hb₁), hb₁], ha₁, hk₁⟩
      pc := ⟨blk₃, by rw [hold _ (hfr hb₃), hb₃], ha₃, hk₃⟩
      table := htb₀.of_blocks (hold _ hbh)
      hN := hN₀
      next := by rw [hp₁.next]; simp
      cw := hc0
      ct := hc1
      ci := hc2
      ck := hc3
      priv := fun c h1 h2 blk hb => by
        obtain ⟨blk', hb', hs, -⟩ := hp₁.new c h1 (by simpa using h2)
        rw [hb'] at hb; cases hb; exact hs }
  generalize hb : m₀.next = b at hk hW₁ hN₀
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `union word w = { 0 };`
  refine reach_of_rule (exec_initW hT hC hW₁.cw) hP₀ ?_
  have hW₂ : MInv L E u bs bc bh N b (zeroMem M₁ b 8) := hW₁.setMem hlt (Nat.le_refl _) (by bomega) 0 _
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned total = 0;`
  have hv0 : pureVal ⟨L, mA u b⟩ (zeroMem M₁ b 8) (.mk (.conv .assign (.mk (.intConst 0) tI .rvalue (ps 32 20 296))
      false false []) tU .rvalue (ps 32 20 296)) = some 0 := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [convInt_uint hT (by decide) (by decide)]
  refine reach_of_rule (exec_initInt (mA_total u b) (mA_localVar u b (.inr (.inl rfl))) (mLV_total_int hT) hW₂.ct
    hv0) hP₀ ?_
  have hW₃ := hW₂.storeMem hlt (c := b + 1) (by bomega) (by bomega) 4 0
  have ht₃ : cellVal (storeMem (zeroMem M₁ b 8) (b + 1) 4 0) (b + 1) 4 false 4 = some ((totalTo 0 : Nat) : Int) := by
    rw [cellVal_storeMem' hW₂.ct, (mLV_total_int hT).wrap (by simp [Fits])]; rfl
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i, k;`
  refine Exec.reach (exec_initNone_post (n := 4) (mA_i u b) (mA_localVar u b (.inr (.inr (.inl rfl)))) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₁, hr₁, rfl⟩
  have hW₄ := hW₃.resetOf hlt (by bomega) (by bomega) hr₁
  have ht₄ : cellVal R₁ (b + 1) 4 false 4 = some ((totalTo 0 : Nat) : Int) := by
    rw [resetOf_cellVal_ne hr₁ (by bomega)]; exact ht₃
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (mA_k u b) (mA_localVar u b (.inr (.inr (.inr rfl)))) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₂, hr₂, rfl⟩
  have hW₅ := hW₄.resetOf hlt (by bomega) (by bomega) hr₂
  have ht₅ : cellVal R₂ (b + 1) 4 false 4 = some ((totalTo 0 : Nat) : Int) := by
    rw [resetOf_cellVal_ne hr₂ (by bomega)]; exact ht₄
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `w.n = 0x0102030405060708UL;`
  refine reach_of_rule (exec_assignLStmt (asgL_int (X := ⟨L, mA u b⟩) (locVal_wn hT hC hW₅.cw _ _)
    (volFree_wn hT hC _ _) rfl (access_tUL hT) (slotAt_of_cellAt hW₅.cw)
    (show pureVal ⟨L, mA u b⟩ R₂ (.mk (.intConst 72623859790382856) tUL .rvalue (ps 34 9 319)) =
      some ((word0 : Nat) : Int) from rfl))) hP₀ ?_
  generalize hM₆ : VerifiedCC.Logic.setMem R₂ b 0 ((bytesOfInt 8 ((word0 : Nat) : Int)).map
    VerifiedCC.C.AByte.int) = M₆
  have hwb₆ : WBytes M₆ b word0 := fun k hk => by
    rw [← hM₆]; exact cellValAt_setMem_byte hW₅.cw (by decide) hk
  have hW₆ : MInv L E u bs bc bh N b M₆ := by rw [← hM₆]; exact hW₅.setMem hlt (Nat.le_refl _) (by bomega) _ _
  have ht₆ : cellVal M₆ (b + 1) 4 false 4 = some ((totalTo 0 : Nat) : Int) := by
    rw [← hM₆, cellVal_setMem_ne (by bomega)]; exact ht₅
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `for (k = 0; k < 8; k++) …`
  refine reach_of_rule (fun h => exec_block_nil (exec_nullSeq h)) hP₀ ?_
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "k", tI, ps 35 8 348, rfl, by simp [refBlock, mA_k], rfl,
    declVol_mA (.inr (.inr (.inr rfl))), access_tI hT⟩, hW₆.ck, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hW₇ := hW₆.storeMem hlt (c := b + 3) (by bomega) (by bomega) 4 0
  have hk₇ : cellVal (storeMem M₆ (b + 3) 4 0) (b + 3) 4 true 4 = some ((0 : Nat) : Int) := by
    rw [cellVal_storeMem' hW₆.ck, (mLV_k_int hT).wrap (by simp [Fits])]; rfl
  have ht₇ : cellVal (storeMem M₆ (b + 3) 4 0) (b + 1) 4 false 4 = some ((totalTo 0 : Nat) : Int) := by
    rw [cellVal_storeMem_ne (by bomega)]; exact ht₆
  have hwb₇ : WBytes (storeMem M₆ (b + 3) 4 0) b word0 := fun k hk => by
    rw [cellValAt_storeMem_ne (by bomega)]; exact hwb₆ k hk
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine loop1 hH hC hlt hW log₀ hP (fun M evs hM hwb ht hw => ?_) 8 0 rfl _ [] hW₇ hk₇ hwb₇ ht₇ .nil
  have hPa : P (log₀ ++ evs) := hP _ (by rw [output, line0]; exact (WritesPre.done hw).append _)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  rw [show ∀ X : Mem, X.freeAll [] = X from fun _ => rfl]
  -- `putchar('\n');`
  have hout₁ : output = line0To 8 ++ '\n' :: (hex8 (totalTo 1000) ++ ['\n']) := by rw [output, line0]; simp
  refine reach_putc hH hW (mA_unit u b) hM.ok hM.ext hM.pc (x := 10) rfl charArg_nl hout₁ hP hw
    fun evs₁ hh t' knr hw₁ hx₁ => ?_
  have hM₁ := hM.recordExt hx₁
  have hP₁ : P (log₀ ++ evs₁) := hP _ (by rw [← output_hex]; exact (WritesPre.done hw₁).append _)
  refine reach_of_rule exec_nullSeq hP₁ ?_
  -- `for (i = 0; i < 1000; i++) …`
  refine reach_of_rule (fun h => exec_block_nil (exec_nullSeq h)) hP₁ ?_
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tI, ps 40 8 459, rfl, by simp [refBlock, mA_i], rfl,
    declVol_mA (.inr (.inr (.inl rfl))), access_tI hT⟩, hM₁.ci, rfl⟩) hP₁ (reach_of_rule exec_nullSeq hP₁ ?_)
  have hM₂ := hM₁.storeMem hlt (c := b + 2) (by bomega) (by bomega) 4 0
  have hi₂ : cellVal (storeMem (M.recordExt "putchar" hh (ExtCallOK.record hx₁)) (b + 2) 4 0) (b + 2) 4 true 4 = some ((0 : Nat) : Int) := by
    rw [cellVal_storeMem' hM₁.ci, (mLV_i_int hT).wrap (by simp [Fits])]; rfl
  have ht₂ : cellVal (storeMem (M.recordExt "putchar" hh (ExtCallOK.record hx₁)) (b + 2) 4 0) (b + 1) 4 false 4 =
      some ((totalTo 0 : Nat) : Int) := by
    rw [cellVal_storeMem_ne (by bomega)]; exact ht
  refine Exec.reach (loop2 (Q := fun st => ∃ M, st = .stmt .null _ (mA u b) [] M ∧ MInv L E u bs bc bh N b M ∧
      cellVal M (b + 1) 4 false 4 = some (totalTo 1000 : Int)) hL hC hlt hrs (fun M hM' ht' => .done ⟨M, rfl, hM', ht'⟩)
    1000 0 rfl _ hM₂ hi₂ ht₂) hP₁ ?_
  rintro _ ⟨M₃, rfl, hM₃, ht₃⟩
  -- The total, named: the kernel is never asked to evaluate `totalTo 1000`.
  obtain ⟨T, hTe⟩ : ∃ T, totalTo 1000 = T := ⟨_, rfl⟩
  have hout₂ : (line0To 8 ++ ['\n']) ++ hexText (hexShifts 8) T ++ ['\n'] = output := hTe ▸ output_hex
  rw [hTe] at ht₃
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₁ ?_
  rw [show ∀ X : Mem, X.freeAll [] = X from fun _ => rfl]
  -- `for (k = 28; k >= 0; k -= 4) putchar(hex[(total >> k) & 15u]);`
  refine reach_of_rule (fun h => exec_block_nil (exec_nullSeq h)) hP₁ ?_
  refine reach_of_rule (exec_assignStmt (v := 28) ⟨⟨.local "k", tI, ps 44 8 577, rfl, by simp [refBlock, mA_k], rfl,
    declVol_mA (.inr (.inr (.inr rfl))), access_tI hT⟩, hM₃.ck, rfl⟩) hP₁ (reach_of_rule exec_nullSeq hP₁ ?_)
  let Inv : Nat → Mem → Prop := fun j M => MInv L E u bs bc bh N b M ∧
    cellVal M (b + 1) 4 false 4 = some ((T : Nat) : Int) ∧ cellVal M (b + 3) 4 true 4 = some (hexI 8 j)
  have hInv₀ : Inv 0 (storeMem M₃ (b + 3) 4 28) := by
    refine ⟨hM₃.storeMem hlt (by bomega) (by bomega) 4 28, ?_, ?_⟩
    · rw [cellVal_storeMem_ne (by bomega)]; exact ht₃
    · rw [cellVal_storeMem' hM₃.ck, (mLV_k_int hT).wrap (by simp [Fits])]; rfl
  obtain ⟨gnT, gT, hfor⟩ := mFor3_eq
  rw [hfor]
  refine hexLoop_spec hH hW (mA_unit u b) rfl hexVars_mA (n := 8) (v := T) (by decide) Inv
    (fun j M hi => ⟨hi.1.ok, hi.1.ext, hi.2.2, hi.2.1, hi.1.pc, hi.1.table⟩)
    (fun j M hh t knr y hj hi hx => ⟨(hi.1.recordExt hx).storeMem hlt (by bomega) (by bomega) 4 _,
      by rw [cellVal_storeMem_ne (by bomega)]; exact hi.2.1,
      by rw [cellVal_storeMem' (hi.1.recordExt hx).ck, (mLV_k_int hT).wrap (by simp only [Fits, hexI, ↓reduceIte]; omega)]⟩)
    log₀ (pre := line0To 8 ++ ['\n']) (rest := ['\n']) (fun p hp => hP p (by rw [← hout₂]; exact hp))
    (fun evs₂ M₄ hw₂ hi₄ => ?_) 8 0 rfl _ evs₁ hInv₀ (by simpa [hexPreN] using hw₁)
  obtain ⟨hM₄, -, -⟩ := hi₄
  have hP₂ : P (log₀ ++ evs₂) := hP _ (by rw [← hout₂]; exact (WritesPre.done hw₂).append _)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₂ ?_
  rw [show ∀ X : Mem, X.freeAll [] = X from fun _ => rfl]
  -- `putchar('\n');`
  refine reach_putc hH hW (mA_unit u b) hM₄.ok hM₄.ext hM₄.pc (x := 10) rfl charArg_nl hout₂.symm hP hw₂
    fun evs₃ hh₃ t₃ knr₃ hw₃ hx₃ => ?_
  have hM₅ := hM₄.recordExt hx₃
  rw [hout₂] at hw₃
  have hP₃ : P (log₀ ++ evs₃) := hP _ (WritesPre.done hw₃)
  -- `return 0;`
  have hal₅ : ∀ c ∈ List.range' b 4, (M₄.recordExt "putchar" hh₃ (ExtCallOK.record hx₃)).isAlive c := by
    intro c hc
    have hc' : c = b ∨ c = b + 1 ∨ c = b + 2 ∨ c = b + 3 := by simp [List.mem_range'] at hc; omega
    rcases hc' with rfl | rfl | rfl | rfl
    · obtain ⟨blk, hb', hok'⟩ := hM₅.cw; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hM₅.ct; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hM₅.ci; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hM₅.ck; exact ⟨blk, hb', hok'.2.1⟩
  have hfin := hk _ _ (.seq [mRet2] (.endBlock (List.range' b 4) (.endBlock [] .stop))) hw₃
    (by simpa [Cont.scopes] using hM₅.ok.freeAll_alive (List.nodup_range' ..) hal₅)
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hP₃ hfin
end

end TrackerTheorems.Endian
