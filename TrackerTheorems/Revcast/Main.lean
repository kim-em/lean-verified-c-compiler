/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Scan

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `i` and `start` are allocated (`allocLocals_memOK`) and initialised
  to 0 (C17 6.7.9p11);
* the first loop reverses each word of `text` in place, silently
  (`scan_loop`), leaving the codes of `reversed`, then the terminating
  null;
* `i = 0;` and the second loop pass `text[i]` to `putchar` until the
  null (`put_loop`, by induction on the bytes left: `i` holding `j`, the
  calls for the first `j` characters of `reversed` made);
* `putchar('\n')`, then `return 0`.
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem rvCodes_nonNull : ∀ j, j < 30 → rvCodes j ≠ 0 := by decide

theorem rvCodes_null : rvCodes 30 = 0 := by decide

theorem rvCodes_lt : ∀ j, j < 31 → 0 ≤ rvCodes j ∧ rvCodes j < 128 := by decide

theorem rvCodes_get {j : Nat} (hj : j < reversed.length) : rvCodes j = (reversed[j]'hj).toNat := by
  have h30 : j < 30 := reversed_length ▸ hj
  unfold rvCodes
  rw [ite_eq_left h30]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop}

/-- **`main`'s second loop**, after `j` passes (module documentation):
it makes the calls of `putchar` for the rest of `reversed`, or the
environment idles or breaks its contract during one; then the
continuation `hk` goes on. -/
theorem put_loop (hL : MLink L E u) (hW : ∀ c, PutW c → W c) {logA : List Event}
    (hP : ∀ p, WritesPre output p → P (logA ++ p)) {lc : List SrcPos} {j₁ j₂ : SrcPos} {gT gP : QualType}
    {lp lt : List SrcPos} {K : Cont}
    (hk : ∀ evs M, Writes reversed evs → MInv L E u b M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, logA ++ evs)) :
    ∀ r (j : Nat), j + r = 30 → ∀ M evs, MInv L E u b M → TxHas M rvCodes → cellVal M b 4 true 4 = some (j : Int) →
      Writes (reversed.take j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (.for (some (txCmp .ne 0 lc)) (some (incL "i" j₁ j₂)) (putS gT gP lp lt) .expr) K (mA u b) [] M,
          logA ++ evs) := by
  have hT := hL.target
  haveI := hL.pre
  have hch : Chars rvCodes := fun x => by
    by_cases hx : x < 31
    · have := rvCodes_lt x hx; omega
    · unfold rvCodes; rw [ite_eq_right (by omega)]; decide
  intro r
  induction r with
  | zero =>
    intro j hj M evs hI hh hiv hw
    obtain rfl : j = 30 := by omega
    rw [← reversed_length, List.take_length] at hw
    have hP₀ : P (logA ++ evs) := seg_nil hP (pre := reversed) (seg := []) (rest := ['\n']) rfl hw rfl
    refine reach_of_rule (fun h => exec_for (pv_txCmp hT hL hI.tx hh hch (by omega) hiv .ne 0 lc)
      (fun h1 => by simp [cmpNum, rvCodes_null] at h1) (fun _ => h)) hP₀ ?_
    exact hk evs M hw hI
  | succ r ih =>
    intro j hj M evs hI hh hiv hw
    have hj30 : j < 30 := by omega
    have hjl : j < reversed.length := by rw [reversed_length]; exact hj30
    have hb3 := hI.lt
    obtain ⟨ch, hchj⟩ : ∃ ch, reversed[j] = ch := ⟨_, rfl⟩
    have hcode : rvCodes j = (ch.toNat : Int) := by rw [rvCodes_get hjl, hchj]
    have htake : reversed.take (j + 1) = reversed.take j ++ [ch] := by
      rw [← hchj, List.take_add_one, List.getElem?_eq_getElem hjl]; rfl
    have hsplit : reversed.take j ++ ([ch] ++ (reversed.drop (j + 1) ++ ['\n'])) = output := by
      rw [← List.append_assoc, ← List.append_assoc, ← htake, List.take_append_drop]; rfl
    have hP₀ : P (logA ++ evs) := seg_nil hP hsplit.symm hw rfl
    have hnn := rvCodes_nonNull j hj30
    refine reach_of_rule (fun h => exec_for (pv_txCmp hT hL hI.tx hh hch (by omega) hiv .ne 0 lc)
      (fun _ => h) (fun h0 => by simp [cmpNum, hnn] at h0)) hP₀ ?_
    -- `putchar(text[i]);`
    refine only_exprS.reach hP₀ ?_
    have hat : pureVal ⟨L, mA u b⟩ M (txAt lt) = some (ch.toNat : Int) := by
      rw [pv_txAt hT hL hI.tx (by omega) hiv, hh j (by omega), hcode]
    have hpa := pv_conv (X := ⟨L, mA u b⟩) (m := M) (k := .assign) (cst := false) (fe := false) (ty := tInt)
      (cat := .rvalue) (l := lp[2]!) (k₂ := .int) rfl rfl rfl (by decide) hat
    have hcl := rvCodes_lt j (by omega)
    rw [hcode] at hcl
    rw [convInt_int hT (by omega) (by omega)] at hpa
    refine Exec.reach (exec_call1 notAsm_discard
      (show refBlock ⟨L, mA u b⟩ (.global "putchar" none) = some 1 from hL.resolvePc) hpa _ .src) hP₀ ?_
    rintro _ ⟨fpa, -, rfl⟩
    refine reach_pcReadyM hL hW hI rfl (charArg_code ch) (seg_pre hP hsplit.symm hw rfl)
      fun evs₁ M₂ hw₁ hI₂ hl₂ => ?_
    have hw' : Writes (reversed.take (j + 1)) (evs ++ evs₁) := by rw [htake]; exact hw.append hw₁
    have hP₁ : P (logA ++ (evs ++ evs₁)) := seg_nil hP (pre := reversed.take (j + 1)) (seg := [])
      (rest := reversed.drop (j + 1) ++ ['\n']) (by rw [List.nil_append, ← List.append_assoc, List.take_append_drop]; rfl) hw' rfl
    rw [List.append_assoc]
    -- `i++`, then the next pass
    have hiv₂ : cellVal M₂ b 4 true 4 = some (j : Int) := (cellVal_eqB (hl₂ b) 4 true 4).trans hiv
    have hinc : Inc ⟨L, mA u b⟩ M₂ (lvL "i" j₁) true (.signed 32) tInt b 4 true 4 (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, j₁, rfl, mA_i u b, rfl, declVol_mA (.inl rfl), access_int hT, rfl⟩, hiv₂,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine reach_of_rule (exec_nullForIncDec hinc) hP₁ ?_
    rw [convInt_int hT (by omega) (by omega)]
    refine ih (j + 1) (by omega) _ _ (hI₂.storeMem (by bomega) (by bomega) 4 _)
      ((hh.of_blocks (hl₂ 0)).storeMem (by bomega) 4 _) ?_ hw'
    rw [cellVal_store4 hI₂.ci (by omega) (by omega)]; push_cast; rfl

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with any definition of
`putchar` already fixed one the calls agree with, `putchar`'s and
`reverse`'s blocks live, `text`'s block a live, writable, private
31-byte object holding `text`'s bytes, and the next block past the
first three), with the traces of those calls in progress allowed (`P`)
and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), each having returned as the contract allows, from
which, with the memory sound once the return frees the scopes of its
continuation, the continuation `hk` goes on. -/
theorem main_spec (hL : MLink L E u) (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀)
    (hext₀ : ExtInv L E u pcFty m₀) (hpc₀ : PcBlock m₀) (hrv₀ : RvBlock u 2 m₀) (htx₀ : TxBlk m₀)
    (hh₀ : TxHas m₀ tx₀) (hN₀ : 3 ≤ m₀.next) (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output evs → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mA u m₀.next) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  obtain ⟨z₁, z₂, lw₁, lw₂, lo, rT, rP, r₁, r₂, la, ld, rl, ls, lz, i₁, i₂, lz₀, lc, j₁, j₂, gT, gP, lp, lt, nT, nP,
    ln, q₁, q₂, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], rfl, .nil, .inl rfl⟩
  -- The block: `i` and `start` allocated.
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK (mainLocals (u := u) hT) hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hold : ∀ c, c < m₀.next → M₁.blocks c = m₀.blocks c := hp₁.old
  have hI₁ : MInv L E u m₀.next M₁ := by
    have hc0 : CellAt M₁ m₀.next 4 4 := by
      simpa using hc₁ 0 (by decide) (mLV_eq u (.inl rfl)) ((mLV_int hT (.inl rfl)).obj.local _ _)
    have hc1 : CellAt M₁ (m₀.next + 1) 4 4 := hc₁ 1 (by decide) (mLV_eq u (.inr rfl)) ((mLV_int hT (.inr rfl)).obj.local _ _)
    obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := hpc₀
    obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := hrv₀
    exact {
      target := hT
      ok := hok₁
      ext := hext₀.of_ext hp₁.ext
      pc := ⟨blk₁, by rw [hold _ (by bomega), hb₁], ha₁, hk₁⟩
      rv := ⟨blk₂, by rw [hold _ (by bomega), hb₂], ha₂, hk₂⟩
      tx := htx₀.of_blocks (hold 0 (by bomega))
      lt := hN₀
      next := by rw [hp₁.next]; simp
      ci := hc0
      cs := hc1
      priv := fun c h1 h2 blk hb => by
        obtain ⟨blk', hb', hs, -⟩ := hp₁.new c h1 (by simpa using h2)
        rw [hb'] at hb; cases hb; exact hs }
  have hh₁ : TxHas M₁ tx₀ := hh₀.of_blocks (hold 0 (by bomega))
  generalize hb : m₀.next = b at hk hI₁ hN₀
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int i = 0, start = 0;`
  refine reach_of_rule (exec_initInt (mA_i u b) (mA_localVar u b (.inl rfl)) (mLV_int hT (.inl rfl)) hI₁.ci
    pv_const) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hI₂ := hI₁.storeMem (c := b) (by bomega) (by bomega) 4 0
  refine reach_of_rule (exec_initInt (mA_start u b) (mA_localVar u b (.inr rfl)) (mLV_int hT (.inr rfl)) hI₂.cs
    pv_const) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hI₃ := hI₂.storeMem (c := b + 1) (by bomega) (by bomega) 4 0
  have hh₃ : TxHas (VerifiedCC.Logic.storeMem (VerifiedCC.Logic.storeMem M₁ b 4 0) (b + 1) 4 0) (scanSt 0).2 :=
    (hh₁.storeMem (by bomega) 4 0).storeMem (by bomega) 4 0
  have hiv₃ : cellVal (VerifiedCC.Logic.storeMem (VerifiedCC.Logic.storeMem M₁ b 4 0) (b + 1) 4 0) b 4 true 4 =
      some ((0 : Nat) : Int) := by
    rw [cellVal_storeMem_ne (by bomega), cellVal_store4 hI₁.ci (by decide) (by decide)]; rfl
  have hsv₃ : cellVal (VerifiedCC.Logic.storeMem (VerifiedCC.Logic.storeMem M₁ b 4 0) (b + 1) 4 0) (b + 1) 4 true 4 =
      some ((scanSt 0).1 : Int) := by
    rw [cellVal_store4 hI₂.cs (by decide) (by decide)]; rfl
  -- The first loop.
  refine Exec.reach (scan_loop (Q := fun st => ∃ M, st = .stmt .null _ (mA u b) [] M ∧
      MInv L E u b M ∧ TxHas M rvCodes) hL (fun M hI hh => .done ⟨M, rfl, hI, hh⟩) 30 0 rfl _ hI₃ hh₃ hiv₃ hsv₃)
    hP₀ ?_
  rintro _ ⟨M₄, rfl, hI₄, hh₄⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `for (i = 0; text[i] != '\0'; i++) putchar(text[i]);`
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, lz₀[0]!, rfl, mA_i u b, rfl,
    declVol_mA (.inl rfl), access_int hT⟩, hI₄.ci, pv_const⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hiv₅ : cellVal (VerifiedCC.Logic.storeMem M₄ b 4 0) b 4 true 4 = some ((0 : Nat) : Int) := by
    rw [cellVal_store4 hI₄.ci (by decide) (by decide)]; rfl
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine put_loop hL hW (fun p hp => by simpa using hP p hp) (fun evs M hw hI => ?_) 30 0 rfl _ []
    (hI₄.storeMem (by bomega) (by bomega) 4 0) (hh₄.storeMem (by bomega) 4 0) hiv₅ (by simpa using Writes.nil)
  have hPa : P (log₀ ++ evs) := hP _ ((WritesPre.done hw).append _)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  rw [show M.freeAll [] = M from rfl]
  -- `putchar('\n');`
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock ⟨L, mA u b⟩ (.global "putchar" none) = some 1 from hL.resolvePc) (v := 10) rfl _ .src) hPa ?_
  rintro _ ⟨fpa', -, rfl⟩
  refine reach_putchar hW hL.contract hL.noret notAsm_discard hI.pc rfl
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hI.ext.callOK hd₀ rfl _) hI.ok.envClosed hI.ok.sharedResolved hPa ?_ ?_
  · intro sp
    rw [List.append_assoc, ← charArg_nl]
    exact hP _ (by simpa [output] using WritesPre.call (ch := '\n') (sp := sp) hw)
  intro sp hh t' knr rv ops hx hr'
  rw [← charArg_nl] at hr' ⊢
  have hw' : Writes output (evs ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp, .extRet (some (.mk 32 rv)) ops]) := by
    simpa [output] using hw.append (Writes.single hr')
  have hPc := hP _ (WritesPre.done hw')
  have hI₉ := hI.recordExt hx
  -- `return 0;`
  rw [show ["i", "start"].length = 2 from rfl]
  have hal₉ : ∀ c ∈ List.range' b 2, (M.recordExt "putchar" hh (ExtCallOK.record hx)).isAlive c := by
    intro c hc
    have hc' : c = b ∨ c = b + 1 := by simp [List.mem_range'] at hc; omega
    rcases hc' with rfl | rfl
    · obtain ⟨blk, hb', hok'⟩ := hI₉.ci; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hI₉.cs; exact ⟨blk, hb', hok'.2.1⟩
  have hfin := hk _ _ (.seq [.ret (some (cK 0 q₂))] (.endBlock (List.range' b 2) (.endBlock [] .stop))) hw'
    (by simpa [Cont.scopes] using hI₉.ok.freeAll_alive (List.nodup_range' ..) hal₉)
  simp only [List.append_assoc] at hPc hfin ⊢
  exact reach_of_rule (fun h => only_discardV.exec (exec_nullSeq (exec_ret rfl h))) hPc hfin
end

end TrackerTheorems.Revcast
