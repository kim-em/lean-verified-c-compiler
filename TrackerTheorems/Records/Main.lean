/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.MainInv
import TrackerTheorems.Logic.Observed

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `recs`, `s` and `i` are allocated (`allocLocals_memOK`), `recs`'s
  bytes set to zero (`exec_initRecs`; the explicit `0` reaches
  `recs[0].key` by brace elision, C17 6.7.9p20, the rest is initialised
  implicitly, p10, p21, and with no padding in this layout every byte is
  zero), the values of `s` and `i` indeterminate (6.7.9p10; the model's
  `ResetOf` either leaves the fresh blocks' `.undef` bytes as they are or
  resets them), and `i` set to 0;
* the fill loop stores `key k` in `recs[k].key` and `val k` in
  `recs[k].val`, silently (`fill_loop`);
* `s = checksum(recs, 6);` stores `sumTo 6` in `s`, silently
  (`exec_asgCallVStmt` with `ckCallee`);
* `i = 28;` and the hexadecimal loop attempt to write the checksum's 8
  digits via `putchar` (each call answered as the contract allows)
  (`hexLoop_spec`, its invariant `WInv` with `s` holding the checksum and
  `i` the shift);
* `putchar('\n')`, then `return 0`.
-/

namespace TrackerTheorems.Records

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-- `output`, as the hexadecimal loop's lemma takes it: no characters
before the digits, a newline after. -/
theorem output_hex : [] ++ hexText (hexShifts 8) checksum ++ ['\n'] = output := by
  rw [output, hex8, hexShifts_eight]; rfl

section
variable {L : Linked} {E : EnvSpec} {u bb bk bc bh N : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with any definition of
`putchar` already fixed one the calls agree with, the blocks of `bytes_of`,
`checksum` and `putchar` live and `hex`'s holding the digits, all below
`N ≤ m₀.next`), with the traces of those calls in progress allowed (`P`)
and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), each having returned as the contract allows, from
which, with the memory sound once the return frees the scopes of its
continuation (`MemOK (m.freeAll k.scopes)`), the continuation `hk` goes
on. -/
theorem main_spec (hL : CkLink L u bb) (hH : HexLink L E u bc bh) (hrk : L.resolve u "checksum" = some bk)
    (hg : ∀ s b', L.resolve u s = some b' → b' < N) (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem)
    (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u hxPcFty m₀) (hbo₀ : BoBlock u bb m₀) (hck₀ : CkBlock u bk m₀)
    (hpc₀ : PcBlock bc m₀) (htb₀ : hxTable bh m₀) (hN₀ : N ≤ m₀.next)
    (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output evs → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mA u m₀.next) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hH.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hH.d₀
  have hlt : ∀ b', b' ∈ [bb, bk, bc, bh] → b' < N := by
    intro b' hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    · exact hg _ _ hL.resolveBo
    · exact hg _ _ hrk
    · exact hg _ _ hH.resolvePc
    · exact hg _ _ hH.resolveHex
  obtain ⟨l₀, l₁, lz, lc, li, lk, lke, lv, lve, c₁, c₂, cT, cP, lck, a, c, lz', lc', ls, ld, gnT, gT, d, e, f, nT, nP,
    n₁, n₂, n₃, n₄, r₁, r₂, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], rfl, .nil, .inl rfl⟩
  -- The block: `recs`, `s` and `i` allocated.
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK (mainLocals (u := u) hT hL.comps) hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  have hW₁ : WInv L E u bb bk bc bh N m₀.next M₁ := by
    have hold := hp₁.old
    have hc0 : CellAt M₁ m₀.next 48 16 := by
      simpa using hc₁ 0 (by decide) (mLV_eq u (.inl rfl)) (mLV_recs_obj hT hL.comps)
    have hc1 : CellAt M₁ (m₀.next + 1) 4 4 := hc₁ 1 (by decide) (mLV_eq u (.inr (.inl rfl))) ((mLV_s_int hT).obj.local _ _)
    have hc2 : CellAt M₁ (m₀.next + 2) 4 4 := hc₁ 2 (by decide) (mLV_eq u (.inr (.inr rfl))) ((mLV_i_int hT).obj.local _ _)
    obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := hbo₀
    obtain ⟨blk₂, hb₂, ha₂, hk₂⟩ := hck₀
    obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := hpc₀
    have hbh : bh < m₀.next := Nat.lt_of_lt_of_le (hlt bh (by simp)) hN₀
    exact {
      target := hT
      ok := hok₁
      ext := hext₀.of_ext hp₁.ext
      bo := ⟨blk₁, by rw [hold _ (hfr hb₁), hb₁], ha₁, hk₁⟩
      ck := ⟨blk₂, by rw [hold _ (hfr hb₂), hb₂], ha₂, hk₂⟩
      pc := ⟨blk₃, by rw [hold _ (hfr hb₃), hb₃], ha₃, hk₃⟩
      table := htb₀.of_blocks (hold _ hbh)
      hN := hN₀
      next := by rw [hp₁.next]; simp
      cd := hc0
      cs := hc1
      ci := hc2
      priv := fun c h1 h2 blk hb => by
        obtain ⟨blk', hb', hs, -⟩ := hp₁.new c h1 (by simpa using h2)
        rw [hb'] at hb; cases hb; exact hs }
  generalize hb : m₀.next = b at hk hW₁ hN₀
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `struct rec recs[6] = {0};`, `unsigned s;`, `int i;`
  refine Exec.reach (exec_initRecs (Q := fun st => st = .stmt .null _ (mA u b) [] (zeroMem M₁ b 48)) hT hL.comps
    hW₁.cd l₀ l₁ (.done rfl)) hP₀ ?_
  rintro _ rfl
  have hW₂ := hW₁.setMem hlt (Nat.le_refl _) (by bomega) 0 (zeroBytes 48)
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (mA_s u b) (mA_localVar u b (.inr (.inl rfl))) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₂, hr₂, rfl⟩
  have hW₃ := hW₂.resetOf hlt (by bomega) (by bomega) hr₂
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (mA_i u b) (mA_localVar u b (.inr (.inr rfl))) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₃, hr₃, rfl⟩
  have hW₄ := hW₃.resetOf hlt (by bomega) (by bomega) hr₃
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `i = 0;`
  refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tI, lz[0]!, rfl, mA_i u b, rfl,
    declVol_mA (.inr (.inr rfl)), access_mI hT⟩, hW₄.ci, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hW₅ := hW₄.storeMem hlt (c := b + 2) (by bomega) (by bomega) 4 0
  have hi₅ : cellVal (storeMem R₃ (b + 2) 4 0) (b + 2) 4 true 4 = some ((0 : Nat) : Int) := by
    rw [cellVal_storeMem' hW₄.ci, (mLV_i_int hT).wrap (by simp [Fits])]; rfl
  -- The fill loop.
  refine Exec.reach (fill_loop (Q := fun st => ∃ M, st = .stmt .null _ (mA u b) [] M ∧
      WInv L E u bb bk bc bh N b M ∧ RecsTo M b 6) hL.prog hL.comps hlt (fun M hW' hd => .done ⟨M, rfl, hW', hd⟩) 6 0
    rfl _ hW₅ hi₅
    (fun k hk => absurd hk (Nat.not_lt_zero _))) hP₀ ?_
  rintro _ ⟨M₆, rfl, hW₆, hd₆⟩
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hP₀ ?_
  -- `s = checksum(recs, 6);`
  have hX : ∀ x b', refBlock ⟨L, mA u b⟩ x = some b' → b' < M₆.next := by
    intro x b' h
    have := hW₆.next
    rcases refBlock_mA h with rfl | rfl | rfl | ⟨s, hs⟩
    · bomega
    · bomega
    · bomega
    · have := hg _ _ hs; have := hW₆.hN; bomega
  have hI : ∀ M, Keeps M₆ M → MemOK M → CkInv u bk bb b M := by
    intro M hk' hok'
    have hWM := hW₆.keeps hlt hk' hok'
    have hbM : M.blocks b = M₆.blocks b := hk'.old b (by have := hW₆.next; bomega)
    exact ⟨hWM.ck, hWM.bo, hWM.cd, fun k hk => by rw [cellValAt_eqB hbM, cellValAt_eqB hbM]; exact hd₆ k hk⟩
  refine Exec.reach (exec_asgCallVStmt (Q := fun st => ∃ M, st = .stmt .null _ (mA u b) [] M ∧
      WInv L E u bb bk bc bh N b M ∧ cellVal M (b + 1) 4 false 4 = some ((sumTo 6 : Nat) : Int))
    (ckCallee (E := E) (bc := bk) (bd := b) hL log₀ (mA_unit u b) rfl) hI hW₆.ok hX
    ⟨⟨.local "s", tU, a, rfl, mA_s u b, rfl, declVol_mA (.inr (.inl rfl)), access_mU hT⟩, hW₆.cs⟩ hrk
    (argVals_ckArgs hT hL.prog hW₆.cd lck) fun M hk' hok' => .done ⟨_, rfl, ((hW₆.keeps hlt hk' hok').storeMem hlt
      (by bomega) (by bomega) 4 _), ?_⟩) hP₀ ?_
  · rw [cellVal_storeMem' (hW₆.keeps hlt hk' hok').cs, (mLV_s_int hT).wrap (fits_unsigned (sumTo_lt 6))]
  rintro _ ⟨M₇, rfl, hW₇, hs₇⟩
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `for (i = 28; i >= 0; i -= 4) putchar(hex[(s >> i) & 15u]);`
  refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  refine reach_of_rule (exec_assignStmt (v := 28) ⟨⟨.local "i", tI, lz'[0]!, rfl, mA_i u b, rfl,
    declVol_mA (.inr (.inr rfl)), access_mI hT⟩, hW₇.ci, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  let Inv : Nat → Mem → Prop := fun j M => WInv L E u bb bk bc bh N b M ∧
    cellVal M (b + 1) 4 false 4 = some ((sumTo 6 : Nat) : Int) ∧ cellVal M (b + 2) 4 true 4 = some (hexI 8 j)
  have hInv₀ : Inv 0 (storeMem M₇ (b + 2) 4 28) := by
    refine ⟨hW₇.storeMem hlt (by bomega) (by bomega) 4 28, ?_, ?_⟩
    · rw [cellVal_storeMem_ne (by bomega)]; exact hs₇
    · rw [cellVal_storeMem' hW₇.ci, (mLV_i_int hT).wrap (by simp [Fits])]; rfl
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine hexLoop_spec hH hW (mA_unit u b) rfl hexVars_mA (n := 8) (v := sumTo 6) (by decide) Inv
    (fun j M hi => ⟨hi.1.ok, hi.1.ext, hi.2.2, hi.2.1, hi.1.pc, hi.1.table⟩)
    (fun j M hh t knr y hj hi hx => ⟨(hi.1.recordExt hx).storeMem hlt (by bomega) (by bomega) 4 _,
      by rw [cellVal_storeMem_ne (by bomega)]; exact hi.2.1,
      by rw [cellVal_storeMem' (hi.1.recordExt hx).ci, (mLV_i_int hT).wrap (by simp only [Fits, hexI, ↓reduceIte]; omega)]⟩)
    log₀ (pre := []) (rest := ['\n']) (fun p hp => hP p (by rw [← output_hex]; exact hp))
    (fun evs M hw hi => ?_) 8 0 rfl _ [] hInv₀ (by simpa [hexPreN] using Writes.nil)
  obtain ⟨hW₈, -, -⟩ := hi
  have hw₁ : Writes (hexText (hexShifts 8) checksum) evs := by simpa [checksum] using hw
  have hPa : P (log₀ ++ evs) := hP _ (by rw [← output_hex]; exact (WritesPre.done hw).append _)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  rw [show M.freeAll [] = M from rfl]
  -- `putchar('\n');`
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock ⟨L, mA u b⟩ (.global "putchar" none) = some bc from hH.resolvePc) (v := 10) rfl _ .src) hPa ?_
  rintro _ ⟨fpa', -, rfl⟩
  refine reach_putchar hW hH.contract hH.noret notAsm_discard hW₈.pc rfl
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hW₈.ext.callOK hd₀ rfl _) hW₈.ok.envClosed hW₈.ok.sharedResolved hPa ?_ ?_
  · intro sp
    rw [List.append_assoc, ← charArg_nl]
    exact hP _ (by rw [← output_hex]; simpa using WritesPre.call (ch := '\n') (sp := sp) hw₁)
  intro sp hh t' knr rv ops hx hr'
  rw [← charArg_nl] at hr' ⊢
  have hw : Writes output (evs ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp, .extRet (some (.mk 32 rv)) ops]) := by
    rw [← output_hex]; simpa using hw₁.append (Writes.single hr')
  have hPc := hP _ (WritesPre.done hw)
  have hW₉ := hW₈.recordExt hx
  -- `return 0;`
  have hal₉ : ∀ c ∈ List.range' b 3, (M.recordExt "putchar" hh (ExtCallOK.record hx)).isAlive c := by
    intro c hc
    have hc' : c = b ∨ c = b + 1 ∨ c = b + 2 := by simp [List.mem_range'] at hc; omega
    rcases hc' with rfl | rfl | rfl
    · obtain ⟨blk, hb', hok'⟩ := hW₉.cd; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hW₉.cs; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hW₉.ci; exact ⟨blk, hb', hok'.2.1⟩
  have hfin := hk _ _ (.seq [.ret (some (cI 0 r₂))] (.endBlock (List.range' b 3) (.endBlock [] .stop))) hw
    (by simpa [Cont.scopes] using hW₉.ok.freeAll_alive (List.nodup_range' ..) hal₉)
  simp only [List.append_assoc] at hPc hfin ⊢
  exact reach_of_rule (fun h => only_discardV.exec (exec_nullSeq (exec_ret rfl h))) hPc hfin
end

end TrackerTheorems.Records
