/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Outer

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the calls of
`putchar` for `output` and reaches its `return 0`, or the environment,
in control during a call of `putchar`, idles there for ever or breaks
its contract (`main_spec`). The steps:

* `buf`, `sum`, `n`, `i`, `len` and `shown` are allocated
  (`allocLocals_memOK`), `buf`, `n`, `i`, `len` and `shown` with
  indeterminate values (C17 6.7.9p10; the model's `ResetOf`), `sum` set
  to 0;
* `n = 1;` and the outer loop make the calls for `lines 3999`, `sum`
  ending with `checksum 3999` (`outer_spec`);
* `print_ulong(sum)` writes the checksum in decimal (`reach_puReadyR`),
  then `putchar('\n')`, then `return 0`.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

section
variable {L : Linked} {E : EnvSpec} {u bl rb bp bc : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, the blocks of `print_ulong`,
`putchar` and `roman` live and `letters`' holding the letters), with the
traces of those calls in progress allowed (`P`) and every state waiting
in a call of `putchar` allowed (`W`), a derivation of `Reach` from its
entry to its `return 0`, the calls made (`Writes output`), each having
returned as the contract allows, from which, with the memory sound once
the return frees the scopes of its continuation
(`MemOK (m.freeAll k.scopes)`), the continuation `hk` goes on. -/
theorem main_spec (hLp : PLink L E u bp bc) (hL : RmLink L u bl) (hrr : L.resolve u "roman" = some rb)
    (hW : ∀ c, PutW c → W c) (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀)
    (hpb₀ : PBlocks u bp bc m₀) (hrm₀ : RmBlock u rb m₀) (hlb₀ : LetBlock bl m₀)
    (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀) := by
  haveI := hLp.pre
  have hT := hLp.target
  have hrs : RmSpec L E u bl := rmSpecOK hL
  obtain ⟨s₀, s₁, lz₀, lc₀, li₀, rT, rP, lr, a₁, c₁, lsh, a₂, c₂, lz, lc, li, ls, lb, a, c, ld, gT, gP, lp, lpb, ln,
    nT, nP, lnc, pT, pP, lq, mT, mP, lm, r₁, r₂, hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by simpa using hP [] ⟨[], output, [], (List.nil_append _).symm, .nil, .inl rfl⟩
  -- The block: the six locals allocated.
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK (mainLocals (u := u) hT) hok₀
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hfr : ∀ {c blk}, m₀.blocks c = some blk → c < m₀.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok₀.fresh _ h'] at h; cases h
  have hi₁ : RInv L E u bl rb bp bc m₀.next M₁ := by
    have hold := hp₁.old
    obtain ⟨⟨blk₁, hb₁, ha₁, hk₁⟩, blk₂, hb₂, ha₂, hk₂⟩ := hpb₀
    obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := hrm₀
    obtain ⟨blk₄, hb₄, -⟩ := id hlb₀
    exact {
      target := hT
      ok := hok₁
      ext := hext₀.of_ext hp₁.ext
      pb := ⟨⟨blk₁, by rw [hold _ (hfr hb₁), hb₁], ha₁, hk₁⟩, blk₂, by rw [hold _ (hfr hb₂), hb₂], ha₂, hk₂⟩
      rm := ⟨blk₃, by rw [hold _ (hfr hb₃), hb₃], ha₃, hk₃⟩
      lb := hlb₀.of_blocks (hold _ (hfr hb₄))
      lt := ⟨hfr hb₄, hfr hb₃, hfr hb₁, hfr hb₂⟩
      next := by rw [hp₁.next]; simp
      cb := by simpa using hc₁ 0 (by decide) (mLV_eq u (x := "buf") (by simp)) (mLV_buf_obj hT _)
      cs := hc₁ 1 (by decide) (mLV_eq u (x := "sum") (by simp)) ((mLV_sum_int hT).obj.local _ _)
      cn := hc₁ 2 (by decide) (mLV_eq u (x := "n") (by simp)) ((mLV_int hT (by simp)).obj.local _ _)
      ci := hc₁ 3 (by decide) (mLV_eq u (x := "i") (by simp)) ((mLV_int hT (by simp)).obj.local _ _)
      cl := hc₁ 4 (by decide) (mLV_eq u (x := "len") (by simp)) ((mLV_int hT (by simp)).obj.local _ _)
      csh := hc₁ 5 (by decide) (mLV_eq u (x := "shown") (by simp)) ((mLV_int hT (by simp)).obj.local _ _)
      priv := fun c h1 h2 blk hb => by
        obtain ⟨blk', hb', hs, -⟩ := hp₁.new c h1 (by simpa using h2)
        rw [hb'] at hb; cases hb; exact hs }
  generalize hb : m₀.next = b at hi₁
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `char buf[16];`
  refine Exec.reach (exec_initNone_post (n := 16) (mA_buf u b) (mA_localVar u b (x := "buf") (by simp)) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₁, hr₁, rfl⟩
  have hi₂ := hi₁.resetOf (Nat.le_refl _) (by bomega) hr₁
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `unsigned long sum = 0;`
  refine reach_of_rule (exec_initInt (mA_sum u b) (mA_localVar u b (x := "sum") (by simp)) (mLV_sum_int hT) hi₂.cs
    (v := 0) (by rw [pv_conv (by decide) rfl rfl rfl (pv_cK 0 s₀), convInt_ulong hT (by decide) (by decide)])) hP₀ ?_
  have hi₃ := hi₂.storeMem (c := b + 1) (by bomega) (by bomega) 8 0
  have hs₃ : cellVal (storeMem R₁ (b + 1) 8 0) (b + 1) 8 false 8 = some ((checksum 0 : Nat) : Int) := by
    rw [cellVal_storeMem' hi₂.cs]; rfl
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int n, i, len, shown;`
  refine Exec.reach (exec_initNone_post (n := 4) (mA_n u b) (mA_localVar u b (x := "n") (by simp)) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₂, hr₂, rfl⟩
  have hi₄ := hi₃.resetOf (by bomega) (by bomega) hr₂
  have hs₄ : cellVal R₂ (b + 1) 8 false 8 = some ((checksum 0 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₂ (by bomega))]; exact hs₃
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (mA_i u b) (mA_localVar u b (x := "i") (by simp)) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₃, hr₃, rfl⟩
  have hi₅ := hi₄.resetOf (by bomega) (by bomega) hr₃
  have hs₅ : cellVal R₃ (b + 1) 8 false 8 = some ((checksum 0 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₃ (by bomega))]; exact hs₄
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (mA_len u b) (mA_localVar u b (x := "len") (by simp)) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₄, hr₄, rfl⟩
  have hi₆ := hi₅.resetOf (by bomega) (by bomega) hr₄
  have hs₆ : cellVal R₄ (b + 1) 8 false 8 = some ((checksum 0 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₄ (by bomega))]; exact hs₅
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (mA_shown u b) (mA_localVar u b (x := "shown") (by simp)) rfl
    (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R₅, hr₅, rfl⟩
  have hi₇ := hi₆.resetOf (by bomega) (by bomega) hr₅
  have hs₇ : cellVal R₅ (b + 1) 8 false 8 = some ((checksum 0 : Nat) : Int) := by
    rw [cellVal_eqB (resetOf_blocks_ne hr₅ (by bomega))]; exact hs₆
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  -- `n = 1;`
  refine reach_of_rule (exec_assignStmt (v := 1) ⟨⟨.local "n", tInt, lz₀[0]!, rfl, mA_n u b, rfl,
    declVol_mA (by simp), access_int hT⟩, hi₇.cn, pv_cK 1 _⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  -- The outer loop.
  rw [show log₀ = log₀ ++ ([] : List Event) from (List.append_nil _).symm]
  refine outer_spec (lc₀ := lc₀) (li₀ := li₀) (rT := rT) (rP := rP) (lr := lr) (a₁ := a₁) (c₁ := c₁) (lsh := lsh)
    (a₂ := a₂) (c₂ := c₂) (lz := lz) (lc := lc) (li := li) (ls := ls) (lb := lb) (a := a) (c := c) (ld := ld) (gT := gT)
    (gP := gP) (lp := lp) (lpb := lpb) (ln := ln) (nT := nT) (nP := nP) (lnc := lnc)
    hLp hL hrs hrr hW hP (fun evs₁ M hw₁ hi₈ hs₈ => ?_) 3999 0 rfl _ [] (hi₇.storeMem (by bomega) (by bomega) _ _)
    (by rw [cellVal_storeMem_ne (by bomega)]; exact hs₇)
    (by rw [cellVal_storeMem' hi₇.cn, RV.wrap4 (by decide) (by decide)]; rfl) .nil
  have hout : output = lines 3999 ++ (decimal (checksum 3999) ++ (['\n'] ++ [])) := rfl
  have hPa : P (log₀ ++ evs₁) := seg_nil hP hout hw₁ rfl
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  rw [show (M.freeAll [] : Mem) = M from rfl]
  -- `print_ulong(sum);`
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock ⟨L, mA u b⟩ (.global "print_ulong" none) = some bp from hLp.resolve) (pv_rdSum hT hs₈ _ _) _ .src)
    hPa ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  have hcl := checksum_lt 3999
  refine reach_puReadyR hLp hW hi₈ rfl (by omega) hfa (seg_pre hP hout hw₁ rfl) fun evs₂ M₂ hw₂ hi₉ _ => ?_
  have hw₁₂ := hw₁.append hw₂
  have hout' : output = (lines 3999 ++ decimal (checksum 3999)) ++ (['\n'] ++ []) := by
    rw [hout, List.append_assoc]
  have hl₂ : log₀ ++ evs₁ ++ evs₂ = log₀ ++ (evs₁ ++ evs₂) := List.append_assoc _ _ _
  have hPb := seg_nil hP hout' hw₁₂ hl₂
  refine reach_of_rule exec_nullSeq hPb ?_
  -- `putchar('\n');`
  refine only_exprS.reach hPb ?_
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock ⟨L, mA u b⟩ (.global "putchar" none) = some bc from hLp.resolvePc) (v := 10) rfl _ .src) hPb ?_
  rintro _ ⟨fpa', -, rfl⟩
  refine reach_pcReadyR hLp hW hi₉ rfl charArg_nl (seg_pre hP hout' hw₁₂ hl₂) fun evs₃ M₃ hw₃ hi₁₀ _ => ?_
  have hw : Writes output (evs₁ ++ evs₂ ++ evs₃) := by rw [hout', List.append_nil]; exact hw₁₂.append hw₃
  have hPc := hP _ (WritesPre.done hw)
  -- `return 0;`
  have hal₁₀ : ∀ c ∈ List.range' b 6, M₃.isAlive c := by
    intro c hc
    have hc' : c = b ∨ c = b + 1 ∨ c = b + 2 ∨ c = b + 3 ∨ c = b + 4 ∨ c = b + 5 := by
      simp [List.mem_range'] at hc; omega
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨blk, hb', hok'⟩ := hi₁₀.cb; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hi₁₀.cs; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hi₁₀.cn; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hi₁₀.ci; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hi₁₀.cl; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := hi₁₀.csh; exact ⟨blk, hb', hok'.2.1⟩
  have hfin := hk _ _ (.seq [.ret (some (cK 0 r₂))] (.endBlock (List.range' b 6) (.endBlock [] .stop))) (mA u b) hw rfl rfl
    (by simpa [Cont.scopes] using hi₁₀.ok.freeAll_alive (List.nodup_range' ..) hal₁₀)
  simp only [List.append_assoc] at hPc hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret rfl h)) hPc hfin
end

end TrackerTheorems.Roman
