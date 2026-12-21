/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.MainInv
import TrackerTheorems.Roman.Math

/-!
# `main`'s inner loop

    for (i = 0; i < len; i++) {
      sum = (sum * 31u + (unsigned char)buf[i]) & 0xffffffffUL;
      if (shown)
        putchar(buf[i]);
    }

For the number `n`, `buf` holding its numeral `t = numeral n` and `len`
its length, by induction on the passes left (`inner_spec`), with `RInv`,
`sum` holding the checksum's fold over the first `j` letters of `t`
from `s₀`, `i` holding `j`, and the calls of `putchar` for those letters
made when `n` is shown (`shownPre n j`). Each pass folds letter `j` into
`sum` (`pv_sumE`, `ckStep`), passes it to `putchar` when `shown` is
nonzero (`reach_pcReadyR`), and increments `i`.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- The letters of `n`'s numeral the inner loop has passed to `putchar`
after `j` passes: the first `j` when `n` is shown, none otherwise. -/
def shownPre (n j : Nat) : List Char := if shown n then (numeral n).take j else []

/-- The inner loop, at the positions of `mainBody_body`. -/
abbrev forInner (lc li ls lb : List SrcPos) (a c : SrcPos) (ld : List SrcPos) (gT gP : QualType) (lp lpb : List SrcPos) :
    Stmt :=
  .for (some (.mk (.cmp .lt (.signed 32) (rdL "i" lc[0]! lc[1]!) (rdL "len" lc[2]! lc[3]!) false) tInt .rvalue lc[4]!))
    (some (incL "i" li)) (innerS ls lb a c ld gT gP lp lpb) .expr

theorem charArg_code (ch : Char) : charArg ch = BitVec.ofInt 32 (ch.toNat : Int) := by
  simp [charArg, BitVec.ofInt_natCast]

theorem ckStep_lt (s : Nat) (c : Char) : ckStep s c < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem foldl_ckStep_lt {s : Nat} (hs : s < 2 ^ 32) : ∀ t : List Char, t.foldl ckStep s < 2 ^ 32
  | [] => hs
  | c :: t => foldl_ckStep_lt (ckStep_lt s c) t

theorem checksum_lt : ∀ k, checksum k < 2 ^ 32
  | 0 => by decide
  | k + 1 => foldl_ckStep_lt (checksum_lt k) _

theorem numeral_len {n : Nat} (hn : n < 4000) : (numeral n).length ≤ 15 := by
  rcases placesText_len hn 4 with h | h
  · unfold numeral; omega
  · cases h

/-- The trace so far is allowed, from the allowed traces of a text `T`
that is `pre ++ seg ++ rest`, `pre` written. -/
theorem seg_pre {P : List Event → Prop} {log₀ : List Event} {T : List Char} (hP : ∀ p, WritesPre T p → P (log₀ ++ p))
    {pre seg rest : List Char} (h : T = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs)
    (hlog : log = log₀ ++ evs) : ∀ p, WritesPre seg p → P (log ++ p) := fun p hp => by
  rw [hlog, List.append_assoc]; exact hP _ (h ▸ (hp.append rest).prepend hw)

theorem seg_nil {P : List Event → Prop} {log₀ : List Event} {T : List Char} (hP : ∀ p, WritesPre T p → P (log₀ ++ p))
    {pre seg rest : List Char} (h : T = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs)
    (hlog : log = log₀ ++ evs) : P log := by
  simpa using seg_pre hP h hw hlog [] ⟨[], seg, [], (List.nil_append _).symm, .nil, .inl rfl⟩

section
variable {L : Linked} {E : EnvSpec} {u bl rb bp bc : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {lc li ls lb : List SrcPos} {a c : SrcPos} {ld : List SrcPos}
  {gT gP : QualType} {lp lpb : List SrcPos}

/-- **`main`'s inner loop**, after `j` passes over the numeral of `n`
(module documentation): it makes the calls of `putchar` for the rest of
the shown letters, or the environment idles or breaks its contract
during one; then the continuation `hk` goes on, `sum` holding the fold
over the whole numeral, `n` and `shown` as they were. -/
theorem inner_spec (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) {n : Nat} (hn : n < 4000) {s₀ : Nat}
    (hs₀ : s₀ < 2 ^ 32) {logA : List Event} (hP : ∀ p, WritesPre (line n) p → P (logA ++ p))
    (hk : ∀ evs M, Writes (shownPre n (numeral n).length) evs → RInv L E u bl rb bp bc b M →
      cellVal M (b + 1) 8 false 8 = some (((numeral n).foldl ckStep s₀ : Nat) : Int) →
      cellVal M (b + 2) 4 true 4 = some (n : Int) → cellVal M (b + 5) 4 true 4 = some (if shown n then 1 else 0) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, logA ++ evs)) :
    ∀ r j, j + r = (numeral n).length → ∀ M evs, RInv L E u bl rb bp bc b M →
      cellVal M (b + 1) 8 false 8 = some ((((numeral n).take j).foldl ckStep s₀ : Nat) : Int) →
      cellVal M (b + 2) 4 true 4 = some (n : Int) → cellVal M (b + 3) 4 true 4 = some (j : Int) →
      cellVal M (b + 4) 4 true 4 = some ((numeral n).length : Int) →
      cellVal M (b + 5) 4 true 4 = some (if shown n then 1 else 0) → BufHas b M (numeral n) →
      Writes (shownPre n j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forInner lc li ls lb a c ld gT gP lp lpb) K (mA u b) [] M, logA ++ evs) := by
  have hT := hLp.target
  haveI := hLp.pre
  have hlen := numeral_len hn
  have hline : line n = shownPre n (numeral n).length ++ (if shown n then ['\n'] else []) := by
    unfold line shownPre; split <;> simp
  intro r
  induction r with
  | zero =>
    intro j hj M evs hi hs hnv hiv hlv hsv hbuf hw
    obtain rfl : j = (numeral n).length := by omega
    have hP₀ : P (logA ++ evs) := seg_nil hP (pre := shownPre n (numeral n).length) (seg := [])
      (by rw [hline]; rfl) hw rfl
    have hc := pv_cmp (o := .lt) (pv_mrd (u := u) (M := M) hT (by simp) (mA_i u b) hiv lc[0]! lc[1]!)
      (pv_mrd hT (by simp) (mA_len u b) hlv lc[2]! lc[3]!) rfl rfl lc[4]!
    refine reach_of_rule (fun h => exec_for hc (fun h1 => by simp [cmpNum] at h1) (fun _ => h)) hP₀ ?_
    rw [List.take_length] at hs
    exact hk evs M hw hi hs hnv hsv
  | succ r ih =>
    intro j hj M evs hi hs hnv hiv hlv hsv hbuf hw
    have hjl : j < (numeral n).length := by omega
    -- the letter
    obtain ⟨ch, hch⟩ : ∃ ch, (numeral n)[j] = ch := ⟨_, rfl⟩
    have hcb : ch.toNat < 256 := hch ▸ numeral_bytes n _ (List.getElem_mem hjl)
    have htake : (numeral n).take (j + 1) = (numeral n).take j ++ [ch] := by
      rw [← hch, List.take_add_one, List.getElem?_eq_getElem hjl]; rfl
    have hsplit : shownPre n j ++ ((if shown n then [ch] else []) ++
        ((if shown n then (numeral n).drop (j + 1) else []) ++ (if shown n then ['\n'] else []))) = line n := by
      by_cases hsh : shown n
      · simp only [line, shownPre, hsh, ite_true]
        rw [← List.append_assoc, ← List.append_assoc, ← htake, List.take_append_drop]
      · simp [line, shownPre, hsh]
    have hP₀ : P (logA ++ evs) := seg_nil hP hsplit.symm hw rfl
    have hc := pv_cmp (o := .lt) (pv_mrd (u := u) (M := M) hT (by simp) (mA_i u b) hiv lc[0]! lc[1]!)
      (pv_mrd hT (by simp) (mA_len u b) hlv lc[2]! lc[3]!) rfl rfl lc[4]!
    refine reach_of_rule (fun h => exec_for hc (fun _ => h) (fun h0 => by simp [cmpNum] at h0; omega)) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `sum = (sum * 31u + (unsigned char)buf[i]) & 0xffffffffUL;`
    have hbv : pureVal ⟨L, mA u b⟩ M (bufAt lb) = some (ch.toNat : Int) := by
      rw [pv_bufAt hT hi.buf (by omega) hiv lb, hbuf j hjl, hch]
    have hsl := foldl_ckStep_lt hs₀ ((numeral n).take j)
    generalize hS : ((numeral n).take j).foldl ckStep s₀ = S at hs hsl
    have hS' : ((numeral n).take (j + 1)).foldl ckStep s₀ = (S * 31 + ch.toNat) % 2 ^ 32 := by
      rw [htake, List.foldl_append, hS]; rfl
    refine reach_of_rule (exec_assignStmt ⟨⟨.local "sum", tULong, a, rfl, mA_sum u b, rfl, declVol_mA (by simp),
      access_ulong hT⟩, hi.cs, pv_sumE hT hsl hcb hs ls lb hbv⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    rw [← hS']
    generalize hM₁ : storeMem M (b + 1) 8 ((((numeral n).take (j + 1)).foldl ckStep s₀ : Nat) : Int) = M₁
    have hi₁ : RInv L E u bl rb bp bc b M₁ := hM₁ ▸ hi.storeMem (by bomega) (by bomega) _ _
    have hs₁ : cellVal M₁ (b + 1) 8 false 8 = some ((((numeral n).take (j + 1)).foldl ckStep s₀ : Nat) : Int) := by
      rw [← hM₁, cellVal_storeMem' hi.cs, (mLV_sum_int hT).wrap (fits_unsigned (Nat.lt_trans
        (foldl_ckStep_lt hs₀ _) (by decide)))]
    have hne : ∀ k, 2 ≤ k → M₁.blocks (b + k) = M.blocks (b + k) := fun k hk => by
      rw [← hM₁, storeMem_blocks_ne (by bomega)]
    have hnv₁ := (cellVal_eqB (hne 2 (by decide)) 4 true 4).trans hnv
    have hiv₁ := (cellVal_eqB (hne 3 (by decide)) 4 true 4).trans hiv
    have hsv₁ := (cellVal_eqB (hne 5 (by decide)) 4 true 4).trans hsv
    have hlv₁ := (cellVal_eqB (hne 4 (by decide)) 4 true 4).trans hlv
    have hbuf₁ : BufHas b M₁ (numeral n) := fun k hk => by
      rw [← hM₁, cellValAt_storeMem_ne (by bomega)]; exact hbuf k hk
    -- the end of the pass: `i++`, then the next pass
    have tail : ∀ evs' M', Writes (shownPre n (j + 1)) evs' → RInv L E u bl rb bp bc b M' → Low b M₁ M' →
        Reach (openLTS L E) (fun c => P c.2) W Q
          (.stmt .null (.seq [] (.endBlock [] (.loopFor (some (.mk (.cmp .lt (.signed 32) (rdL "i" lc[0]! lc[1]!)
            (rdL "len" lc[2]! lc[3]!) false) tInt .rvalue lc[4]!)) (some (incL "i" li))
            (innerS ls lb a c ld gT gP lp lpb) .expr K))) (mA u b) [] M', logA ++ evs') := by
      intro evs' M' hw' hi' hl'
      have hsplit' : shownPre n (j + 1) ++ (((if shown n then (numeral n).drop (j + 1) else []) ++
          (if shown n then ['\n'] else [])) ++ []) = line n := by
        rw [← hsplit]; unfold shownPre; split <;> simp [htake]
      have hP₁ : P (logA ++ evs') := seg_nil hP hsplit'.symm hw' rfl
      have hiv' := (cellVal_eqB (hl' _ (by bomega)) 4 true 4).trans hiv₁
      have hinc : Inc ⟨L, mA u b⟩ M' (.mk (.var (.local "i")) tInt .lvalue li[0]!) true (.signed 32) tInt (b + 3) 4
          true 4 (j : Int) ((j : Int) + 1) .int :=
        ⟨⟨.local "i", tInt, li[0]!, rfl, mA_i u b, rfl, declVol_mA (by simp), access_int hT, rfl⟩, hiv',
          ⟨.int, true, 32, rfl, rfl, by
            rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
      refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))) hP₁ ?_
      rw [show (M'.freeAll [] : Mem) = M' from rfl, convInt_int hT (by omega) (by omega)]
      have hne' : ∀ k, k ≠ 3 → k < 6 → (storeMem M' (b + 3) 4 ((j : Int) + 1)).blocks (b + k) = M₁.blocks (b + k) :=
        fun k hk3 hk6 => by rw [storeMem_blocks_ne (by bomega), hl' _ (by bomega)]
      refine ih (j + 1) (by omega) _ evs' (hi'.storeMem (by bomega) (by bomega) _ _)
        ((cellVal_eqB (hne' 1 (by decide) (by decide)) 8 false 8).trans hs₁)
        ((cellVal_eqB (hne' 2 (by decide) (by decide)) 4 true 4).trans hnv₁) ?_
        ((cellVal_eqB (hne' 4 (by decide) (by decide)) 4 true 4).trans hlv₁)
        ((cellVal_eqB (hne' 5 (by decide) (by decide)) 4 true 4).trans hsv₁)
        (fun k hk => by
          rw [cellValAt_eqB (show (storeMem M' (b + 3) 4 ((j : Int) + 1)).blocks b = M₁.blocks b by
            rw [storeMem_blocks_ne (by bomega), hl' _ (by bomega)])]; exact hbuf₁ k hk) hw'
      rw [cellVal_storeMem' hi'.ci, RV.wrap4 (by omega) (by omega)]; push_cast; rfl
    -- `if (shown) putchar(buf[i]);`
    by_cases hsh : shown n
    · have hpv := pv_mrd (u := u) hT (by simp) (mA_shown u b) hsv₁ ld[0]! ld[1]!
      simp only [hsh, ↓reduceIte] at hpv
      refine reach_of_rule (fun h => exec_ite hpv (fun _ => h) (fun h0 => by simp at h0)) hP₀ ?_
      refine only_exprS.reach hP₀ ?_
      have hbv₁ : pureVal ⟨L, mA u b⟩ M₁ (bufAt lpb) = some (ch.toNat : Int) := by
        rw [pv_bufAt hT hi₁.buf (by omega) hiv₁ lpb, hbuf₁ j hjl, hch]
      refine Exec.reach (exec_call1 notAsm_discard
        (show refBlock ⟨L, mA u b⟩ (.global "putchar" none) = some bc from hLp.resolvePc)
        (pv_pcArg hT hcb lpb lp[2]! hbv₁) _ .src) hP₀ ?_
      rintro _ ⟨fpa, hfa, rfl⟩
      refine reach_pcReadyR hLp hW hi₁ rfl (charArg_code ch) hfa (seg_pre hP hsplit.symm hw rfl |> fun h => by
        simpa [hsh] using h) fun evs₁ M₂ hw₁ hi₂ hl₂ => ?_
      have hw' : Writes (shownPre n (j + 1)) (evs ++ evs₁) := by
        have := hw.append hw₁
        simp only [shownPre, hsh, ↓reduceIte] at this ⊢; rw [htake]; exact this
      rw [List.append_assoc]
      exact tail _ M₂ hw' hi₂ hl₂
    · have hpv := pv_mrd (u := u) hT (by simp) (mA_shown u b) hsv₁ ld[0]! ld[1]!
      simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hpv
      refine reach_of_rule (fun h => exec_ite hpv (fun h1 => absurd rfl h1) (fun _ => h)) hP₀ ?_
      have hw' : Writes (shownPre n (j + 1)) evs := by
        simp only [shownPre, hsh, Bool.false_eq_true, ↓reduceIte] at hw ⊢; exact hw
      exact tail evs M₁ hw' hi₁ (Low.refl b M₁)
end

end TrackerTheorems.Roman
