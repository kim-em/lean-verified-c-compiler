/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Inner

/-!
# `main`'s outer loop

    for (n = 1; n < 4000; n++) {
      len = roman(n, buf);
      shown = n <= 50 || n % 500 == 0 || n == 3999;
      for (i = 0; i < len; i++) { … }
      if (shown)
        putchar('\n');
    }

By induction on the passes left (`outer_spec`), with `RInv`, `sum`
holding `checksum k` and `n` holding `k + 1` after `k` passes, and the
calls of `putchar` for `lines k` made. Each pass:

* `len = roman(n, buf);` writes the numeral of `n` into `buf` and stores
  its length (`exec_asgCallVRPStmt` with `rmCallee`: the memory after
  the call has `buf` holding the numeral, `RmRet`, the other locals as
  they were, `RInv.rmRet`);
* `shown = …;` stores whether `n` is shown (`exec_assignCStmt`,
  `condVal_shownE`);
* `i = 0;` and the inner loop (`inner_spec`) fold the numeral into `sum`
  and pass its letters to `putchar` when shown;
* `putchar('\n')` when shown, so the pass makes the calls for `line n`;
* then `n++`.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem lines_prefix {k m : Nat} (h : k ≤ m) : ∃ r, lines m = lines k ++ r := by
  induction m with
  | zero => obtain rfl : k = 0 := by omega
            exact ⟨[], by simp⟩
  | succ m ih =>
    by_cases e : k = m + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨r, hr⟩ := ih (by omega)
      exact ⟨r ++ line (m + 1), by rw [lines, hr, List.append_assoc]⟩

/-- `output` from the lines of `1` to `k` on: the line of `k + 1`, then
the rest. -/
theorem output_split {k : Nat} (hk : k + 1 ≤ 3999) : ∃ rest, output = lines k ++ (line (k + 1) ++ rest) := by
  obtain ⟨r, hr⟩ := lines_prefix hk
  exact ⟨r ++ (decimal (checksum 3999) ++ ['\n']), by rw [output, hr, lines]; simp⟩

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-- The outer loop, at the positions of `mainBody_body`. -/
abbrev forOuter (lc₀ li₀ : List SrcPos) (rT rP : QualType) (lr : List SrcPos) (a₁ c₁ : SrcPos) (lsh : List SrcPos)
    (a₂ c₂ : SrcPos) (lz lc li ls lb : List SrcPos) (a c : SrcPos) (ld : List SrcPos) (gT gP : QualType)
    (lp lpb ln : List SrcPos) (nT nP : QualType) (lnc : List SrcPos) : Stmt :=
  .for (some (cmpK .lt (rdL "n" lc₀[0]! lc₀[1]!) 4000 [lc₀[2]!, lc₀[3]!])) (some (incL "n" li₀))
    (outerS rT rP lr a₁ c₁ lsh a₂ c₂ lz lc li ls lb a c ld gT gP lp lpb ln nT nP lnc) .expr

section
variable {L : Linked} {E : EnvSpec} {u bl rb bp bc : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {lc₀ li₀ : List SrcPos} {rT rP : QualType} {lr : List SrcPos}
  {a₁ c₁ : SrcPos} {lsh : List SrcPos} {a₂ c₂ : SrcPos} {lz lc li ls lb : List SrcPos} {a c : SrcPos}
  {ld : List SrcPos} {gT gP : QualType} {lp lpb ln : List SrcPos} {nT nP : QualType} {lnc : List SrcPos}

/-- **`main`'s outer loop**, after `k` passes (module documentation): it
makes the calls of `putchar` for the rest of `lines 3999`, or the
environment idles or breaks its contract during one; then the
continuation `hk` goes on, `sum` holding `checksum 3999`. -/
theorem outer_spec (hLp : PLink L E u bp bc) (hL : RmLink L u bl) (hrs : RmSpec L E u bl)
    (hrr : L.resolve u "roman" = some rb) (hW : ∀ c, PutW c → W c) {log₀ : List Event}
    (hP : ∀ p, WritesPre output p → P (log₀ ++ p))
    (hk : ∀ evs M, Writes (lines 3999) evs → RInv L E u bl rb bp bc b M →
      cellVal M (b + 1) 8 false 8 = some ((checksum 3999 : Nat) : Int) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log₀ ++ evs)) :
    ∀ r k, k + r = 3999 → ∀ M evs, RInv L E u bl rb bp bc b M →
      cellVal M (b + 1) 8 false 8 = some ((checksum k : Nat) : Int) →
      cellVal M (b + 2) 4 true 4 = some ((k + 1 : Nat) : Int) → Writes (lines k) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forOuter lc₀ li₀ rT rP lr a₁ c₁ lsh a₂ c₂ lz lc li ls lb a c ld gT gP lp lpb ln nT nP lnc) K (mA u b) []
          M, log₀ ++ evs) := by
  have hT := hLp.target
  haveI := hLp.pre
  intro r
  induction r with
  | zero =>
    intro k hk' M evs hi hs hn hw
    obtain rfl : k = 3999 := by omega
    have hP₀ : P (log₀ ++ evs) := seg_nil hP (pre := lines 3999) (seg := [])
      (rest := decimal (checksum 3999) ++ ['\n']) (by rw [List.nil_append]; rfl) hw rfl
    have hc := pv_cmpK (o := .lt) (pv_mrd (u := u) (M := M) hT (by simp) (mA_n u b) hn lc₀[0]! lc₀[1]!) rfl 4000
      [lc₀[2]!, lc₀[3]!]
    refine reach_of_rule (fun h => exec_for hc (fun h1 => by
      simp only [cmpNum, show ¬ ((3999 + 1 : Nat) : Int) < 4000 by decide, decide_false, Bool.false_eq_true,
        ↓reduceIte, ne_eq, not_true_eq_false] at h1) (fun _ => h)) hP₀ ?_
    exact hk evs M hw hi hs
  | succ r ih =>
    intro k hk' M evs hi hs hn hw
    have hk1 : k + 1 ≤ 3999 := by omega
    obtain ⟨rest, hout⟩ := output_split hk1
    have hP₀ : P (log₀ ++ evs) := seg_nil hP hout hw rfl
    have hPl : ∀ p, WritesPre (line (k + 1)) p → P (log₀ ++ evs ++ p) := seg_pre hP hout hw rfl
    have hc := pv_cmpK (o := .lt) (pv_mrd (u := u) (M := M) hT (by simp) (mA_n u b) hn lc₀[0]! lc₀[1]!) rfl 4000
      [lc₀[2]!, lc₀[3]!]
    refine reach_of_rule (fun h => exec_for hc (fun _ => h) (fun h0 => by
      simp only [cmpNum, show ((k + 1 : Nat) : Int) < 4000 by omega, decide_true, ↓reduceIte] at h0
      exact absurd h0 (by decide))) hP₀ ?_
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    -- `len = roman(n, buf);`
    let P₀ : Mem → Prop := fun M' => RInv L E u bl rb bp bc b M' ∧
      cellVal M' (b + 1) 8 false 8 = some ((checksum k : Nat) : Int) ∧
      cellVal M' (b + 2) 4 true 4 = some ((k + 1 : Nat) : Int)
    let P₁ : Mem → Prop := fun M' => P₀ M' ∧ BufHas b M' (numeral (k + 1))
    have hcs := rmCallee (rb := rb) (bd := b) hL hrs (log₀ ++ evs) (mA_unit u b) (n := k + 1) (by omega)
      (es := #[rdL "n" lr[2]! lr[3]!, bufArg [lr[4]!, lr[5]!]]) rfl
    refine Exec.reach (exec_asgCallVRPStmt (P := P₀) (P' := P₁)
      (Q := fun st => ∃ M', st = .stmt .null _ (mA u b) [] (storeMem M' (b + 4) 4 ((numeral (k + 1)).length : Int)) ∧
        P₁ M')
      hcs ⟨hi, hs, hn⟩
      (fun M₁ M₂ hP₁ hok₁ hR hok₂ => by
        obtain ⟨hi₂, hlow⟩ := hP₁.1.rmRet hR hok₂
        exact ⟨⟨hi₂, (cellVal_eqB (hlow _ (by bomega) (by bomega)) 8 false 8).trans hP₁.2.1,
          (cellVal_eqB (hlow _ (by bomega) (by bomega)) 4 true 4).trans hP₁.2.2⟩, hR.2⟩)
      (fun _ h => h.1) (fun M' h _ => h.1.rmInv) hi.ok
      (fun M' h => ⟨⟨.local "len", tInt, a₁, rfl, mA_len u b, rfl, declVol_mA (by simp), access_int hT⟩, h.1.cl⟩)
      (show refBlock ⟨L, mA u b⟩ (.global "roman" none) = some rb from hrr)
      (fun M' h => argVals_rm hT h.1.buf h.2.2 lr)
      (fun M' h _ => .done ⟨M', rfl, h⟩)) hP₀ ?_
    rintro _ ⟨M₁, rfl, ⟨hi₁, hs₁, hn₁⟩, hbuf₁⟩
    have hlen := numeral_len (n := k + 1) (by omega)
    generalize hM₂ : storeMem M₁ (b + 4) 4 ((numeral (k + 1)).length : Int) = M₂
    have hi₂ : RInv L E u bl rb bp bc b M₂ := hM₂ ▸ hi₁.storeMem (by bomega) (by bomega) _ _
    have hne₂ : ∀ c, c ≠ b + 4 → M₂.blocks c = M₁.blocks c := fun c h => by rw [← hM₂, storeMem_blocks_ne h]
    have hs₂ := (cellVal_eqB (hne₂ (b + 1) (by bomega)) 8 false 8).trans hs₁
    have hn₂ := (cellVal_eqB (hne₂ (b + 2) (by bomega)) 4 true 4).trans hn₁
    have hl₂ : cellVal M₂ (b + 4) 4 true 4 = some ((numeral (k + 1)).length : Int) := by
      rw [← hM₂, cellVal_storeMem' hi₁.cl, RV.wrap4 (by omega) (by omega)]
    have hbuf₂ : BufHas b M₂ (numeral (k + 1)) := fun j hj => by
      rw [cellValAt_eqB (hne₂ b (by bomega))]; exact hbuf₁ j hj
    refine reach_of_rule exec_nullSeq hP₀ ?_
    -- `shown = n <= 50 || n % 500 == 0 || n == 3999;`
    refine Exec.reach (exec_assignCStmt (Q := fun st => ∃ m', st = .stmt .null _ (mA u b) []
        (storeMem m' (b + 5) 4 (if shown (k + 1) then 1 else 0)) ∧ Observed M₂ m')
      ⟨⟨.local "shown", tInt, a₂, rfl, mA_shown u b, rfl, declVol_mA (by simp), access_int hT⟩, hi₂.csh,
        condVal_shownE hT (by omega) hn₂ lsh⟩ fun m' ho => .done ⟨m', rfl, ho⟩) hP₀ ?_
    rintro _ ⟨M₃', rfl, ho⟩
    have hi₃' := hi₂.observed ho
    generalize hM₃ : storeMem M₃' (b + 5) 4 (if shown (k + 1) then 1 else 0) = M₃
    have hi₃ : RInv L E u bl rb bp bc b M₃ := hM₃ ▸ hi₃'.storeMem (by bomega) (by bomega) _ _
    have hne₃ : ∀ c, c ≠ b + 5 → M₃.blocks c = M₂.blocks c := fun c h => by
      rw [← hM₃, storeMem_blocks_ne h, ho.blocks]
    have hs₃ := (cellVal_eqB (hne₃ (b + 1) (by bomega)) 8 false 8).trans hs₂
    have hn₃ := (cellVal_eqB (hne₃ (b + 2) (by bomega)) 4 true 4).trans hn₂
    have hl₃ := (cellVal_eqB (hne₃ (b + 4) (by bomega)) 4 true 4).trans hl₂
    have hsh₃ : cellVal M₃ (b + 5) 4 true 4 = some (if shown (k + 1) then 1 else 0) := by
      rw [← hM₃, cellVal_storeMem' hi₃'.csh, RV.wrap4 (by split <;> omega) (by split <;> omega)]
    have hbuf₃ : BufHas b M₃ (numeral (k + 1)) := fun j hj => by
      rw [cellValAt_eqB (hne₃ b (by bomega))]; exact hbuf₂ j hj
    refine reach_of_rule exec_nullSeq hP₀ ?_
    -- `for (i = 0; i < len; i++) { … }`
    refine reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    refine reach_of_rule (exec_assignStmt (v := 0) ⟨⟨.local "i", tInt, lz[0]!, rfl, mA_i u b, rfl,
      declVol_mA (by simp), access_int hT⟩, hi₃.ci, pv_cK 0 _⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
    have hne₄ : ∀ c, c ≠ b + 3 → (storeMem M₃ (b + 3) 4 0).blocks c = M₃.blocks c := fun c h =>
      storeMem_blocks_ne h
    rw [show log₀ ++ evs = log₀ ++ evs ++ [] from (List.append_nil _).symm]
    refine inner_spec hLp hW (n := k + 1) (by omega) (checksum_lt k) hPl (fun evs₁ M₄ hw₁ hi₄ hs₄ hn₄ hsh₄ => ?_)
      _ 0 (Nat.zero_add _) _ [] (hi₃.storeMem (by bomega) (by bomega) _ _)
      ((cellVal_eqB (hne₄ (b + 1) (by bomega)) 8 false 8).trans (by simpa using hs₃))
      ((cellVal_eqB (hne₄ (b + 2) (by bomega)) 4 true 4).trans hn₃)
      (by rw [cellVal_storeMem' hi₃.ci, RV.wrap4 (by decide) (by decide)]; rfl)
      ((cellVal_eqB (hne₄ (b + 4) (by bomega)) 4 true 4).trans hl₃)
      ((cellVal_eqB (hne₄ (b + 5) (by bomega)) 4 true 4).trans hsh₃)
      (fun j hj => by rw [cellValAt_eqB (hne₄ b (by bomega))]; exact hbuf₃ j hj)
      (by simpa [shownPre] using Writes.nil)
    have hPa : P (log₀ ++ evs ++ evs₁) := by
      refine seg_nil hPl (pre := shownPre (k + 1) (numeral (k + 1)).length)
        (seg := if shown (k + 1) then ['\n'] else []) (rest := []) ?_ hw₁ rfl
      unfold line shownPre; split <;> simp
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
    -- the end of the pass: `n++`, then the next pass
    have tail : ∀ evs₂ M', Writes (line (k + 1)) (evs₁ ++ evs₂) → RInv L E u bl rb bp bc b M' → Low b M₄ M' →
        Reach (openLTS L E) (fun c => P c.2) W Q
          (.stmt .null (.seq [] (.endBlock [] (.loopFor (some (cmpK .lt (rdL "n" lc₀[0]! lc₀[1]!) 4000
            [lc₀[2]!, lc₀[3]!])) (some (incL "n" li₀))
            (outerS rT rP lr a₁ c₁ lsh a₂ c₂ lz lc li ls lb a c ld gT gP lp lpb ln nT nP lnc) .expr K)))
            (mA u b) [] M', log₀ ++ evs ++ evs₁ ++ evs₂) := by
      intro evs₂ M' hw' hi' hl'
      have hw'' : Writes (lines (k + 1)) (evs ++ (evs₁ ++ evs₂)) := hw.append hw'
      have hP₁ : P (log₀ ++ evs ++ evs₁ ++ evs₂) := by
        have := hP _ (by rw [hout, ← List.append_assoc]; exact (WritesPre.done hw'').append rest)
        simpa only [List.append_assoc] using this
      have hn' := (cellVal_eqB (hl' (b + 2) (by bomega)) 4 true 4).trans hn₄
      have hinc : Inc ⟨L, mA u b⟩ M' (.mk (.var (.local "n")) tInt .lvalue li₀[0]!) true (.signed 32) tInt (b + 2)
          4 true 4 ((k + 1 : Nat) : Int) (((k + 1 : Nat) : Int) + 1) .int :=
        ⟨⟨.local "n", tInt, li₀[0]!, rfl, mA_n u b, rfl, declVol_mA (by simp), access_int hT, rfl⟩, hn',
          ⟨.int, true, 32, rfl, rfl, by
            rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
      refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))) hP₁ ?_
      rw [show (M'.freeAll [] : Mem) = M' from rfl, convInt_int hT (by omega) (by omega)]
      have hs' := (cellVal_eqB (hl' (b + 1) (by bomega)) 8 false 8).trans hs₄
      have := ih (k + 1) (by omega) _ (evs ++ (evs₁ ++ evs₂)) (hi'.storeMem (c := b + 2) (by bomega) (by bomega) 4 (((k + 1 : Nat) : Int) + 1))
        (by rw [cellVal_storeMem_ne (show b + 1 ≠ b + 2 by bomega)]; exact hs')
        (by rw [cellVal_storeMem' hi'.cn, RV.wrap4 (by omega) (by omega)]; push_cast; rfl) hw''
      simpa only [List.append_assoc] using this
    -- `if (shown) putchar('\n');`
    rw [show (M₄.freeAll [] : Mem) = M₄ from rfl]
    by_cases hsh : shown (k + 1)
    · have hpv := pv_mrd (u := u) hT (by simp) (mA_shown u b) hsh₄ ln[0]! ln[1]!
      simp only [hsh, ↓reduceIte] at hpv
      refine reach_of_rule (fun h => exec_ite hpv (fun _ => h) (fun h0 => by simp at h0)) hPa ?_
      refine only_exprS.reach hPa ?_
      refine Exec.reach (exec_call1 notAsm_discard
        (show refBlock ⟨L, mA u b⟩ (.global "putchar" none) = some bc from hLp.resolvePc) (v := 10) rfl _ .src)
        hPa ?_
      rintro _ ⟨fpa, hfa, rfl⟩
      have hsplit : line (k + 1) = shownPre (k + 1) (numeral (k + 1)).length ++ (['\n'] ++ []) := by
        simp [line, shownPre, hsh]
      refine reach_pcReadyR hLp hW hi₄ rfl charArg_nl hfa (seg_pre hPl hsplit hw₁ rfl)
        fun evs₂ M₅ hw₂ hi₅ hl₅ => ?_
      exact tail evs₂ M₅ (by rw [hsplit, List.append_nil]; exact hw₁.append hw₂) hi₅ hl₅
    · have hpv := pv_mrd (u := u) hT (by simp) (mA_shown u b) hsh₄ ln[0]! ln[1]!
      simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hpv
      refine reach_of_rule (fun h => exec_ite hpv (fun h1 => absurd rfl h1) (fun _ => h)) hPa ?_
      have := tail [] M₄ (by simpa [line, shownPre, hsh] using hw₁) hi₄ (Low.refl b M₄)
      simpa only [List.append_nil] using this
end

end TrackerTheorems.Roman
