/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.MainInv

/-!
# `main`'s first loop

    for (;;) {
      if (text[i] == ' ' || text[i] == '\0') {
        reverse(text + start, i - start);
        start = i + 1;
      }
      if (text[i] == '\0')
        break;
      i++;
    }

By induction on the passes left (`scan_loop`): before pass `i ≤ 30`,
with `MInv`, `text` holds the bytes `(scanSt i).2`, `i` holds `i` and
`start` holds `(scanSt i).1` (`ScanSt.lean`). The pass's first statement
(`exec_sepIf`) reverses the word ending at a separator (`exec_rvCall`;
it has at least 2 bytes, `scanSt_len`) and sets `start`, leaving the
state `scanSt (i + 1)` but for `i`; its second breaks out of the loop
(C17 6.8.6.3) at the terminating null, which only pass 30 sees
(`scanSt_nonNull`, `scanSt_null`), and the bytes are then the codes of
`reversed` (`scanSt_final`); otherwise `i++`.
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem scanSt_succ (i : Nat) : scanSt (i + 1) =
    if isSep ((scanSt i).2 i) then (i + 1, revF (scanSt i).2 (scanSt i).1 (i - (scanSt i).1)) else scanSt i := rfl

theorem isSep_iff (c : Int) : isSep c = true ↔ c = 32 ∨ c = 0 := by
  simp [isSep]

/-- An `int` cell after a store of a value in range. -/
theorem cellVal_store4 {M : Mem} {c : BlockId} (h : CellAt M c 4 4) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    cellVal (VerifiedCC.Logic.storeMem M c 4 v) c 4 true 4 = some v := by
  rw [cellVal_storeMem' h, wrapInt_signed (by simpa using h0) (by simpa using h1) (by decide)]

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {u : Nat} {b : BlockId}

/-- **The pass's first statement**, before pass `i ≤ 30` (module
documentation): the continuation `hk` goes on in a memory with `MInv`,
`text` holding `(scanSt (i + 1)).2`, `i` holding `i` and `start`
holding `(scanSt (i + 1)).1`. -/
theorem exec_sepIf (hL : MLink L E u) {lw₁ lw₂ : List SrcPos} {lo : SrcPos} {rT rP : QualType} {r₁ r₂ : SrcPos}
    {la ld : List SrcPos} {rl : SrcPos} {ls : List SrcPos} {k : Cont} {i : Nat} (hi30 : i ≤ 30) {M : Mem}
    (hI : MInv L E u b M) (hh : TxHas M (scanSt i).2) (hiv : cellVal M b 4 true 4 = some (i : Int))
    (hsv : cellVal M (b + 1) 4 true 4 = some ((scanSt i).1 : Int))
    (hk : ∀ M', MInv L E u b M' → TxHas M' (scanSt (i + 1)).2 → cellVal M' b 4 true 4 = some (i : Int) →
      cellVal M' (b + 1) 4 true 4 = some ((scanSt (i + 1)).1 : Int) → Exec L E log Q (.stmt .null k (mA u b) [] M')) :
    Exec L E log Q (.stmt (.ite (.mk (.logOr (txCmp .eq 32 lw₁) (txCmp .eq 0 lw₂)) tInt .rvalue lo)
      (.block #[] #[.expr (callRv rT rP r₁ r₂ la ld rl),
        .expr (.mk (.assign (lvL "start" ls[0]!) (.mk (.arith .add (.signed 32) (rdL "i" ls[1]! ls[2]!) (cK 1 ls[3]!) false)
          tInt .rvalue ls[4]!)) tInt .rvalue ls[5]!)]) .null) k (mA u b) [] M) := by
  have hT := hI.target
  have hb3 := hI.lt
  have hc := scanSt_chars i
  have hst := scanSt_start i hi30
  refine exec_iteC (condVal_sep hT hL hI.tx hh hc (by omega) hiv lw₁ lw₂ lo) (fun M₁ ho h1 => ?_) fun M₁ ho h0 => ?_
  · -- a separator: the word reversed, `start` set
    have hsep : isSep ((scanSt i).2 i) = true := by
      rw [isSep_iff]
      by_cases hn : (scanSt i).2 i = 32 ∨ (scanSt i).2 i = 0
      · exact hn
      · exact absurd (ite_eq_right hn) h1
    have hI₁ := hI.observed ho
    have hh₁ := hh.of_blocks (by rw [ho.blocks])
    have eB : ∀ c, M₁.blocks c = M.blocks c := fun c => by rw [ho.blocks]
    have hiv₁ : cellVal M₁ b 4 true 4 = some (i : Int) := (cellVal_eqB (eB b) 4 true 4).trans hiv
    have hsv₁ : cellVal M₁ (b + 1) 4 true 4 = some ((scanSt i).1 : Int) := (cellVal_eqB (eB _) 4 true 4).trans hsv
    refine exec_block_nil (exec_nullSeq ?_)
    have hlen := scanSt_len i hi30 hsep
    have hes := argVals_rv hT hL hI₁.tx (j := i) (s := (scanSt i).1) (by omega) hst hiv₁ hsv₁ la ld
    refine exec_rvCall hL.rv hL.resolveRv hlen (by omega) hc (mA_unit u b) hI₁.ok hI₁.rv hI₁.tx hh₁ hes rfl
      fun M₂ hR hok₂ => exec_nullSeq ?_
    obtain ⟨hI₂, hlow⟩ := hI₁.rvRet hR hok₂
    have hh₂ : TxHas M₂ (revF (scanSt i).2 (scanSt i).1 (i - (scanSt i).1)) := hR.2.2.2.2
    have hiv₂ : cellVal M₂ b 4 true 4 = some (i : Int) := by
      rw [cellVal_eqB (hlow b (by bomega) (by bomega))]; exact hiv₁
    -- `start = i + 1;`
    have hpv : pureVal ⟨L, mA u b⟩ M₂ (.mk (.arith .add (.signed 32) (rdL "i" ls[1]! ls[2]!) (cK 1 ls[3]!) false)
        tInt .rvalue ls[4]!) = some ((i : Int) + 1) := by
      rw [pv_arith rfl rfl rfl (pv_mrd hT (.inl rfl) (mA_i u b) hiv₂ _ _) pv_const,
        intArith_add_signed ⟨by simp; omega, by simp; omega⟩]
    refine exec_assignStmt ⟨⟨.local "start", tInt, ls[0]!, rfl, mA_start u b, rfl, declVol_mA (.inr rfl),
      access_int hT⟩, hI₂.cs, hpv⟩ (exec_nullSeqEnd (exec_nullEnd ?_))
    rw [show ∀ M : Mem, M.freeAll [] = M from fun _ => rfl]
    rw [scanSt_succ, ite_eq_left hsep] at hk
    refine hk _ (hI₂.storeMem (by bomega) (by bomega) 4 _) (hh₂.storeMem (by bomega) 4 _) ?_ ?_
    · rw [cellVal_storeMem_ne (by bomega)]; exact hiv₂
    · rw [cellVal_store4 hI₂.cs (by omega) (by omega)]; push_cast; rfl
  · -- no separator
    have hsep : isSep ((scanSt i).2 i) = false := by
      rw [Bool.eq_false_iff]; intro hs; rw [isSep_iff] at hs
      rw [ite_eq_left hs] at h0; cases h0
    have e : scanSt (i + 1) = scanSt i := by rw [scanSt_succ, hsep]; rfl
    rw [e] at hk
    have eB : ∀ c, M₁.blocks c = M.blocks c := fun c => by rw [ho.blocks]
    exact hk M₁ (hI.observed ho) (hh.of_blocks (eB 0)) ((cellVal_eqB (eB b) 4 true 4).trans hiv)
      ((cellVal_eqB (eB _) 4 true 4).trans hsv)

/-- **`main`'s first loop** (module documentation), before pass `i`
with `i + r = 30`: the continuation `hk` goes on after the loop in a
memory with `MInv` and `text` holding the codes of `reversed`, then 0. -/
theorem scan_loop (hL : MLink L E u) {lw₁ lw₂ : List SrcPos} {lo : SrcPos} {rT rP : QualType} {r₁ r₂ : SrcPos}
    {la ld : List SrcPos} {rl : SrcPos} {ls lz : List SrcPos} {i₁ i₂ : SrcPos} {K : Cont}
    (hk : ∀ M, MInv L E u b M → TxHas M rvCodes → Exec L E log Q (.stmt .null K (mA u b) [] M)) :
    ∀ r i, i + r = 30 → ∀ M, MInv L E u b M → TxHas M (scanSt i).2 → cellVal M b 4 true 4 = some (i : Int) →
      cellVal M (b + 1) 4 true 4 = some ((scanSt i).1 : Int) →
      Exec L E log Q (.stmt (.for none none (scanS lw₁ lw₂ lo rT rP r₁ r₂ la ld rl ls lz i₁ i₂) .none) K
        (mA u b) [] M) := by
  intro r
  induction r with
  | zero =>
    intro i hi M hI hh hiv hsv
    obtain rfl : i = 30 := by omega
    have hT := hI.target
    refine exec_forNone (exec_block_nil (exec_nullSeq ?_))
    refine exec_sepIf hL (by omega) hI hh hiv hsv fun M₁ hI₁ hh₁ hiv₁ hsv₁ => exec_nullSeq ?_
    have hnull : (scanSt 31).2 30 = 0 := by decide
    refine exec_ite (pv_txCmp hT hL hI₁.tx hh₁ (scanSt_chars 31) (by omega) hiv₁ .eq 0 lz)
      (fun _ => exec_break rfl ?_) fun h0 => by simp [cmpNum, hnull] at h0
    refine hk _ hI₁ (TxHas.congr hh₁ fun x hx => ?_)
    rw [scanSt_succ, ite_eq_left scanSt_sep30]
    exact scanSt_final x hx
  | succ r ih =>
    intro i hi M hI hh hiv hsv
    have hT := hI.target
    have hi30 : i < 30 := by omega
    have hb3 := hI.lt
    refine exec_forNone (exec_block_nil (exec_nullSeq ?_))
    refine exec_sepIf hL (by omega) hI hh hiv hsv fun M₁ hI₁ hh₁ hiv₁ hsv₁ => exec_nullSeq ?_
    have hnn := scanSt_nonNull i hi30
    refine exec_ite (pv_txCmp hT hL hI₁.tx hh₁ (scanSt_chars (i + 1)) (by omega) hiv₁ .eq 0 lz)
      (fun h1 => by simp [cmpNum, hnn] at h1) fun _ => exec_nullSeq ?_
    -- `i++;`
    have hinc : Inc ⟨L, mA u b⟩ M₁ (lvL "i" i₁) true (.signed 32) tInt b 4 true 4 (i : Int) ((i : Int) + 1) .int :=
      ⟨⟨.local "i", tInt, i₁, rfl, mA_i u b, rfl, declVol_mA (.inl rfl), access_int hT, rfl⟩, hiv₁,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine exec_incDecStmt hinc (exec_nullSeqEnd (exec_nullEnd (exec_nullFor ?_)))
    rw [show ∀ M : Mem, M.freeAll [] = M from fun _ => rfl, convInt_int hT (by omega) (by omega)]
    refine ih (i + 1) (by omega) _ (hI₁.storeMem (by bomega) (by bomega) 4 _) (hh₁.storeMem (by bomega) 4 _) ?_ ?_
    · rw [cellVal_store4 hI₁.ci (by omega) (by omega)]; push_cast; rfl
    · rw [cellVal_storeMem_ne (by bomega)]; exact hsv₁
end

end TrackerTheorems.Revcast
