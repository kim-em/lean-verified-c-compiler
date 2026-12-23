/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Pass
import TrackerTheorems.Roman.Model

/-!
# A pass of `roman`'s loop

`exec_pass`: from a state between passes, `n` holding `nv`, `unit`
holding `un > 0`, `place` holding `p`, the digit `dg = nv / un` below
10, a pass declares `d = n / unit` (C17 6.5.5p6: for operands at least
0 the quotient truncated toward zero is the floor), stores `n % unit`
into `n`, writes the digit's text `digitText p dg` (`Output.lean`): two
letters for 9 and 4, otherwise `letter (p + 1)` for a digit of at least
5, `d -= 5`, and the loop `while (d-- > 0)` (`exec_dLoop`); then
`unit /= 10` and `place -= 2`, and `d` dies at the end of the pass's
block (C17 6.2.4p2). The letters it reads are those below 7: `p ≤ 6`,
and `p + 2 ≤ 6` for a digit of at least 4.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem tdiv_nat (a b : Nat) : (a : Int).tdiv (b : Int) = ((a / b : Nat) : Int) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega

theorem tmod_nat (a b : Nat) : (a : Int).tmod (b : Int) = ((a % b : Nat) : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {m : Mem} {bd bl : BlockId}
  {K : Cont} {stk : List Frame}
  {ld lc : List SrcPos} {l9 l9c lo₁ li₁ lo₂ li₂ lp₂ : List SrcPos} {a₁ a₂ : SrcPos}
  {l4 l4c lo₃ li₃ lo₄ li₄ lp₄ : List SrcPos} {a₃ a₄ : SrcPos} {lg lg5 lo₅ li₅ lp₅ : List SrcPos} {a₅ : SrcPos}
  {ls lw lw0 lo₆ li₆ : List SrcPos} {a₆ : SrcPos} {lu lpl : List SrcPos}

/-- **A pass of `roman`'s loop** (module documentation). -/
theorem exec_pass (hL : RmLink L u bl) {A : Act} (hA : RmA u m.next A) {P : Mem} {t : List Char} {nv un p : Nat}
    (h : LS m bd bl P nv p un t) (hun : 0 < un) (hnv : nv < 2 ^ 31) (hu : un < 2 ^ 31) (hdg : nv / un < 10)
    (hp : p ≤ 6) (h4 : 4 ≤ nv / un → p + 2 ≤ 6) (hlen : t.length + (digitText p (nv / un)).length ≤ 16)
    (hk : ∀ A' P', RmA u m.next A' →
      LS m bd bl P' ((nv % un : Nat) : Int) ((p : Int) - 2) ((un / 10 : Nat) : Int) (t ++ digitText p (nv / un)) →
      Exec L E log Q (.stmt .null K A' stk P')) :
    Exec L E log Q (.stmt (passS ld lc l9 l9c lo₁ li₁ lo₂ li₂ lp₂ a₁ a₂ l4 l4c lo₃ li₃ lo₄ li₄ lp₄ a₃ a₄ lg lg5 lo₅
      li₅ lp₅ a₅ ls lw lw0 lo₆ li₆ a₆ lu lpl) K A stk P) := by
  have hT := hL.target
  have hv := h.rv
  have hPn := h.Pge
  -- The pass's block: `d` allocated.
  have hloc : ∀ x ∈ ["d"], ∃ lv n al, A.localVar x = some lv ∧ LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, 4, 4, hA.lv_eq (by simp [rmNames]), (rmLV_int hT (by simp)).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc h.ok
  have hcd₁ : CellAt M₁ P.next 4 4 := by
    simpa using hc₁ 0 (by decide) (hA.lv_eq (by simp [rmNames])) ((rmLV_int hT (by simp)).obj.local _ _)
  refine exec_block hal (exec_nullSeq ?_)
  generalize hD : P.next = D at hcd₁
  have hA' : RmA u m.next (bindFrom A ["d"] D) := hA.pass D
  have hdA : (bindFrom A ["d"] D).locals "d" = some D := pass_d
  have h₁ : PS m bd bl D M₁ nv p un t := hD ▸ h.startPass (by simpa using hp₁) hok₁
  generalize hdg' : nv / un = dg at *
  -- `int d = n / unit;`
  have hdv : pureVal ⟨L, bindFrom A ["d"] D⟩ M₁ (.mk (.arith .div (.signed 32) (rdL "n" ld[0]! ld[1]!)
      (rdL "unit" ld[2]! ld[3]!) false) tInt .rvalue ld[4]!) = some (dg : Int) := by
    rw [pv_arith (pv_rdL hT hA' (by simp [rmNames]) hA'.n h₁.rv.n _ _)
      (pv_rdL hT hA' (by simp [rmNames]) hA'.uni h₁.rv.unit _ _) rfl rfl,
      intArith_div_signed (by omega) (by rw [tdiv_nat]; constructor <;> omega), tdiv_nat, hdg']
  refine exec_initInt hdA (hA'.lv_eq (by simp [rmNames])) (rmLV_int hT (by simp)) hcd₁ hdv (exec_nullSeq ?_)
  have hDn : m.next + 5 ≤ D := hD ▸ hPn
  have h₂ := h₁.storeD (dg : Int)
  have hd₂ : cellVal (storeMem M₁ D 4 (dg : Int)) D 4 true 4 = some (dg : Int) := by
    rw [cellVal_storeMem' hcd₁, RV.wrap4 (by omega) (by omega)]
  -- `n %= unit;`
  have hcpdN : Cpd ⟨L, bindFrom A ["d"] D⟩ (storeMem M₁ D 4 (dg : Int)) (lvL "n" lc[2]!) (rdL "unit" lc[0]! lc[1]!)
      .rem (.signed 32) tInt .usualArith .assign m.next 4 true 4 nv un ((nv % un : Nat) : Int) .int :=
    ⟨⟨.local "n", tInt, lc[2]!, rfl, by simp [refBlock, hA'.n], rfl, hA'.declVol (by simp [rmNames]), access_int hT,
      rfl⟩, h₂.rv.n, pv_rdL hT hA' (by simp [rmNames]) hA'.uni h₂.rv.unit _ _, ⟨rfl, rfl⟩, .int, true, 32, rfl, rfl,
      by rw [convInt_int hT (by omega) (by omega), intArith_rem_signed (by omega)
        (by rw [tdiv_nat]; constructor <;> omega), tmod_nat]⟩
  refine exec_compoundStmt hcpdN (exec_nullSeq ?_)
  have hmod : nv % un < 2 ^ 31 := by have := Nat.mod_lt nv hun; omega
  have hmod' : ((nv % un : Nat) : Int) < 2 ^ 31 := by exact_mod_cast hmod
  rw [convInt_int hT (by omega) hmod']
  have h₃ := h₂.storeN (v := ((nv % un : Nat) : Int)) (by omega) hmod'
  have hd₃ : cellVal (storeMem (storeMem M₁ D 4 (dg : Int)) m.next 4 ((nv % un : Nat) : Int)) D 4 true 4 =
      some (dg : Int) := by
    rw [cellVal_storeMem_ne (by bomega)]; exact hd₂
  generalize storeMem (storeMem M₁ D 4 (dg : Int)) m.next 4 ((nv % un : Nat) : Int) = P₃ at h₃ hd₃
  -- The rest of the pass, once the digit's text is written.
  have fin : ∀ P₄, PS m bd bl D P₄ ((nv % un : Nat) : Int) p un (t ++ digitText p dg) →
      Exec L E log Q (.stmt .null (.seq [cpdS .div "unit" (cK 10 lu[0]!) [lu[1]!, lu[2]!],
        cpdS .sub "place" (cK 2 lpl[0]!) [lpl[1]!, lpl[2]!]] (.endBlock (List.range' D 1) K))
        (bindFrom A ["d"] D) stk P₄) := by
    intro P₄ h₄
    refine exec_nullSeq (exec_compoundStmt (z := ((un / 10 : Nat) : Int)) (kl := .int)
      ⟨⟨.local "unit", tInt, lu[1]!, rfl, by simp [refBlock, hA'.uni], rfl, hA'.declVol (by simp [rmNames]),
        access_int hT, rfl⟩, h₄.rv.unit, pv_cK 10 _, ⟨rfl, rfl⟩, .int, true, 32, rfl, rfl,
        by rw [convInt_int hT (by omega) (by omega), intArith_div_signed (by decide)
          (by rw [show (10 : Int) = ((10 : Nat) : Int) from rfl, tdiv_nat]; constructor <;> omega),
          show (10 : Int) = ((10 : Nat) : Int) from rfl, tdiv_nat]⟩ (exec_nullSeq ?_))
    rw [convInt_int hT (by omega) (by omega)]
    have h₅ := h₄.storeU (v := ((un / 10 : Nat) : Int)) (by omega) (by omega)
    refine exec_compoundStmt (z := (p : Int) - 2) (kl := .int)
      ⟨⟨.local "place", tInt, lpl[1]!, rfl, by simp [refBlock, hA'.place], rfl, hA'.declVol (by simp [rmNames]),
        access_int hT, rfl⟩, h₅.rv.place, pv_cK 2 _, ⟨rfl, rfl⟩, .int, true, 32, rfl, rfl,
        by rw [convInt_int hT (by omega) (by omega)]; exact intArith_sub_signed ⟨by omega, by omega⟩⟩
      (exec_nullSeqEnd (exec_nullEnd ?_))
    rw [convInt_int hT (by omega) (by omega)]
    exact hk _ _ hA' (h₅.storeP (by omega) (by omega)).endPass
  -- The digit's value, for the tests.
  have hdv₃ : ∀ (l₁ l₂ : SrcPos), pureVal ⟨L, bindFrom A ["d"] D⟩ P₃ (rdL "d" l₁ l₂) = some (dg : Int) :=
    pv_rdL hT hA' (by simp [rmNames]) hdA hd₃
  have e₀ : ∀ X : Mem, X.freeAll [] = X := fun _ => rfl
  refine exec_ite (pv_cmpK (hdv₃ _ _) rfl 9 l9c) (fun h9 => ?_) fun h9 => ?_
  · -- `d == 9`
    have h9' : dg = 9 := by simp [cmpNum] at h9; omega
    subst h9'
    refine exec_block_nil (exec_nullSeq ?_)
    obtain ⟨hi₁, hag₁, hla₁⟩ := idx_place hT hA' h₃.rv ((t.length : Int) + 1) l9[2]! l9[3]!
    have hl₀ : t.length + 2 ≤ 16 := by simpa [digitText] using hlen
    refine exec_putPS hL hA' h₃ (by omega) (by omega) hi₁ hag₁ hla₁ fun P' h' _ => exec_nullSeq ?_
    obtain ⟨hi₂, hag₂, hla₂⟩ := idx_placeK hT hA' h'.rv (k := 2) ⟨by omega, by omega⟩
      (((t ++ [letter p]).length : Int) + 1) lp₂
    rw [show ((p : Int) + 2) = ((p + 2 : Nat) : Int) by omega] at hi₂
    refine exec_putPS hL hA' h' (by simp; omega) (by omega) hi₂ hag₂ hla₂ fun P'' h'' _ =>
      exec_nullSeqEnd (exec_nullEnd ?_)
    rw [e₀]
    refine fin _ ?_
    simpa [digitText] using h''
  refine exec_ite (pv_cmpK (hdv₃ _ _) rfl 4 l4c) (fun h4' => ?_) fun h4' => ?_
  · -- `d == 4`
    have h4'' : dg = 4 := by simp [cmpNum] at h4'; omega
    subst h4''
    refine exec_block_nil (exec_nullSeq ?_)
    obtain ⟨hi₁, hag₁, hla₁⟩ := idx_place hT hA' h₃.rv ((t.length : Int) + 1) l4[2]! l4[3]!
    have hl₀ : t.length + 2 ≤ 16 := by simpa [digitText] using hlen
    refine exec_putPS hL hA' h₃ (by omega) (by omega) hi₁ hag₁ hla₁ fun P' h' _ => exec_nullSeq ?_
    obtain ⟨hi₂, hag₂, hla₂⟩ := idx_placeK hT hA' h'.rv (k := 1) ⟨by omega, by omega⟩
      (((t ++ [letter p]).length : Int) + 1) lp₄
    rw [show ((p : Int) + 1) = ((p + 1 : Nat) : Int) by omega] at hi₂
    refine exec_putPS hL hA' h' (by simp; omega) (by omega) hi₂ hag₂ hla₂ fun P'' h'' _ =>
      exec_nullSeqEnd (exec_nullEnd ?_)
    rw [e₀]
    refine fin _ ?_
    simpa [digitText] using h''
  -- The other digits.
  have h9' : dg ≠ 9 := by simp [cmpNum] at h9; omega
  have h4'' : dg ≠ 4 := by simp [cmpNum] at h4'; omega
  refine exec_block_nil (exec_nullSeq ?_)
  refine exec_ite (pv_cmpK (hdv₃ _ _) rfl 5 lg5) (fun h5 => ?_) fun h5 => ?_
  · -- `d >= 5`: `letter (p + 1)`, `d -= 5`, then the loop.
    have h5' : 5 ≤ dg := by simp [cmpNum] at h5; omega
    have hl₀ : t.length + 1 + (dg - 5) ≤ 16 := by
      have : (digitText p dg).length = 1 + (dg - 5) := by simp [digitText, h9', h4'', h5']; omega
      omega
    refine exec_block_nil (exec_nullSeq ?_)
    obtain ⟨hi₂, hag₂, hla₂⟩ := idx_placeK hT hA' h₃.rv (k := 1) ⟨by omega, by omega⟩ ((t.length : Int) + 1) lp₅
    rw [show ((p : Int) + 1) = ((p + 1 : Nat) : Int) by omega] at hi₂
    refine exec_putPS hL hA' h₃ (by omega) (by omega) hi₂ hag₂ hla₂ fun P' h' hd' => exec_nullSeq ?_
    have hdP' := hd' _ hd₃
    refine exec_compoundStmt (z := (dg : Int) - 5) (kl := .int)
      ⟨⟨.local "d", tInt, ls[1]!, rfl, by simp [refBlock, hdA], rfl, hA'.declVol (by simp [rmNames]),
        access_int hT, rfl⟩, hdP', pv_cK 5 _, ⟨rfl, rfl⟩, .int, true, 32, rfl, rfl,
        by rw [convInt_int hT (by omega) (by omega)]; exact intArith_sub_signed ⟨by omega, by omega⟩⟩
      (exec_nullSeqEnd (exec_nullEnd ?_))
    rw [e₀, convInt_int hT (by omega) (by omega)]
    refine exec_nullSeq ?_
    have hd₆ : cellVal (storeMem P' D 4 ((dg : Int) - 5)) D 4 true 4 = some ((dg - 5 : Nat) : Int) := by
      rw [cellVal_storeMem' (cellAt_of_cellVal hdP'), RV.wrap4 (by omega) (by omega)]; congr 1; omega
    refine exec_dLoop hL hA' hdA (by omega) (dg - 5) _ _ (h'.storeD _) hd₆ (by simp only [List.length_append, List.length_singleton]; omega) fun P'' h'' =>
      exec_nullSeqEnd (exec_nullEnd ?_)
    rw [e₀]
    refine fin _ ?_
    simpa [digitText, h9', h4'', h5', List.append_assoc] using h''
  · -- `d < 5`: the loop.
    have h5' : dg < 5 := by simp [cmpNum] at h5; omega
    have hl₀ : t.length + dg ≤ 16 := by
      have : (digitText p dg).length = dg := by simp [digitText, h9', h4'', show ¬ 5 ≤ dg by omega]
      omega
    refine exec_nullSeq ?_
    refine exec_dLoop hL hA' hdA (by omega) dg _ _ h₃ hd₃ hl₀ fun P'' h'' => exec_nullSeqEnd (exec_nullEnd ?_)
    rw [e₀]
    refine fin _ ?_
    simpa [digitText, h9', h4'', show ¬ 5 ≤ dg by omega] using h''
end

end TrackerTheorems.Roman
