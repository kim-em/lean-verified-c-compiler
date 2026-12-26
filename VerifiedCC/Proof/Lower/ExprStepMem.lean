/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.Proof.Lower.MemLv

/-!
# The expression-step theorem

`exprMatch_step_of` assembles the expression-step theorem for
`exprMatchAt fl` from its parts (`StepPartsAt`, `StepParts.lean`) and the
seams of the combined redexes (`MidStepAt`, `MidEnterAt`); the match of a
call returned in memory (`MSAt.memExpr`) stutters on a structural target
step (`exprStep_stutter`) and otherwise steps by `memExpr_step`
(`MemCall.lean`), which is why the theorem sits after `MemCall`.
`exprMatch_step` supplies the parts (`stepPartsAt`), and
`exprMatch_step_all` (`ExprMidEnter.lean`) the seams too.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **The expression-step theorem** for the expression match, from its
parts (`StepPartsAt`) and the seams of the combined redexes (`MidStepAt`,
`MidEnterAt`, lane A21), at the flag `fl`. -/
-- atom: at `am := false` until A5-4b (the atomic decomposition, `MRAt.decomp`)
theorem exprMatch_step_of {vo : Bool} (hP : StepPartsAt fl) (hMid : MidStepAt fl) (hEnter : MidEnterAt fl) {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr e c k a stk m))
    (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m')) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') := by
  by_cases hstut : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')
  · exact .inl (exprStep_stutter hms hst hstut)
  have hns : NoStutter S K := hstut
  cases hms with
  | memExpr hA htm hX hV hm hW hmea hc hk hcode hme hi hstk hdc =>
    exact .inl (memExpr_step hS hA htm hX hV hm hW hmea hc hk hcode hme hi hstk hdc hinv hns hlr.1 hst)
  | memLv hA hX hV hml hcf hne hm hkk hvol hcp hk hcode hme hi hstk hdc =>
    exact .inl (memLv_step hS hA hX hV hml hcf hne hm hkk hvol hcp hk hcode hme hi hstk hdc hinv hns hlr.1 hst)
  | expr hA hX hV hcur hi hstk hdc hrn =>
    rcases hcur with ⟨hfm, hmem⟩ | hmid | hiv
    · have hx : ExprAtAt fl ps us i S K a' stk' m' a stk m _ _ _ := ⟨hA, hX, hV, hi, hstk, hdc, hmem, hlr.1, hrn⟩
      rcases hfm with ⟨n, code₀, r, n', tail, hmr, hcode, hf⟩ | ⟨v, fp, t, he, ht, hd⟩ |
        ⟨v, fp, r, n, cc, cv, n₁, he, hr, hc, hcond, hf⟩
      · by_cases hne : code₀ = []
        · subst hne
          simp only [List.nil_append] at hcode
          exact hP.done hS hx hinv hnc hns hmr (hcode ▸ hf) hst
        · exact exprCode_step hP hEnter hS hx hinv hnc hns hmr hne hcode hf hst rfl
      · exact hP.dec hS hx hinv hnc hns he ht hd hst
      · exact hP.ready hS hx hinv hnc hns he hr hc hcond hf hst
    · exact hMid hS hA hX hV hi hstk hdc hrn hinv hnc hns hlr.1 hmid hst
    · -- A volatile initialiser between its address and its `vstore`
      -- (`InitVolMAt`, iii-2d-2c).
      exact .inl (initVolM_step hS ⟨hA, hX, hV, hi, hstk, hdc, hiv.mem, hlr.1, hrn⟩ hinv hnc hns hiv hst)


end


/-- `exprMatch_step_of` with the proved parts (`stepPartsAt fl`), at the
flag `fl`: the proof components left are the two seams of the combined
redexes, `MidStepAt fl` and `MidEnterAt fl` (lane A21), which
`exprMatch_step_all` discharges (`midStep_holds`, `midEnter_holds`),
besides the theorem's own premises (the setting, the matched state, the
source invariant, the target invariant `LcRes`, and a target step from a
statement `S` with `NotCall S`). -/
-- atom: at `am := false` until A5-4b (the atomic decomposition, `MRAt.decomp`)
theorem exprMatch_step {fl : Bool} {vo : Bool} (hMid : MidStepAt fl) (hEnter : MidEnterAt fl) {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.expr e c k a stk m))
    (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m')) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_of (stepPartsAt fl) hMid hEnter hS hms hinv hnc hlr hst


end VerifiedCC.Proof.Lower
