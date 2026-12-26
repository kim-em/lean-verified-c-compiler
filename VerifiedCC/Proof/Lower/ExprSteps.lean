/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMatch

/-!
# The expression-step theorem, by the kind of target step

The steps of `Lc` from a state matched to a C expression (`MSAt.expr`,
with `exprMatchAt`), toward the expression-step theorem
(`exprMatch_step_of`, at `false` `ExprFacts.step`):

* the target's stuttering steps (`seq`, `skip` before a `seq`) keep the
  match, at a smaller index (`exprStep_stutter`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **The target's stuttering steps** keep the expression match (the
code still to run and the boundary are unchanged), at a smaller index;
C does not step. -/
theorem exprStep_stutter {i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m))
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t')
    (hs : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')) :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' := by
  obtain ⟨rfl, S', K', rfl, hcfg, hlt⟩ := stutter_cfg hst hs
  cases hms with
  | expr hA hX hV hcur hi hstk hdc hrn =>
    refine .inr ⟨meas S' K', _, .inr ⟨.refl _, by omega⟩, .inl ?_⟩
    exact .expr hA hX hV (by rw [hcfg]; exact hcur) (Nat.le_refl _) hstk hdc hrn
  | memExpr hA htm hX hV hm hW hv hc hk hcode hme _ hstk hdc =>
    refine .inr ⟨meas S' K', _, .inr ⟨.refl _, by omega⟩, .inl ?_⟩
    exact .memExpr hA htm hX hV hm hW hv hc hk (by rw [hcfg]; exact hcode) hme (Nat.le_refl _) hstk hdc
  | memLv hA hX hV hml hcf hne hm hkk hvol hcp hk hcode hme _ hstk hdc =>
    refine .inr ⟨meas S' K', _, .inr ⟨.refl _, by omega⟩, .inl ?_⟩
    exact .memLv hA hX hV hml hcf hne hm hkk hvol hcp hk (by rw [hcfg]; exact hcode) hme (Nat.le_refl _) hstk hdc

end VerifiedCC.Proof.Lower
