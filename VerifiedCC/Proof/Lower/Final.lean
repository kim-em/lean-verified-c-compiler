/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimCall
import VerifiedCC.Proof.Lower.SimStmtMain
import VerifiedCC.Proof.Lower.InitString
import VerifiedCC.Proof.Lower.CallSearch
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.Proof.Lower.ExprMidEnter

/-!
# `Lower.correct`, from its open pieces

The assembly of `Lower.correct`'s statement (`CorrectStatement`) from the
facts of the lanes. `correct_of_open` takes the expression-step theorem
for the expression match (`ExprStepH`, `ExprFacts.step` of `exprMatch`);
`correct_of_mid` has it from `exprMatch_step`, given its seams `MidStep`
and `MidEnter` (the steps of the target while a combined redex is between
its lowered load and store, and their entry); and `correct` has it from
`exprMatch_step_all`, where those seams are proved (`midStep_holds`,
`midEnter_holds`), with no hypothesis left.

The rest is proved: the expression match's resumptions, start and
`CodeOK` (`exprMatch_resumesExt`, `exprMatch_resumesInt`,
`exprMatch_start`, `exprMatch_codeOK`), its calls (`exprMatch_call`, from
`callSearch`), the statements' steps (`stmtFacts_stmt`, with the zero initialisations'
`zeroH`), the calls'
(`call_reach`), the target's progress (`rel_progress`, in
`stmtFacts_of`) and the first slice's facts (`sliceFacts`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem

/-- **The expression-step theorem** for the expression match
(`ExprFacts.step`), the premise of `correct_of_open`; `correct` gets it
from `exprMatch_step_all`. -/
def ExprStepH : Prop :=
  ∀ {ps us} [Profiles ps], Setting ps us → ∀ {E log i S K a' stk' m' e c k a stk m l t'},
    MS (exprMatch us) ps us i (.stmt S K a' stk' m') (.expr e c k a stk m) → Inv ps (.expr e c k a stk m) →
    NotCall S → Lc.Step us E log (.stmt S K a' stk' m') l t' →
    Reach (exprMatch us) ps us E i (.expr e c k a stk m, log) l t' ∨
      Handoff (exprMatch us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m')

/-- The facts of the expression match, given its step theorem. -/
def exprFacts_of (hstep : ExprStepH) : ExprFacts where
  EM _ us := exprMatch us
  resumesExt _ us := exprMatch_resumesExt us
  resumesInt _ us := exprMatch_resumesInt us
  start := by
    intro ps us _ _ P X e c k code B a a' stk m mL hA hX hinv h hm
    exact .inl ⟨exprMatch_start hA hX hinv.typed h, hm⟩
  step := hstep
  codeOK := by
    intro ps us _ _ P X e c k a m mL code B a' hA hX h
    exact exprMatch_codeOK hA hX h
  call := by
    intro ps us _ hS E log i dst f sig args K a' stk' m' e c k a stk m hms hinv
    exact exprMatch_call hS hms hinv

/-- **`Lower.correct`, from its open pieces.** -/
theorem correct_of_open (hstep : ExprStepH) : CorrectStatement :=
  correct_of_facts (exprFacts_of hstep)
    (stmtFacts_of _ (stmtFacts_stmt _
      (by
        intro ps us _ hS E
        unfold CallHAt
        intro log i dst f sig args K a' stk' m' e c k a stk m l t' hms hinv hR h
        exact call_reach hS hms hinv hR h)
      (fun hS => zeroH hS)))
    sliceFacts

/-- **`Lower.correct`, from the seams of the expression step**
(`MidStep`, `MidEnter`). -/
theorem correct_of_mid (hMid : MidStep) (hEnter : MidEnter) : CorrectStatement :=
  correct_of_open (by
    intro ps us _ hS E log i S K a' stk' m' e c k a stk m l t' hms hinv hnc h
    exact exprMatch_step hMid hEnter hS hms hinv hnc h)

/-- **`Lower.correct`**, with no hypothesis: the expression step from
`exprMatch_step_all`. -/
theorem correct : CorrectStatement :=
  correct_of_open (by
    intro ps us _ hS E log i S K a' stk' m' e c k a stk m l t' hms hinv hnc h
    exact exprMatch_step_all hS hms hinv hnc h)

end VerifiedCC.Proof.Lower
