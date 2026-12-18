/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.InitString
import VerifiedCC.Proof.Lower.ExprMidEnter

/-!
# The statement simulation at the flag

The statement step lemmas (`SimStmt*.lean`, `stmt_reach`) and the zero
initialisations' (`zeroH`) hold at either flag `fl` of the lowering.
Here they are put together for the expression match at the flag
(`exprMatchAt fl`):

* `exprFactsAt`: the facts of the expression match at `fl`
  (`ExprFactsAt fl`). Its start (`exprMatch_start`), resumptions and
  step (`exprMatch_step_all`) are proved at either flag. The first
  statement of its code (`ExprCodeOKH`) and its call instructions
  (`ExprCallH`) are hypotheses here: at `false` they are
  `exprMatch_codeOK` and `exprMatch_call`, which are not yet proved at
  `true`;
* `stmtAt_reach`: the target's steps from a state matched to a C
  statement, at `fl`, from those two facts and the step lemma of a call
  instruction ready in C (`CallHAt fl`, `call_reach` at `false`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem

/-- The first statement of the code the expression match at the flag
`fl` runs, if any, is `StOK` (`ExprFactsAt.codeOK`). -/
def ExprCodeOKH (fl : Bool) : Prop :=
  ∀ {ps us} [Profiles ps], SettingAt fl ps us → ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
    X.E = (funcCtx Target.x86_64_linux P a.body).E → (exprMatchAt fl us).cur X e c k a m mL code B a' →
    CodeOK a'.fn code B

/-- At a call instruction, C silently goes wrong, or its operands are
ready (both `CallReadyAt fl`), or C hands off to the statements, for
the expression match at the flag `fl` (`ExprFactsAt.call`). -/
def ExprCallH (fl : Bool) : Prop :=
  ∀ {ps us} [Profiles ps], SettingAt fl ps us → ∀ {E log i dst f sig args K a' stk' m' e c k a stk m},
    MSAt (exprMatchAt fl us) ps us fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m) →
    InvAt fl ps (.expr e c k a stk m) →
    CallReadyAt fl (exprMatchAt fl us) ps us E log dst f sig args K a' m' e c k a stk m ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log)
        (.stmt (.instr (.call dst f sig args)) K a' stk' m')

/-- **The facts of the expression match at the flag `fl`**, given the
first statement of its code and its call instructions. -/
@[reducible] def exprFactsAt {fl : Bool} (hcode : ExprCodeOKH fl) (hcall : ExprCallH fl) : ExprFactsAt fl where
  EM _ us := exprMatchAt fl us
  resumesExt _ us := exprMatch_resumesExt us
  resumesInt _ us := exprMatch_resumesInt us
  start := by
    intro ps us _ _ P X e c k code B a a' stk m mL hA hX hinv h hm
    exact .inl ⟨exprMatch_start hA hX hinv.typed h, hm⟩
  step := by
    intro ps us _ hS E log i S K a' stk' m' e c k a stk m l t' hms hinv hnc h
    exact exprMatch_step_all hS hms hinv hnc h
  codeOK := hcode
  call := hcall

/-- **The statement simulation at the flag `fl`**: every step of the
target from a state matched to a C statement is matched (`ReachAt fl`),
given the expression match's facts at `fl` that are not yet proved at
`true` (`ExprCodeOKH`, `ExprCallH`) and the step lemma of a call
instruction ready in C (`CallHAt fl`). -/
theorem stmtAt_reach {fl : Bool} (hcode : ExprCodeOKH fl) (hcall : ExprCallH fl)
    (hready : ∀ {ps us} [Profiles ps], SettingAt fl ps us → ∀ {E}, CallHAt fl (exprMatchAt fl us) ps us E)
    {ps us} [Profiles ps] (hS : SettingAt fl ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : InvAt fl ps (.stmt s k a stk m)) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtFacts_stmt_of_call (exprFactsAt hcode hcall) hready hS hms hinv h

end VerifiedCC.Proof.Lower
