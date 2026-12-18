/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.InitString
import VerifiedCC.Proof.Lower.ExprMidEnter
import VerifiedCC.Proof.Lower.SimCall
import VerifiedCC.Proof.Lower.CallSearch

/-!
# The statement simulation at the flag

The statement step lemmas (`SimStmt*.lean`, `stmt_reach`) and the zero
initialisations' (`zeroH`) hold at either flag `fl` of the lowering.
Here they are put together for the expression match at the flag
(`exprMatchAt fl`):

* `exprFactsAt`: the facts of the expression match at `fl`
  (`ExprFactsAt fl`). Its start (`exprMatch_start`), resumptions, step
  (`exprMatch_step_all`) and call instructions (`exprMatch_call`) are
  proved at either flag. The first statement of its code
  (`ExprCodeOKH`) is a hypothesis here: at `false` it is
  `exprMatch_codeOK`, which is not yet proved at `true`;
* `stmtAt_reach`: the target's steps from a state matched to a C
  statement, at `fl`, from that fact, with the step of a call
  instruction ready in C (`call_reach`, at either flag).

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

/-- **The facts of the expression match at the flag `fl`**, given the
first statement of its code. -/
@[reducible] def exprFactsAt {fl : Bool} (hcode : ExprCodeOKH fl) : ExprFactsAt fl where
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
  call := by
    intro ps us _ hS E log i dst f sig args K a' stk' m' e c k a stk m hms hinv
    exact exprMatch_call hS hms hinv

/-- **The statement simulation at the flag `fl`**: every step of the
target from a state matched to a C statement is matched (`ReachAt fl`),
given the expression match's fact at `fl` that is not yet proved at
`true` (`ExprCodeOKH`). A call instruction ready in C steps by
`call_reach`. -/
theorem stmtAt_reach {fl : Bool} (hcode : ExprCodeOKH fl) {ps us} [Profiles ps] (hS : SettingAt fl ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : InvAt fl ps (.stmt s k a stk m)) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtFacts_stmt_of_call (exprFactsAt hcode)
    (fun hS => by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hms hinv hR h; exact call_reach hS hms hinv hR h)
    hS hms hinv h

/-- **The steps of a matching state at the flag `fl`**: every step of
the target from a state matched by `MSAt` at `fl` (at a statement, an
expression, a return or the environment) is matched (`ReachAt fl`),
given the first statement of the expression match's code
(`ExprCodeOKH`). The expression's steps are `exprMatch_step_all` and,
at a call instruction, `exprMatch_call` then `call_reach`; the returns'
and the environment's are `ret_step` and `wait_step`. -/
theorem msAt_reach {fl : Bool} (hcode : ExprCodeOKH fl) {ps us} [Profiles ps] (hS : SettingAt fl ps us)
    {E : C.EnvSpec} {log i t s₁ l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i t s₁) (hinv : InvAt fl ps s₁) (h : Lc.Step us E log t l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (s₁, log) l t' := by
  cases hms with
  | stmt hA hX hV hs hi hstk hd => exact stmtAt_reach hcode hS (.stmt hA hX hV hs hi hstk hd) hinv h
  | @expr e c k a stk m S K a' stk' m' P X hA hX hV hc hi hstk hd =>
    have hms := MSAt.expr (EM := exprMatchAt fl us) (ps := ps) (us := us) hA hX hV hc hi hstk hd
    rcases notCall_or (S := S) with hn | ⟨dst, f, sig, args, rfl⟩
    · rcases exprMatch_step_all hS hms hinv hn h with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, -⟩
      · exact hr
      · obtain ⟨c₂, l₂⟩ := s₂
        dsimp only at he hms₂; subst he
        have hl₂ : l₂ = log := by simpa using star_log hs₂
        subst hl₂
        exact Reach.prepend hs₂ (stmtAt_reach hcode hS hms₂ (InvAt.star hS.units hS.objs hs₂ hinv) h)
    · rcases exprMatch_call (E := E) (log := log) hS hms hinv with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, -⟩
      · exact call_reach hS hms hinv hr h
      · obtain ⟨c₂, l₂⟩ := s₂
        dsimp only at he hms₂; subst he
        have hl₂ : l₂ = log := by simpa using star_log hs₂
        subst hl₂
        exact Reach.prepend hs₂ (stmtAt_reach hcode hS hms₂ (InvAt.star hS.units hS.objs hs₂ hinv) h)
  | ret hA hk hrv hstk hd hm =>
    exact Matched.reach (ret_step (i := i) hS.units hS.rets (exprMatch_resumesInt us) (.ret hA hk hrv hstk hd hm) hinv h)
  | wait hstk hd hm =>
    exact Matched.reach (wait_step (i := i) hS.units hS.lower hS.defs (exprMatch_resumesExt us) (.wait hstk hd hm)
      hinv h)
  | halted => cases h
  | trapped => cases h

end VerifiedCC.Proof.Lower
