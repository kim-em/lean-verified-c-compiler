/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Link

/-!
# Link monotonicity: the step transport (#913)

A step of a state without calls that satisfies `Good` is a step of
either link. `Good` asks, of every activation the state runs: that both
links read its unit alike (`CtxAgree`), that they agree on whether its
function is `_Noreturn`, that the frames above it are callers
(`CallerStack`), and that every variadic slot names a unit of `L` (`NB`).
-/

namespace VerifiedCC.Logic.Link

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

/-! ### The step transport -/

open VerifiedCC.Logic.NoCall

/-- **A state both links run alike**: its activation's unit agrees
(`CtxAgree`), and so does whether its function is `_Noreturn`; no
internal frame is on top of its stack (`CallerStack`: its return is to
the environment); and its memory meets the slot bound `NB`. -/
def Good (L L' : Linked) (B : Nat) : State → Prop
  | .stmt _ _ a stk m | .expr _ _ _ a stk m | .ret _ _ a stk m =>
    CtxAgree L L' a.unit B ∧ (L'.NoreturnFn a.fn ↔ L.NoreturnFn a.fn) ∧ CallerStack stk ∧ NB B m
  | .emit _ s => Good L L' B s
  | .wait .. => False
  | _ => True

theorem Good.symm {L L' : Linked} {B : Nat} : ∀ {s : State}, Good L L' B s → Good L' L B s
  | .stmt .., ⟨hA, hnr, hc, hN⟩ | .expr .., ⟨hA, hnr, hc, hN⟩ | .ret .., ⟨hA, hnr, hc, hN⟩ =>
    ⟨hA.symm, hnr.symm, hc, hN⟩
  | .emit _ s, h => Good.symm (s := s) h
  | .wait .., h => h
  | .wrong, h | .envWrong, h | .halted, h | .trapped, h | .refused, h => h

open Lean Elab Tactic Meta in
/-- The candidate tactics for a goal whose relation is `hd`: its
transport, either way. -/
def agreeCands (hd : Name) : TacticM (Array (TSyntax `tactic)) := do
  let hA := mkIdent `hA
  let hN := mkIdent `hN
  let two (f : Ident) (nb : Bool) : TacticM (Array (TSyntax `tactic)) := do
    if nb then
      pure #[← `(tactic| exact $f $hA (NB.of_eq $hN (by va_close)) ‹_›),
        ← `(tactic| exact $f ($hA).symm (NB.of_eq $hN (by va_close)) ‹_›)]
    else pure #[]
  if hd == ``Red then two (mkIdent ``red_agree) true
  else if hd == ``RedUB then two (mkIdent ``redUB_agree) true
  else if hd == ``AtomicStep then two (mkIdent ``atomicStep_agree) true
  else if hd == ``AtomicUBSome then two (mkIdent ``atomicUBSome_agree) true
  else if hd == ``AtomicVolStep then two (mkIdent ``atomicVolStep_agree) true
  else if hd == ``HitEv then
    pure #[← `(tactic| exact hitEv_agree ($hA).at_ ‹_›), ← `(tactic| exact hitEv_agree ($hA).at_.symm ‹_›)]
  else if hd == ``AllocLocals then
    pure #[← `(tactic| exact (allocLocals_agree ($hA).at_ ‹_›).1), ← `(tactic| exact (allocLocals_agree ($hA).at_.symm ‹_›).1)]
  else if hd == ``Enter then
    pure #[← `(tactic| exact (enter_agree ($hA).at_ ‹_›).1), ← `(tactic| exact (enter_agree ($hA).at_.symm ‹_›).1)]
  else if hd == ``ToAbiRet then
    pure #[← `(tactic| exact toAbiRet_agree ($hA).at_.target ‹_›), ← `(tactic| exact toAbiRet_agree ($hA).at_.symm.target ‹_›)]
  else if hd == ``OfAbiRet then
    pure #[← `(tactic| exact ofAbiRet_agree ($hA).at_.target ‹_›), ← `(tactic| exact ofAbiRet_agree ($hA).at_.symm.target ‹_›)]
  else if hd == ``VolStep then
    pure #[← `(tactic| exact volStep_agree ($hA).at_ ‹_›), ← `(tactic| exact volStep_agree ($hA).at_.symm ‹_›)]
  else pure #[]

open Lean Elab Tactic Meta in
/-- Peel `n` existentials: their number and the body's head. -/
partial def existsShape (e : Lean.Expr) : MetaM (Nat × Name × Nat) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``Exists 2 then
    match e.getArg! 1 with
    | .lam n t b bi => withLocalDecl n bi t fun x => do
        let (k, h, c) ← existsShape (b.instantiate1 x)
        pure (k + 1, h, c)
    | _ => pure (0, .anonymous, 1)
  else
    let rec conjs (e : Lean.Expr) : Nat := if e.isAppOfArity ``And 2 then conjs (e.getArg! 1) + 1 else 1
    let hd := if e.isAppOfArity ``And 2 then e.getArg! 0 else e
    pure (0, hd.getAppFn.constName?.getD .anonymous, conjs e)

open Lean Elab Tactic Meta in
/-- A premise of the step, from the other link's: the same fact, a
relation transported, or a negated relation, transported back. -/
partial def agreeRel : TacticM Unit := withMainContext do
  let s ← saveState
  try evalTactic (← `(tactic| assumption)); return catch _ => s.restore
  let tgt ← instantiateMVars (← getMainTarget)
  if tgt.isAppOfArity ``Not 1 then
    let (n, hd, c) ← existsShape (tgt.getArg! 0)
    if n > 0 then
      for h in (← getLCtx) do
        if h.isImplementationDetail then continue
        let ty ← instantiateMVars h.type
        unless ty.isAppOfArity ``Not 1 do continue
        let (n', hd', c') ← existsShape (ty.getArg! 0)
        unless n' == n && hd' == hd && c' == c do continue
        let xs := (List.range n).toArray.map fun i => mkIdent (Name.mkSimple s!"x_{i}")
        let hr := (List.range c).toArray.map fun i => mkIdent (Name.mkSimple s!"hrel_{i}")
        let qs ← (List.range c).toArray.mapM fun _ => `(?_)
        let hs ← Term.exprToSyntax h.toExpr
        let s ← saveState
        try
          evalTactic (← `(tactic| intro ⟨$xs,*, $hr,*⟩))
          evalTactic (← `(tactic| apply $hs))
          evalTactic (← `(tactic| refine ⟨$xs,*, $qs,*⟩))
          for g in ← getGoals do
            setGoals [g]
            agreeRel
          return
        catch _ => s.restore
    throwError m!"agree_rel: no negated premise fits{indentExpr tgt}"
  if tgt.isAppOfArity ``Exists 2 then
    let (n, hd, c) ← existsShape tgt
    for h in (← getLCtx) do
      if h.isImplementationDetail then continue
      let ty ← instantiateMVars h.type
      unless ty.isAppOfArity ``Exists 2 do continue
      let (n', hd', c') ← existsShape ty
      unless n' == n && hd' == hd && c' == c do continue
      let xs := (List.range n).toArray.map fun i => mkIdent (Name.mkSimple s!"x_{i}")
      let hr := (List.range c).toArray.map fun i => mkIdent (Name.mkSimple s!"hrel_{i}")
      let qs ← (List.range c).toArray.mapM fun _ => `(?_)
      let hs ← Term.exprToSyntax h.toExpr
      let s ← saveState
      try
        evalTactic (← `(tactic| obtain ⟨$xs,*, $hr,*⟩ := $hs))
        evalTactic (← `(tactic| refine ⟨$xs,*, $qs,*⟩))
        for g in ← getGoals do
          setGoals [g]
          agreeRel
        return
      catch _ => s.restore
    throwError m!"agree_rel: no existential premise fits{indentExpr tgt}"
  let hd := tgt.getAppFn.constName?.getD .anonymous
  for c in ← agreeCands hd do
    let s ← saveState
    try evalTactic c; return catch _ => s.restore
  throwError m!"agree_rel: no transport fits{indentExpr tgt}"

elab "agree_rel" : tactic => agreeRel

set_option hygiene false in
macro "agree_step" : tactic => `(tactic| (
  all_goals (try simp only [← hT, ← hC, ← hE, ← hP, ← hU, ← hD])
  all_goals apply_case_ctor Step
  all_goals (try simp only [hT, hC, hE, hP, hU, hD, pathSized_agree hA.at_, vlaSizeOk_agree hA.at_,
    vlaSizeKnown_agree hA.at_, hnr, volTouch_agree hA.at_, volTouchAgg_agree hA.at_, bfTouch_agree hA.at_])
  all_goals agree_rel))

set_option maxHeartbeats 4000000 in
/-- **A step of a good state without calls is a step of the other
link**, with the same label. -/
theorem step_agree {L L' : Linked} {E : EnvSpec} {log : List Event} {B : Nat} {s s' : State} {l : Option Event}
    (hg : Good L L' B s) (hs : stNC s = true) (h : Step L E log s l s') : Step L' E log s l s' := by
  cases h
  case call =>
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := callStep_plug ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
    simp only [stNC, Bool.and_eq_true] at hs
    exact not_plug_call hs.1.1.1.1 hp
  case callUB =>
    exfalso
    simp only [stNC, Bool.and_eq_true] at hs
    exact not_plug_call hs.1.1.1.1 ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›
  case callPreUB =>
    exfalso
    simp only [stNC, Bool.and_eq_true] at hs
    exact not_plug_call hs.1.1.1.1 ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›
  case callPreCompUB =>
    exfalso
    simp only [stNC, Bool.and_eq_true] at hs
    exact not_plug_call hs.1.1.1.1 ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›
  case retInternal => simp [Good, CallerStack] at hg
  case emitNil => exact .emitNil
  case emitCons => exact .emitCons
  all_goals (try (simp [Good] at hg; done))
  all_goals (simp only [Good] at hg; obtain ⟨hA, hnr, hcs, hN⟩ := hg)
  all_goals (
    have hT := hA.at_.target
    have hC := hA.at_.comps
    have hE := hA.at_.enums
    have hP := hA.at_.prog
    have hU := hA.at_.units
    have hD := hA.at_.declTy)
  agree_step

end VerifiedCC.Logic.Link
