/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCLogic.Rules

/-!
# `c_exec`

`c_exec` runs a goal `Exec L E log Q s` forward through the statements
of `s` by the rules of `VerifiedCCLogic.Rules`, one rule per step,
until it reaches a state it has no rule for: a return (`.ret`), the
test of a loop it has been given an invariant for, or a statement
outside the rules. Each rule's side conditions (the value of a pure
expression, the cell an assignment or a `++`/`--` writes, the absence
of signed overflow in a `++`/`--`, the objects a block allocates) are
tried with the discharger, `c_disch` by default; those
it does not prove are left as goals, after the main one.

* `c_exec using loop "l" (inv := I) (variant := μ)` cuts the loop
  labelled `l` at its test (`exec_loop`): it leaves the pass,
  `∀ m, I m → Exec … (.stmt (.while c body) …)`, and the invariant at
  entry, `I m`.
* `c_exec using loop "for" (inv := I) (variant := μ)` cuts the first
  `for` loop met (`exec_loopFor`) the same way.
* In a pass (a goal whose postcondition has the loop's return edge),
  reaching the loop's test again closes the goal by that edge, leaving
  `I m'` and the variant's decrease.
* `c_exec (names := [h₁, h₂])` names the hypotheses of the branches of
  conditions, in the order they are met: the branch where the
  condition is nonzero gets `h₁ : valOf … ≠ 0`, the other `h₁ : valOf … = 0`,
  then `h₂` for the next condition.
* `c_exec (disch := tac)` discharges side conditions with `tac`.
-/

namespace VerifiedCC.Logic

open Lean Meta Elab Tactic

/-- The default discharger of `c_exec`'s side conditions. `omega` runs
with `BlockId` unfolded (an abbreviation of `Nat` that `omega` does not
see through). -/
macro "c_disch" : tactic => `(tactic| first | assumption | rfl | decide | (simp [*]; done) |
  (simp only [VerifiedCC.Spike.BlockId] at *; omega))

namespace CExec

/-- What `c_exec` was asked. -/
structure Cfg where
  loop : Option (String × Term × Term) := none
  names : List Name := []
  disch : TSyntax `tactic

/-- The state an `Exec` goal is about. -/
def goalState? (g : MVarId) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``Exec 5 then return some ty.appArg! else return none

/-- `e`'s head constructor and arguments, after unfolding definitions. -/
def headOf (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← whnfD e
  match e.getAppFn with
  | .const n _ => return (n, e.getAppArgs)
  | _ => return (.anonymous, #[])

/-- A string literal, after unfolding definitions. -/
def strLit? (e : Expr) : MetaM (Option String) := do
  match (← whnfD e) with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- Try to discharge a side goal; return it if the discharger fails. -/
def discharge (cfg : Cfg) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let saved ← saveState
  let msgs := (← getThe Core.State).messages
  let ok ← try
      let gs ← Tactic.run g (Term.withoutErrToSorry (withoutRecover (evalTactic cfg.disch)))
      let errs := ((← getThe Core.State).messages.toList.filter (·.severity == .error)).length
      pure (gs.isEmpty && errs == (msgs.toList.filter (·.severity == .error)).length)
    catch _ => pure false
  if ok then return []
  saved.restore
  modifyThe Core.State fun s => { s with messages := msgs }
  return [g]

/-- Apply the rule `rule`; the goals it leaves whose type is an `Exec`
judgment, perhaps under hypotheses, are the main ones (in order), the
others side conditions. -/
def applyRule (g : MVarId) (rule : Name) : MetaM (List MVarId × List MVarId) := do
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let mut main := []
  let mut side := []
  for g' in gs do
    let ty ← instantiateMVars (← g'.getType)
    let isMain ← forallTelescopeReducing ty fun _ b => do
      let b ← whnfR b
      return b.isAppOf ``Exec
    if isMain then main := main ++ [g']
    else if ← isProp ty then side := side ++ [g']
  return (main, side)

/-- The rule for a state, if `c_exec` has one: the statement's head and
then its continuation's. -/
def ruleFor (s : Expr) : MetaM (Option Name) := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, args) ← headOf sargs[0]!
  match h with
  | ``LeanCFrontend.Ast.Stmt.null =>
    let (kh, kargs) ← headOf sargs[1]!
    match kh with
    | ``VerifiedCC.C.Cont.seq =>
      let (lh, _) ← headOf kargs[0]!
      return some (if lh == ``List.cons then ``exec_nullSeq else ``exec_nullSeqEnd)
    | ``VerifiedCC.C.Cont.endBlock => return some ``exec_nullEnd
    | ``VerifiedCC.C.Cont.loopWhile => return some ``exec_nullWhile
    | ``VerifiedCC.C.Cont.loopFor =>
      let (sh', sargs') ← headOf kargs[1]!
      if sh' == ``Option.none then return some ``exec_nullFor
      let (eh, eargs) ← headOf sargs'[1]!
      if eh == ``LeanCFrontend.Ast.Expr.mk then
        let (nh, _) ← headOf eargs[0]!
        if nh == ``LeanCFrontend.Ast.ExprNode.assign then return some ``exec_nullForAssign_auto
        if nh == ``LeanCFrontend.Ast.ExprNode.incDec then return some ``exec_nullForIncDec_auto
      return none
    | _ => return none
  | ``LeanCFrontend.Ast.Stmt.label => return some ``exec_label
  | ``LeanCFrontend.Ast.Stmt.block =>
    let xs ← whnfD args[0]!
    let (ah, aargs) ← headOf xs
    if ah == ``Array.mk then
      let (lh, _) ← headOf aargs[1]!
      if lh == ``List.nil then return some ``exec_block_nil
    return some ``exec_block
  | ``LeanCFrontend.Ast.Stmt.expr =>
    let (eh, eargs) ← headOf args[0]!
    if eh == ``LeanCFrontend.Ast.Expr.mk then
      let (nh, _) ← headOf eargs[0]!
      if nh == ``LeanCFrontend.Ast.ExprNode.assign then return some ``exec_assignStmt_auto
      if nh == ``LeanCFrontend.Ast.ExprNode.incDec then return some ``exec_incDecStmt_auto
    return none
  | ``LeanCFrontend.Ast.Stmt.init => return some ``exec_init_auto
  | ``LeanCFrontend.Ast.Stmt.while => return some ``exec_while_auto
  | ``LeanCFrontend.Ast.Stmt.for =>
    let (ch, _) ← headOf args[0]!
    return some (if ch == ``Option.none then ``exec_forNone else ``exec_for_auto)
  | ``LeanCFrontend.Ast.Stmt.ite => return some ``exec_ite_auto
  | ``LeanCFrontend.Ast.Stmt.ret => return some ``exec_ret_auto
  | _ => return none

/-- The label of a labelled `while`, if the state is one. -/
def loopLabel? (s : Expr) : MetaM (Option String) := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, args) ← headOf sargs[0]!
  unless h == ``LeanCFrontend.Ast.Stmt.label do return none
  let (bh, _) ← headOf args[1]!
  unless bh == ``LeanCFrontend.Ast.Stmt.while do return none
  strLit? args[0]!

/-- The state is a `while`'s or a `for`'s test. -/
def isWhile (s : Expr) : MetaM Bool := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return false
  let (h, _) ← headOf sargs[0]!
  return h == ``LeanCFrontend.Ast.Stmt.while || h == ``LeanCFrontend.Ast.Stmt.for

/-- The state is a `for`'s test. -/
def isFor (s : Expr) : MetaM Bool := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return false
  let (h, _) ← headOf sargs[0]!
  return h == ``LeanCFrontend.Ast.Stmt.for

/-- Run the goal forward. `stepped`: a rule has been applied to it.
Returns the goals left: main ones first, then side conditions. -/
partial def run (cfg : Cfg) (g : MVarId) (stepped : Bool) (names : List Name) :
    TacticM (List MVarId × List MVarId × List Name) := do
  let some s ← goalState? g | return ([g], [], names)
  -- Back at a loop's test in a pass: the return edge.
  if stepped && (← isWhile s) then
    let saved ← saveState
    let msgs := (← getThe Core.State).messages
    let errs₀ := (msgs.toList.filter (·.severity == .error)).length
    try
      let gs ← Tactic.run g (Term.withoutErrToSorry (withoutRecover
        (evalTactic (← `(tactic| refine .done (.inr ⟨_, rfl, ?_, ?_⟩))))))
      let errs := ((← getThe Core.State).messages.toList.filter (·.severity == .error)).length
      if errs == errs₀ then return ([], gs, names)
      saved.restore
      modifyThe Core.State fun s => { s with messages := msgs }
    catch _ =>
      saved.restore
      modifyThe Core.State fun s => { s with messages := msgs }
  -- The loop given an invariant.
  if let some (lbl, inv, var) := cfg.loop then
    if (← loopLabel? s) == some lbl then
      let gs ← Tactic.run g (evalTactic (← `(tactic|
        refine exec_label (exec_loop (inv := $inv) (μ := $var) ?_ _ ?_))))
      return (gs, [], names)
    if lbl == "for" && (← isFor s) then
      let gs ← Tactic.run g (evalTactic (← `(tactic|
        refine exec_loopFor (inv := $inv) (μ := $var) ?_ _ ?_)))
      return (gs, [], names)
  let some rule ← ruleFor s | return ([g], [], names)
  let saved ← saveState
  let r ← try some <$> applyRule g rule catch _ => pure none
  let some (main, side) := r | do saved.restore; return ([g], [], names)
  let mut sideLeft := []
  for sg in side do
    sideLeft := sideLeft ++ (← discharge cfg sg)
  let mut mainLeft := []
  let mut names := names
  for mg in main do
    let ty ← instantiateMVars (← mg.getType)
    let mg ← if ty.isForall then
        let (n, rest) := match names with
          | n :: rest => (n, rest)
          | [] => (`hc, [])
        names := rest
        let (_, mg') ← mg.intro n
        pure mg'
      else pure mg
    let (m', s', ns) ← run cfg mg true names
    names := ns
    mainLeft := mainLeft ++ m'
    sideLeft := sideLeft ++ s'
  return (mainLeft, sideLeft, names)

end CExec

syntax cLoop := " using " &"loop " str " (" &"inv" " := " term ")" " (" &"variant" " := " term ")"
declare_syntax_cat cExecOpt
syntax " (" &"names" " := " "[" ident,* "]" ")" : cExecOpt
syntax " (" &"disch" " := " tactic ")" : cExecOpt

/-- `c_exec`: see the module documentation. -/
syntax (name := cExec) "c_exec" (cLoop)? (cExecOpt)* : tactic

elab_rules : tactic
  | `(tactic| c_exec $[$lp]? $opts*) => do
    let loop ← match lp with
      | some l => match l with
        | `(cLoop| using loop $s:str (inv := $i) (variant := $v)) => pure (some (s.getString, i, v))
        | _ => throwUnsupportedSyntax
      | none => pure none
    let mut names := []
    let mut disch ← `(tactic| c_disch)
    for o in opts do
      match o with
      | `(cExecOpt| (names := [$ids,*])) => names := ids.getElems.toList.map (·.getId)
      | `(cExecOpt| (disch := $t)) => disch := t
      | _ => throwUnsupportedSyntax
    let cfg : CExec.Cfg := { loop, names, disch }
    let g ← getMainGoal
    let (main, side, _) ← CExec.run cfg g false names
    replaceMainGoal (main ++ side)

end VerifiedCC.Logic
