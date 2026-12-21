/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic
import VerifiedCCLogic.Cond

/-!
# `c_exec`

`c_exec` runs a goal `Exec L E log Q s` forward through the statements
of `s` by the rules of `VerifiedCCLogic.Rules`, one rule per step,
until it reaches a state it has no rule for: a return (`.ret`), the
test of a loop it has been given an invariant for, or a statement
outside the rules. Each rule's side conditions (the value of a pure
expression, the cell an assignment, a `++`/`--` or a compound assignment
writes, the absence of signed overflow in a `++`/`--`, that a compound
assignment's operation has a result (`intArith`: not on signed
overflow, a division or remainder by zero, `INT_MIN % -1` or a shift
count out of range;
a signed `<<` that overflows has one, docs/C-SEMANTICS.md), the objects
a block allocates) are
tried with the discharger, `c_disch` by default; those
it does not prove are left as goals, after the main one.

* `c_exec using loop "l" (inv := I) (variant := μ)` cuts the loop
  labelled `l` at its test (`exec_loop`): it leaves the pass,
  `∀ m, I m → Exec … (.stmt (.while c body) …)`, and the invariant at
  entry, `I m`.
* `c_exec using loop "for" (inv := I) (variant := μ)` cuts the first
  `for` loop met (`exec_loopFor`) the same way.
* In a pass (a goal whose postcondition is `Q ∨ LoopBack …` for this
  loop head, as `exec_loopStmt` leaves it), reaching the loop's test
  again closes the goal by that edge, leaving `I m'` and the variant's
  decrease. The head must be reached with the activation it was cut
  at: a loop whose body declares locals (which `AllocLocals` binds in
  the activation) is not covered yet.
* A loop with no invariant is run through: its test is split, and the
  second time its test is met on a path, `c_exec` stops there and
  leaves the goal. A branch whose hypothesis `c_exec` refutes (below)
  is closed; any other is left.
* A condition (`condVal`, `exec_whileC_auto` and the like) leaves each
  branch in a memory observing the test's (`Observed m m'`).
* **The context: best effort.** `c_exec` uses the facts in the context
  to discharge side conditions, to see that a rule does not apply, and
  to close branches, by the checks below and no others. They are not
  complete: a side condition it does not discharge, a branch whose
  hypothesis it does not refute, and a rule it does not see is
  inapplicable are left to the caller (as goals, or as an applied rule's
  premises). That is the expected behaviour, not a defect.

  Each check is optional: one that fails, by any error including a
  runtime one (the recursion depth, which a cycle of observations or an
  equation that rewrites to itself reaches), is skipped with the state
  as before it (`CExec.optional`, `tryTac`), and `c_exec` goes on. (The
  heartbeats are the declaration's: a check that spends them all leaves
  none for what follows.)

  The checks run on the context as it is, then on its *normal form*
  (`CExec.normalize`): `simp only … at *`, so in the goal and in every
  hypothesis nothing else depends on,
  - a value (`condVal`, `cvalOf`, `pureVal`, `valOf`) in a memory `m'`
    becomes the value in `m`, for each hypothesis `Observed m m'` with
    `m'` not `m` (`Observed.condVal_eq` and the like), repeatedly: along
    chains of observations and to a common origin; a memory with two
    observations is taken back along one of them, and a cycle of
    observations defeats the normal form (it is skipped);
  - a condition value becomes the pure value where `condPure` is decided
    true (`condVal_eq_pureVal`, `cvalOf_eq_valOf`), and a pure value
    becomes `none` (`valOf` 0) where it is decided false
    (`pureVal_eq_none_of_condPure`, `valOf_eq_zero_of_condPure`).

  *Evaluation* (`CExec.evalPrep`) simplifies one goal or hypothesis with
  the context's value equations (an equation one side of which is
  `condVal`, `pureVal`, `cvalOf` or `valOf` applied, either way round; a
  `condVal` one also as `cvalOf`) as rewrites tried first at every
  subterm, then `condVal`, `pureVal`, `cvalOf` and `valOf` unfolded on
  the expression's constructors (the ASTs unfolded alike, `astCtors`).

  - *Discharge* (`discharge`): the discharger (`c_disch`, or `disch :=
    tac`), then evaluation of the side condition (`evalCloses`).
  - *Rollback* (`decidedFalse`, then `decidedFalseNormal` on the normal
    form): a side condition left is decided false by `decide`, by
    reduction (`of_decide_eq_true rfl`), by `simp [*]`, or by
    evaluation refuting it (`evalRefutes`); with witnesses still
    unknown, by `simp [*]` taking it to `False`.
  - *Branch closing* (`refute`, `refuteIn`): `False` from the branch
    hypothesis, by `contradiction`, by reduction (`exact absurd h
    (of_decide_eq_true rfl)`, as for `if (2 * 3 || n)`), or by
    evaluation refuting it.

  Scope: hypotheses are recognised by their syntactic head (`Observed …`,
  a value equation as above; and, for `c_disch`, whatever `assumption`
  and `simp [*]` use, `….isSome` hypotheses included), with no
  unfolding of the caller's definitions, abbreviations or `let` values;
  `condPure` is decided by `decide` on the expression, so it needs the
  nodes down to the decision to be closed terms, as in the frontend's
  frozen programs (an AST built from a local parameter is taken as
  neither).

  What does hold:
  - every goal `c_exec` closes is closed by a proof term, built by the
    rules and the tactics above (`c_disch` or the caller's `disch`) and
    checked by the kernel with the declaration; `c_exec` itself
    introduces no unproved step, and no assumption beyond the standard
    ones its tactics' proofs use;
  - when it decides that a side condition of a rule it applied is false,
    it restores that step's goal unchanged and stops there;
  - every goal it leaves is the goal it was given, or a premise of a
    rule it applied (the rules above, `exec_loop`, `exec_loopFor`, the
    loop's return edge), with only that premise's own binders and
    hypotheses introduced (a branch hypothesis, an observed memory and
    its `Observed`, a successor memory), or a witness such a premise
    mentions that no other premise determined. It adds no hypothesis of
    its own: what it derives on the way (normal forms, evaluations)
    either closes a goal or is discarded. A goal it leaves may still
    carry an impossible hypothesis, a branch hypothesis it did not
    refute, exactly as the rule states it.
* `c_exec (names := [h₁, h₂, …])` names the branch hypotheses one per
  branch, in the order the branches are run, depth first: for one
  condition, the branch where it is nonzero gets `h₁ : valOf … ≠ 0`
  and the other `h₂ : valOf … = 0` for a pure test (`exec_ite_auto`,
  `exec_while_auto`, `exec_for_auto`), `h₁ : cvalOf … ≠ 0` and
  `h₂ : cvalOf … = 0` for a condition (`exec_iteC_auto`,
  `exec_whileC_auto`, `exec_forC_auto`, each branch first in an observed
  memory, its two binders inaccessible under Lean's default
  `tactic.hygienic`); with a condition inside the first
  branch, that branch's sub-branches take `h₂` and `h₃`, and the second
  branch of the outer condition `h₄`. A branch closed as decided uses
  its name too. Unnamed ones, and the binders of a successor memory
  (`int x;`), are inaccessible under the default `tactic.hygienic`
  (`rename_i`, `‹_›`).
* The invariant and the variant are elaborated where `c_exec` is
  called, so the names in them are the caller's.
* An expression outside the rules (`return n--;`, a call) stops
  `c_exec` there, with the goal left as it is.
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
  if e.isConstOf .anonymous then return (.anonymous, #[])
  let e ← whnfD e
  match e.getAppFn with
  | .const n _ =>
    -- A term stuck on a variable (`if flag then … else …`) is unknown,
    -- like a variable.
    if (← getEnv).isConstructor n then return (n, e.getAppArgs) else return (.anonymous, #[])
  | _ => return (.anonymous, #[])

/-- A string literal, after unfolding definitions. -/
def strLit? (e : Expr) : MetaM (Option String) := do
  match (← whnfD e) with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- Run a tactic on `g`; true, with the goals it leaves, if it succeeded
without errors, else the state is restored. -/
def tryTac (g : MVarId) (tac : TSyntax `tactic) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  let msgs := (← getThe Core.State).messages
  let errs₀ := (msgs.toList.filter (·.severity == .error)).length
  tryCatchRuntimeEx (do
      let gs ← Tactic.run g (Term.withoutErrToSorry (withoutRecover (evalTactic tac)))
      let errs := ((← getThe Core.State).messages.toList.filter (·.severity == .error)).length
      if errs == errs₀ then return some gs
      saved.restore
      modifyThe Core.State fun s => { s with messages := msgs }
      return none)
    fun _ => do
      saved.restore
      modifyThe Core.State fun s => { s with messages := msgs }
      return none

/-- Run an optional check: its result, or `dflt` with the state restored
if it fails in any way, a runtime error (the recursion depth, the
heartbeats) included. -/
def optional {α : Type} (dflt : α) (x : TacticM α) : TacticM α := do
  let saved ← saveState
  let msgs := (← getThe Core.State).messages
  tryCatchRuntimeEx x fun _ => do
    saved.restore
    modifyThe Core.State fun s => { s with messages := msgs }
    return dflt

/-- `e` with every subterm of an AST type (`Expr`, `ExprNode`, `QualType`,
`CType`) unfolded to its constructors, so that `simp` can run `pureVal`
on it. -/
def astCtors (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    let ty ← whnfR (← inferType t)
    let astTy := ty.isConstOf ``LeanCFrontend.Ast.Expr || ty.isConstOf ``LeanCFrontend.Ast.ExprNode ||
      ty.isConstOf ``LeanCFrontend.Ast.QualType || ty.isConstOf ``LeanCFrontend.Ast.CType
    if astTy then
      let fn := t.getAppFn
      if let .const n _ := fn then
        if (← getEnv).isConstructor n then return .continue
      let t' ← whnfD t
      if t' != t then return .visit t'
    return .continue)

/-- Whether `e` is a value the evaluators give: `condVal`, `pureVal`,
`cvalOf` or `valOf` of something. -/
def isValApp (e : Expr) : Bool :=
  e.isAppOf ``VerifiedCC.Logic.pureVal || e.isAppOf ``VerifiedCC.Logic.valOf ||
    e.isAppOf ``VerifiedCC.Logic.condVal || e.isAppOf ``VerifiedCC.Logic.cvalOf

/-- **The evaluation of `g`'s context** (module documentation): `g` with
the AST subterms of its target (if `target`), of `h` and of each value
equation of the context (`isValApp` on one side) unfolded to
constructors (`astCtors`, alike in all, so they still match), and the
simp set that evaluates with them: each value equation, either way
round, as a rewrite tried before unfolding (a `condVal` one also as
`cvalOf`, `cvalOf_eq`), then `condVal`, `pureVal`, `cvalOf` and `valOf`
unfolded, `condVal_eq_pureVal` where `condPure` is decided. So an
operand's value given by the context can serve inside a larger
condition. -/
def evalPrep (g : MVarId) (h : Option FVarId) (target : Bool) :
    TacticM (MVarId × Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let eqs ← g.withContext do
    let mut eqs := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || some d.fvarId == h then continue
      if let some (_, l, r) := (← instantiateMVars d.type).eq? then
        if isValApp l || isValApp r then eqs := eqs.push d.fvarId
    pure eqs
  let mut g := g
  for f in eqs ++ h.toArray do
    g ← g.withContext do g.replaceLocalDeclDefEq f (← astCtors (← instantiateMVars (← f.getType)))
  if target then
    g ← g.withContext do g.replaceTargetDefEq (← astCtors (← instantiateMVars (← g.getType)))
  let ls ← g.withContext do
    let mut ls : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) := #[]
    for f in eqs do
      let some (_, l, r) := (← instantiateMVars (← f.getType)).eq? | continue
      let pf ← if isValApp l then pure (mkFVar f) else mkEqSymm (mkFVar f)
      ls := ls.push (← `(Lean.Parser.Tactic.simpLemma| ↓ $(← Term.exprToSyntax pf):term))
      if l.isAppOf ``VerifiedCC.Logic.condVal || r.isAppOf ``VerifiedCC.Logic.condVal then
        if let some pc ← try some <$> mkAppM ``VerifiedCC.Logic.cvalOf_eq #[pf] catch _ => pure none then
          ls := ls.push (← `(Lean.Parser.Tactic.simpLemma| ↓ $(← Term.exprToSyntax pc):term))
    pure ls
  let base ← [``VerifiedCC.Logic.condVal, ``VerifiedCC.Logic.pureVal, ``VerifiedCC.Logic.cvalOf,
      ``VerifiedCC.Logic.valOf, ``VerifiedCC.Logic.condVal_eq_pureVal, ``VerifiedCC.Logic.condPure,
      ``VerifiedCC.Logic.opTruth_some,
      ``LeanCFrontend.Ast.Expr.ty, ``Option.getD_some, ``Option.getD_none, ``Option.map_some,
      ``Option.map_none, ``Option.isSome_some, ``Option.isSome_none, ``ne_eq, ``not_true_eq_false,
      ``Bool.and_true, ``Bool.true_and, ``Bool.and_self].mapM fun n =>
    `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let red ← [``Int.reduceEq, ``Int.reduceNe].mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)
  let ite ← `(Lean.Parser.Tactic.simpLemma| ↓ reduceIte)
  return (g, ls ++ base.toArray ++ red.toArray ++ #[ite])

/-- `False` from `h` by evaluation (`evalPrep`). Nothing is kept if not. -/
def evalRefutes (g : MVarId) (h : FVarId) : TacticM Bool := optional false do
  let saved ← saveState
  let (g, lemmas) ← evalPrep g (some h) false
  let hid := mkIdent (← g.withContext h.getUserName)
  if let some [] ← tryTac g (← `(tactic|
      (simp (config := { decide := true }) only [$lemmas,*] at $hid:ident;
        first | done | contradiction | omega))) then
    return true
  saved.restore
  return false

/-- The goal `g` by evaluation (`evalPrep`). Nothing is kept if not. -/
def evalCloses (g : MVarId) : TacticM Bool := optional false do
  let saved ← saveState
  let (g, lemmas) ← evalPrep g none true
  if let some [] ← tryTac g (← `(tactic| (simp (config := { decide := true }) only [$lemmas,*]; done))) then
    return true
  saved.restore
  return false

/-- The rewrites the context's observations give: for each `Observed m
m'` (`m'` not `m` itself), a condition's and a pure expression's value
in `m'` are those in `m` (`Observed.condVal_eq` and the like). -/
def observedLemmas (g : MVarId) : TacticM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := g.withContext do
  let mut ls := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``VerifiedCC.Logic.Observed 2 do continue
    if ← withNewMCtxDepth (isDefEq (ty.getArg! 0) (ty.getArg! 1)) then continue
    let t ← Term.exprToSyntax (mkFVar d.fvarId)
    for n in [``VerifiedCC.Logic.Observed.condVal_eq, ``VerifiedCC.Logic.Observed.cvalOf_eq,
        ``VerifiedCC.Logic.Observed.pureVal_eq, ``VerifiedCC.Logic.Observed.valOf_eq] do
      ls := ls.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident $t:term))
  return ls

/-- **The normal form of `g`'s context** (module documentation), in the
goal and every hypothesis: a condition value of an expression whose
condition value is its pure value is that (`condVal_eq_pureVal`,
`cvalOf_eq_valOf`; `condPure` decided), a pure value of one whose is not
is `none` (`pureVal_eq_none_of_condPure`, `valOf_eq_zero_of_condPure`),
and a value in a memory `m'` with `Observed m m'` is the value in `m`
(`observedLemmas`), repeatedly, so along a chain of observations and to
a common origin; `simp … at *`, so not in a hypothesis another one
depends on. `some g'`, the goal in that form (`g` if nothing
changes); `none` if that closes it. Optional (`optional`): `some g`,
with the state as before, if collecting the rewrites or rewriting fails
in any way. -/
def normalize (g : MVarId) : TacticM (Option MVarId) := optional (some g) do
  let obs ← observedLemmas g
  let tac ← `(tactic| simp (disch := decide) only [VerifiedCC.Logic.condVal_eq_pureVal,
    VerifiedCC.Logic.cvalOf_eq_valOf, VerifiedCC.Logic.pureVal_eq_none_of_condPure,
    VerifiedCC.Logic.valOf_eq_zero_of_condPure, $obs,*] at *)
  match ← tryTac g tac with
  | some [g'] => return some g'
  | some [] => return none
  | _ => return some g

/-- Try to discharge a side goal; return it if the discharger fails. The
discharger is tried on the goal as it is, then on its context's normal
form (`normalize`). -/
def discharge (cfg : Cfg) (g : MVarId) : TacticM (List MVarId) := do
  if ← g.isAssigned then return []
  let msgs := (← getThe Core.State).messages
  let errs₀ := (msgs.toList.filter (·.severity == .error)).length
  let attempt (g : MVarId) : TacticM Bool := do
    let saved ← saveState
    let ok ← optional false do
        let gs ← Tactic.run g (Term.withoutErrToSorry (withoutRecover (evalTactic cfg.disch)))
        let errs := ((← getThe Core.State).messages.toList.filter (·.severity == .error)).length
        pure (gs.isEmpty && errs == errs₀)
    if ok then return true
    saved.restore
    modifyThe Core.State fun s => { s with messages := msgs }
    evalCloses g
  let saved ← saveState
  if ← attempt g then return []
  saved.restore
  modifyThe Core.State fun s => { s with messages := msgs }
  match ← normalize g with
  | none => return []
  | some g' =>
    if g' != g then
      if ← attempt g' then return []
    saved.restore
    modifyThe Core.State fun s => { s with messages := msgs }
    return [g]

/-- Apply the rule `rule`; the goals it leaves whose type is an `Exec`
judgment, perhaps under hypotheses, are the main ones (in order), the
others side conditions (propositions) and data (the witnesses the side
conditions determine, such as a cell's block). -/
def applyRule (g : MVarId) (rule : Name) : MetaM (List MVarId × List MVarId × List MVarId) := do
  let gs ← g.apply (← mkConstWithFreshMVarLevels rule)
  let mut main := []
  let mut side := []
  let mut data := []
  for g' in gs do
    let ty ← instantiateMVars (← g'.getType)
    let isMain ← forallTelescopeReducing ty fun _ b => do
      let b ← whnfR b
      return b.isAppOf ``Exec
    if isMain then main := main ++ [g']
    else if ← isProp ty then side := side ++ [g']
    else data := data ++ [g']
  return (main, side, data)

/-- Argument `i`, if there is one. -/
def argN (args : Array Expr) (i : Nat) : Expr := args.getD i (.const .anonymous [])

/-- Whether the type `t` may be an integer type (`.int`, of any kind):
false only when it is known not to be. -/
def intDestShape (t : Expr) : MetaM Bool := do
  let (qh, qargs) ← headOf t
  unless qh == ``LeanCFrontend.Ast.QualType.mk do return true
  let (ch, _) ← headOf (argN qargs 0)
  return ch == .anonymous || ch == ``LeanCFrontend.Ast.CType.int

/-- Whether the type `t` may be one `intTy` accepts: false only when it is
known not to be (not an integer type, `_Bool`, or `volatile`). -/
def intTyShape (t : Expr) : MetaM Bool := do
  let (qh, qargs) ← headOf t
  unless qh == ``LeanCFrontend.Ast.QualType.mk do return true
  let (uh, uargs) ← headOf (argN qargs 1)
  if uh == ``LeanCFrontend.Ast.Quals.mk then
    let (vh, _) ← headOf (argN uargs 1)
    if vh == ``Bool.true then return false
  let (ch, cargs) ← headOf (argN qargs 0)
  if ch == .anonymous then return true
  unless ch == ``LeanCFrontend.Ast.CType.int do return false
  let (kh, _) ← headOf (argN cargs 0)
  return kh != ``LeanCFrontend.IntKind.bool

/-- The type of the AST expression `e`, if it is a constructor. -/
def exprTy? (e : Expr) : MetaM (Option Expr) := do
  let (h, args) ← headOf e
  return if h == ``LeanCFrontend.Ast.Expr.mk then some (argN args 1) else none

/-- Whether `e` may be an operand `pureVal` takes: `pureShape`, of a type
`intTy` may accept. -/
def operandShape (shape : Expr → MetaM Bool) (e : Expr) : MetaM Bool := do
  if let some t ← exprTy? e then
    unless ← intTyShape t do return false
  shape e

/-- Whether the type `t` may be one `ptrTy` accepts: false only when it is
known not to be (not a pointer type, or `volatile`). -/
def ptrTyShape (t : Expr) : MetaM Bool := do
  let (qh, qargs) ← headOf t
  unless qh == ``LeanCFrontend.Ast.QualType.mk do return true
  let (uh, uargs) ← headOf (argN qargs 1)
  if uh == ``LeanCFrontend.Ast.Quals.mk then
    let (vh, _) ← headOf (argN uargs 1)
    if vh == ``Bool.true then return false
  let (ch, _) ← headOf (argN qargs 0)
  return ch == .anonymous || ch == ``LeanCFrontend.Ast.CType.pointer

/-- Whether `e` may be a variable: `.var` as an lvalue, named by its own
name (a block, `refBlock`), of a type `tyShape` may accept. -/
def varShapeOf (tyShape : Expr → MetaM Bool) (e : Expr) : MetaM Bool := do
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (vh, vargs) ← headOf (argN args 0)
  unless vh == ``LeanCFrontend.Ast.ExprNode.var || vh == .anonymous do return false
  if vh == ``LeanCFrontend.Ast.ExprNode.var then
    -- A global named by another name of its symbol has no block (`refBlock`).
    let (rh, rargs) ← headOf (argN vargs 0)
    if rh == ``LeanCFrontend.Ast.VarRef.global then
      let (oh, _) ← headOf (argN rargs 1)
      if oh == ``Option.some then return false
  let (ch, _) ← headOf (argN args 2)
  unless ch == ``LeanCFrontend.Ast.ValueCat.lvalue || ch == .anonymous do return false
  tyShape (argN args 1)

/-- Whether `e` may be an integer variable: `.var` as an lvalue, of a
type `intTy` may accept. -/
def varShape (e : Expr) : MetaM Bool := varShapeOf intTyShape e

/-- Whether `e` may be a pointer variable `readPtr` reads: `.var` as an
lvalue, of a type `ptrTy` may accept. -/
def ptrVarShape (e : Expr) : MetaM Bool := varShapeOf ptrTyShape e

/-- Whether an array type may have no runtime bound (`runtimeArray`
false): each level's length fixed or incomplete, not a variable length,
as far as the type is a constructor. -/
partial def staticArrayShape (t : Expr) : MetaM Bool := do
  let (qh, qargs) ← headOf t
  unless qh == ``LeanCFrontend.Ast.QualType.mk do return true
  let (ch, cargs) ← headOf (argN qargs 0)
  unless ch == ``LeanCFrontend.Ast.CType.array do return true
  let (lh, _) ← headOf (argN cargs 1)
  unless lh == ``LeanCFrontend.Ast.ArrayLen.fixed || lh == ``LeanCFrontend.Ast.ArrayLen.incomplete ||
    lh == .anonymous do return false
  staticArrayShape (argN cargs 0)

/-- Whether `e` may be the operand of an array decay `ptrVal` evaluates
(`decayPtr`): a variable, as an lvalue, named by its own name (a block,
`refBlock`), of an array type with no runtime bound. -/
def decayShape (e : Expr) : MetaM Bool := do
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (vh, vargs) ← headOf (argN args 0)
  unless vh == ``LeanCFrontend.Ast.ExprNode.var || vh == .anonymous do return false
  if vh == ``LeanCFrontend.Ast.ExprNode.var then
    let (rh, rargs) ← headOf (argN vargs 0)
    if rh == ``LeanCFrontend.Ast.VarRef.global then
      let (oh, _) ← headOf (argN rargs 1)
      if oh == ``Option.some then return false
  let (ch, _) ← headOf (argN args 2)
  unless ch == ``LeanCFrontend.Ast.ValueCat.lvalue || ch == .anonymous do return false
  staticArrayShape (argN args 1)

/-- Whether `e` may be a pointer `ptrVal` evaluates: the read of a
pointer variable (`ptrVarShape`), the decay of a named array
(`decayShape`), or a pointer of that kind plus or minus an integer
(`ptrVal`'s cases); `pure` screens the index. -/
partial def ptrShape (pure : Expr → MetaM Bool) (e : Expr) : MetaM Bool := do
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (nh, nargs) ← headOf (argN args 0)
  match nh with
  | ``LeanCFrontend.Ast.ExprNode.conv =>
    let (kh, _) ← headOf (argN nargs 0)
    if kh == ``LeanCFrontend.Ast.ConvKind.lvalue then return ← ptrVarShape (argN nargs 1)
    if kh == .anonymous then return (← ptrVarShape (argN nargs 1)) || (← decayShape (argN nargs 1))
    unless kh == ``LeanCFrontend.Ast.ConvKind.arrayDecay do return false
    decayShape (argN nargs 1)
  | ``LeanCFrontend.Ast.ExprNode.ptrAdd => return (← ptrShape pure (argN nargs 0)) && (← pure (argN nargs 1))
  | .anonymous => return true
  | _ => return false

/-- Whether `e` may be the operand of a read `pureVal` evaluates: an
integer variable (`varShape`), or `*p` of an integer type for a pointer
`p` `ptrVal` may evaluate (`ptrShape`). -/
def readShape (pure : Expr → MetaM Bool) (e : Expr) : MetaM Bool := do
  if ← varShape e then return true
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (nh, nargs) ← headOf (argN args 0)
  unless nh == ``LeanCFrontend.Ast.ExprNode.deref do return false
  let (ch, _) ← headOf (argN args 2)
  unless ch == ``LeanCFrontend.Ast.ValueCat.lvalue || ch == .anonymous do return false
  return (← intTyShape (argN args 1)) && (← ptrShape pure (argN nargs 0))

/-- Whether `e` may be an expression `pureVal` evaluates: false only when
its shape is known to be outside `pureVal` (a node it has no case for),
true when it is unknown (a variable, say), so that the rule is tried and
its side condition left to the caller. -/
partial def pureShape (e : Expr) : MetaM Bool := do
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (nh, nargs) ← headOf (argN args 0)
  match nh with
  | ``LeanCFrontend.Ast.ExprNode.intConst => return true
  | ``LeanCFrontend.Ast.ExprNode.conv =>
    let (kh, _) ← headOf (argN nargs 0)
    if kh == ``LeanCFrontend.Ast.ConvKind.lvalue then return ← readShape pureShape (argN nargs 1)
    if kh == ``LeanCFrontend.Ast.ConvKind.intPromotion || kh == ``LeanCFrontend.Ast.ConvKind.usualArith ||
        kh == ``LeanCFrontend.Ast.ConvKind.defaultArgPromotion || kh == ``LeanCFrontend.Ast.ConvKind.assign ||
        kh == ``LeanCFrontend.Ast.ConvKind.cast then
      return (← intDestShape (argN args 1)) && (← operandShape pureShape (argN nargs 1))
    -- An unknown kind: an lvalue read or a value conversion.
    if kh == .anonymous then
      return (← readShape pureShape (argN nargs 1)) ||
        ((← intDestShape (argN args 1)) && (← operandShape pureShape (argN nargs 1)))
    return false
  | ``LeanCFrontend.Ast.ExprNode.arith =>
    return (← operandShape pureShape (argN nargs 2)) && (← operandShape pureShape (argN nargs 3))
  | ``LeanCFrontend.Ast.ExprNode.cmp =>
    -- A pointer comparison is a condition (`condShape`), not pure.
    let (kh, _) ← headOf (argN nargs 1)
    if kh == ``LeanCFrontend.Ast.CmpKind.pointer then return false
    return (← operandShape pureShape (argN nargs 2)) && (← operandShape pureShape (argN nargs 3))
  | ``LeanCFrontend.Ast.ExprNode.unary =>
    -- An integer kind (`arithIntOf`): `-x` on a floating `x` is not pure.
    let (kh, _) ← headOf (argN nargs 1)
    unless kh == ``LeanCFrontend.Ast.ArithKind.signed || kh == ``LeanCFrontend.Ast.ArithKind.unsigned ||
      kh == .anonymous do return false
    operandShape pureShape (argN nargs 2)
  | ``LeanCFrontend.Ast.ExprNode.logNot => operandShape pureShape (argN nargs 0)
  | ``LeanCFrontend.Ast.ExprNode.ptrDiff =>
    return (← ptrShape pureShape (argN nargs 0)) && (← ptrShape pureShape (argN nargs 1))
  | .anonymous => return true
  | _ => return false

/-- Whether `e` may be a pointer operand of `!`, `&&` or `||` whose
truth `opTruth` takes: a pointer `ptrShape` admits, `&x`, a pointer
conversion or cast (`(void *)q`, `(char *)p`), or the read of a member
(`p->next`). The side condition (`ptrVal`) decides each. -/
def ptrOperandShape (e : Expr) : MetaM Bool := do
  if ← ptrShape (fun _ => pure true) e then return true
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (nh, nargs) ← headOf (argN args 0)
  if nh == ``LeanCFrontend.Ast.ExprNode.addrOf then return true
  unless nh == ``LeanCFrontend.Ast.ExprNode.conv do return false
  let (kh, _) ← headOf (argN nargs 0)
  if kh == ``LeanCFrontend.Ast.ConvKind.pointerToPointer || kh == ``LeanCFrontend.Ast.ConvKind.cast then
    return true
  unless kh == ``LeanCFrontend.Ast.ConvKind.lvalue || kh == .anonymous do return false
  let (lh, largs) ← headOf (argN nargs 1)
  unless lh == ``LeanCFrontend.Ast.Expr.mk do return true
  let (mh, _) ← headOf (argN largs 0)
  return mh == ``LeanCFrontend.Ast.ExprNode.member || mh == .anonymous

/-- Whether `e` may be a condition `condVal` evaluates: a pointer
comparison of two operands `ptrVal` may evaluate, `!` of a condition or
a pointer (`ptrOperandShape`), `&&` or `||` whose left operand is a
condition or a pointer, or a pure expression (`pureShape`). The right
operand of `&&` or `||` is not screened: it may be skipped (C17
6.5.13p4, 6.5.14p4), as in `p != q && p++`, and whether it is needed is
the side condition's (`condVal`). -/
partial def condShape (e : Expr) : MetaM Bool := do
  let (h, args) ← headOf e
  unless h == ``LeanCFrontend.Ast.Expr.mk do return true
  let (nh, nargs) ← headOf (argN args 0)
  match nh with
  | ``LeanCFrontend.Ast.ExprNode.cmp =>
    let (kh, _) ← headOf (argN nargs 1)
    unless kh == ``LeanCFrontend.Ast.CmpKind.pointer do return ← pureShape e
    -- Not `<` and the like: `condVal` of those is `none` by evaluation,
    -- which the side condition's check finds (`decidedFalse`).
    return (← ptrShape pureShape (argN nargs 2)) && (← ptrShape pureShape (argN nargs 3))
  | ``LeanCFrontend.Ast.ExprNode.logNot =>
    return (← condShape (argN nargs 0)) || (← ptrOperandShape (argN nargs 0))
  | ``LeanCFrontend.Ast.ExprNode.logAnd | ``LeanCFrontend.Ast.ExprNode.logOr =>
    return (← condShape (argN nargs 0)) || (← ptrOperandShape (argN nargs 0))
  | _ => pureShape e

/-- `rule` if the expression `e` may be pure (`pureShape`). -/
def ifPure (e : Expr) (rule : Name) : MetaM (Option Name) := do
  return if ← pureShape e then some rule else none

/-- `rule` if the expression `e` may be pure (`pureShape`), else `cond`
if it may be a condition (`condShape`). -/
def ifCond (e : Expr) (rule cond : Name) : MetaM (Option Name) := do
  if ← pureShape e then return some rule
  return if ← condShape e then some cond else none

/-- The rule for an expression statement or a `for` step `e`
(`stmtRule`/`forRule`): an assignment of a pure value, `++`/`--`, or a
compound assignment of a pure value. -/
def exprRule (e : Expr) (asg incDec compound : Name) : MetaM (Option Name) := do
  let (eh, eargs) ← headOf e
  unless eh == ``LeanCFrontend.Ast.Expr.mk do return none
  let (nh, nargs) ← headOf (argN eargs 0)
  if nh == ``LeanCFrontend.Ast.ExprNode.assign then
    unless ← varShape (argN nargs 0) do return none
    return ← ifPure (argN nargs 1) asg
  if nh == ``LeanCFrontend.Ast.ExprNode.incDec then
    unless ← varShape (argN nargs 2) do return none
    return some incDec
  if nh == ``LeanCFrontend.Ast.ExprNode.compoundAssign then
    unless ← varShape (argN nargs 2) do return none
    return ← ifPure (argN nargs 3) compound
  return none

/-- The rule for a state, if `c_exec` has one: the statement's head and
then its continuation's. -/
def ruleFor (s : Expr) : MetaM (Option Name) := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, args) ← headOf (argN sargs 0)
  match h with
  | ``LeanCFrontend.Ast.Stmt.null =>
    let (kh, kargs) ← headOf (argN sargs 1)
    match kh with
    | ``VerifiedCC.C.Cont.seq =>
      let (lh, _) ← headOf (argN kargs 0)
      if lh == ``List.cons then return some ``exec_nullSeq
      if lh == ``List.nil then return some ``exec_nullSeqEnd
      return none
    | ``VerifiedCC.C.Cont.endBlock => return some ``exec_nullEnd
    | ``VerifiedCC.C.Cont.loopWhile => return some ``exec_nullWhile
    | ``VerifiedCC.C.Cont.loopFor =>
      let (sh', sargs') ← headOf (argN kargs 1)
      if sh' == ``Option.none then return some ``exec_nullFor
      unless sh' == ``Option.some do return none
      exprRule (argN sargs' 1) ``exec_nullForAssign_auto ``exec_nullForIncDec_auto ``exec_nullForCompound_auto
    | _ => return none
  | ``LeanCFrontend.Ast.Stmt.label => return some ``exec_label
  | ``LeanCFrontend.Ast.Stmt.block =>
    let (ah, aargs) ← headOf (argN args 0)
    if ah == ``Array.mk then
      let (lh, _) ← headOf (argN aargs 1)
      if lh == ``List.nil then return some ``exec_block_nil
    return some ``exec_block
  | ``LeanCFrontend.Ast.Stmt.expr => exprRule (argN args 0) ``exec_assignStmt_auto ``exec_incDecStmt_auto ``exec_compoundStmt_auto
  | ``LeanCFrontend.Ast.Stmt.init =>
    let (ah, aargs) ← headOf (argN args 1)
    unless ah == ``Array.mk do return none
    let (lh, largs) ← headOf (argN aargs 1)
    if lh == ``List.nil then return some ``exec_initNone
    unless lh == ``List.cons do return none
    let (rh, _) ← headOf (argN largs 2)
    unless rh == ``List.nil do return none
    let (ih, iargs) ← headOf (argN largs 1)
    unless ih == ``LeanCFrontend.Ast.InitStep.store do return none
    ifPure (argN iargs 1) ``exec_init_auto
  | ``LeanCFrontend.Ast.Stmt.while => ifCond (argN args 0) ``exec_while_auto ``exec_whileC_auto
  | ``LeanCFrontend.Ast.Stmt.for =>
    let (ch, cargs) ← headOf (argN args 0)
    if ch == ``Option.none then return some ``exec_forNone
    unless ch == ``Option.some do return none
    ifCond (argN cargs 1) ``exec_for_auto ``exec_forC_auto
  | ``LeanCFrontend.Ast.Stmt.ite => ifCond (argN args 0) ``exec_ite_auto ``exec_iteC_auto
  | ``LeanCFrontend.Ast.Stmt.ret =>
    let (oh, oargs) ← headOf (argN args 0)
    unless oh == ``Option.some do return none
    ifCond (argN oargs 1) ``exec_ret_auto ``exec_retC_auto
  | _ => return none

/-- The rules that split on a condition: their main goals have the
branch hypothesis that `names` names. -/
def branchRules : List Name :=
  [``exec_while_auto, ``exec_for_auto, ``exec_ite_auto, ``exec_whileC_auto, ``exec_forC_auto, ``exec_iteC_auto]

/-- The branch rules on a condition (`condVal`): each branch is first in
an observed memory (`Observed`), its two binders inaccessible (under
the default `tactic.hygienic`). -/
def condRules : List Name := [``exec_whileC_auto, ``exec_forC_auto, ``exec_iteC_auto]

/-- The label of a labelled `while`, if the state is one. -/
def loopLabel? (s : Expr) : MetaM (Option String) := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, args) ← headOf (argN sargs 0)
  unless h == ``LeanCFrontend.Ast.Stmt.label do return none
  let (bh, _) ← headOf (argN args 1)
  unless bh == ``LeanCFrontend.Ast.Stmt.while do return none
  strLit? (argN args 0)

/-- The statement and continuation of a `while`'s or a `for`'s test. -/
def loopHead? (s : Expr) : MetaM (Option (Expr × Expr)) := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return none
  let (h, _) ← headOf (argN sargs 0)
  unless h == ``LeanCFrontend.Ast.Stmt.while || h == ``LeanCFrontend.Ast.Stmt.for do return none
  return some (argN sargs 0, argN sargs 1)

/-- The state is a `for`'s test. -/
def isFor (s : Expr) : MetaM Bool := do
  let (sh, sargs) ← headOf s
  unless sh == ``VerifiedCC.C.State.stmt do return false
  let (h, _) ← headOf (argN sargs 0)
  return h == ``LeanCFrontend.Ast.Stmt.for

/-- `a` and `b` are the same, without assigning metavariables. -/
def same (a b : Expr) : MetaM Bool :=
  withNewMCtxDepth (isDefEq a b)

/-- The goal's postcondition is a pass's (`exec_loopStmt`): `Q ∨ LoopBack
st k a stk …`, with the statement and continuation of the loop head
`head`. -/
def isBackEdge (g : MVarId) (s : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (st, k) ← loopHead? s | return false
  let .lam _ _ b _ := ty.getArg! 3 | return false
  unless b.isAppOfArity ``Or 2 do return false
  let r := b.getArg! 1
  unless r.isAppOfArity ``LoopBack 8 do return false
  let rs := r.getAppArgs
  unless rs[7]! == .bvar 0 do return false
  if rs[0:7].toArray.any (·.hasLooseBVars) then return false
  let (_, sargs) ← headOf s
  return (← same rs[0]! st) && (← same rs[1]! k) && (← same rs[2]! (argN sargs 2)) &&
    (← same rs[3]! (argN sargs 3))

/-- `False` from the branch hypothesis `h`, the condition's value, decided
the other way by the context of `g` (a goal `False`). -/
def refuteIn (g : MVarId) (h : FVarId) : TacticM Bool := g.withContext do
  -- Decided by an earlier branch's hypothesis.
  if let some [] ← tryTac g (← `(tactic| contradiction)) then return true
  -- Decided by reducing the hypothesis (`if (2 * 3 || n)`).
  let hid := mkIdent (← h.getUserName)
  if let some [] ← tryTac g (← `(tactic| exact absurd $hid (of_decide_eq_true rfl))) then return true
  -- Decided by evaluation with the context's values (`evalPrep`).
  evalRefutes g h

/-- Try to close a branch whose hypothesis `h`, the condition's value, is
decided the other way (`refuteIn`), in the context as it is or in its
normal form (`normalize`): true if it is closed, else nothing is kept. -/
def refute (g : MVarId) (h : FVarId) : TacticM Bool := optional false do
  let n ← g.withContext h.getUserName
  let saved ← saveState
  -- The context is refuted, whatever the goal: `False` in it, so that the
  -- goal itself is never closed by a hypothesis.
  let f ← g.withContext (mkFreshExprMVar (mkConst ``False))
  let ok ← do
    if ← refuteIn f.mvarId! h then pure true
    else match ← normalize f.mvarId! with
      | none => pure true
      | some f' =>
        if f' == f.mvarId! then pure false
        else match (← f'.withContext getLCtx).findFromUserName? n with
          | some d => refuteIn f' d.fvarId
          | none => pure false
  if ok then
    g.withContext do g.assign (← mkFalseElim (← g.getType) (← instantiateMVars f))
    return true
  saved.restore
  return false

/-- The side condition `g` is decided false: `¬ P` by `decide`, or by
`simp` with the context's hypotheses. -/
def decidedFalse (g : MVarId) : TacticM Bool := optional false <| g.withContext do
  let p ← instantiateMVars (← g.getType)
  unless p.hasExprMVar do
    let ng ← mkFreshExprMVar (mkNot p)
    if let some [] ← tryTac ng.mvarId! (← `(tactic| first | decide | exact of_decide_eq_true rfl |
        (simp (config := { decide := true }) [*]; done))) then
      return true
    -- By evaluation with the context's values (`evalPrep`).
    let ng ← mkFreshExprMVar (mkNot p)
    let (hp, ng') ← ng.mvarId!.intro `hp
    if ← evalRefutes ng' hp then return true
  -- With witnesses still unknown: `simp` with the context takes `P` to
  -- `False` whatever they are. Nothing is kept.
  let saved ← saveState
  let r ← tryTac g (← `(tactic| (simp (config := { decide := true }) [*]; guard_target =ₛ False)))
  saved.restore
  return r.isSome

/-- The side condition `g` is decided false in its context's normal form
(`normalize`): `condVal … m₀ c = none` known of the memory `m₀` an
observation `Observed m₀ m` starts from, say. Nothing is kept. -/
def decidedFalseNormal (g : MVarId) : TacticM Bool := optional false do
  let saved ← saveState
  let r ← do
    match ← normalize g with
    | some g' => if g' != g then decidedFalse g' else pure false
    | none => pure false
  saved.restore
  return r

/-- Run the goal forward. `stepped`: a rule has been applied to it.
`seen`: the loop heads met on the way, not cut, so that meeting one again
stops (an uncut loop is not unrolled forever). Returns the goals left:
main ones first, then side conditions. -/
partial def run (cfg : Cfg) (g : MVarId) (stepped : Bool) (names : List Name) (seen : List (Expr × Expr)) :
    TacticM (List MVarId × List MVarId × List Name) := g.withContext do
  let some s ← goalState? g | return ([g], [], names)
  -- Back at the cut loop's test in a pass: the return edge.
  if stepped && (← isBackEdge g s) then
    if let some gs ← tryTac g (← `(tactic| refine .done (.inr ⟨_, rfl, ?_, ?_⟩))) then
      return ([], gs, names)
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
  -- A loop head met again: stop.
  let mut seen := seen
  if let some (st, k) ← loopHead? s then
    for (st', k') in seen do
      if (← same st st') && (← same k k') then return ([g], [], names)
    seen := (st, k) :: seen
  let some rule ← ruleFor s | return ([g], [], names)
  let saved ← saveState
  let r ← try some <$> applyRule g rule catch _ => pure none
  let some (main, side, data) := r | do saved.restore; return ([g], [], names)
  let mut sideLeft := []
  for sg in side do
    sideLeft := sideLeft ++ (← discharge cfg sg)
  -- A side condition decided false (a `volatile` or aggregate declaration,
  -- say): the rule does not apply, and the goal is left as it was.
  for sg in sideLeft do
    if (← decidedFalse sg) || (← decidedFalseNormal sg) then
      saved.restore
      return ([g], [], names)
  for dg in data do
    unless ← dg.isAssigned do sideLeft := sideLeft ++ [dg]
  let mut mainLeft := []
  let mut names := names
  for mg in main do
    let ty ← instantiateMVars (← mg.getType)
    let mut mg := mg
    if ty.isForall then
      if branchRules.contains rule then
        -- An unnamed branch hypothesis is inaccessible, so that it cannot
        -- shadow a hypothesis of the caller's.
        let (n, rest) ← match names with
          | n :: rest => pure (n, rest)
          | [] => do pure (← mkFreshUserName `hc, [])
        names := rest
        if condRules.contains rule then
          let (_, mg₀) ← mg.introN 2
          mg := mg₀
        let (h, mg') ← mg.intro n
        -- A branch whose hypothesis `refute` refutes is closed; any other
        -- is kept.
        if ← refute mg' h then continue
        mg := mg'
      else
        let n ← forallTelescopeReducing ty fun xs _ => pure xs.size
        let (_, mg') ← mg.introN n
        mg := mg'
    let (m', s', ns) ← run cfg mg true names seen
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
    let g ← getMainGoal
    -- The invariant and the variant are elaborated here, in the caller's
    -- context, so that the names in them are the caller's and not those of
    -- binders `c_exec` introduces on the way.
    let loop ← match loop with
      | some (s, i, v) => g.withContext do
        let mem := mkConst ``VerifiedCC.C.Mem
        let iE ← Term.elabTermEnsuringType i (some (← mkArrow mem (mkSort Level.zero)))
        let vE ← Term.elabTermEnsuringType v (some (← mkArrow mem (mkConst ``Nat)))
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (some (s, ← Term.exprToSyntax (← instantiateMVars iE), ← Term.exprToSyntax (← instantiateMVars vE)))
      | none => pure none
    let cfg : CExec.Cfg := { loop, names, disch }
    let (main, side, _) ← CExec.run cfg g false names []
    replaceMainGoal (main ++ side)

end VerifiedCC.Logic
