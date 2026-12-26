/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
# The attributes of the verification-condition generator

* `@[c_expr]`: an expression rule, the value of a whole expression shape
  in one step, tried before the other lemmas within each transparency
  pass; the first that matches is taken, its side conditions left as
  goals. In the given-value retry a complete match whose value does not
  check gives way to the next candidate; a match that leaves side
  conditions ends the retry, which `c_val` then rejects (the retry must
  leave no goal): the goals that reach the caller are those of the
  direct match (the instance pass, or the full pass after the retry),
  or `c_val` fails.
* `@[c_val]`: a lemma `c_val` tries on a goal `f .. = v` whose `v` it
  computes (`f` one of `pureVal`, `ptrVal`, `locVal` (no rule built in),
  `intArith`, `intUnary`, `convInt`, `wrapInt`), or on a predicate
  `CS X m z r`. Before any lemma, `c_val` tries a hypothesis.
  `c_val` prefers a lemma whose side conditions it discharges; failing
  that, the first that applies, its side conditions left as goals.
* `@[c_val_low]`: such a lemma tried after the `@[c_val]` ones in each
  pass (matching at instance transparency, then, for arithmetic, at
  default): a general form (`(x + y) % 2 ^ w` for an unsigned sum) with
  few or no side conditions.
* `@[c_stmt]`: a statement rule `c_vcg` tries.
* `@[c_cont]`: on a predicate constant (`Exec` is built in): a goal with
  this head, under hypotheses, is a continuation `c_vcg` steps into.
* `@[c_enter_rule]`: a rule `c_enter` tries at a loop's head (`exec_while`,
  `exec_for`, `exec_forNone`).
* `@[c_loop_rule]`: a loop-cut rule `c_loop I μ a₀` tries, applied as
  `r I μ ?pass a₀ _ _ ?start` (`vcg_loop`'s shape).
* `@[c_bound]`: a bound `f a .. ≤ c` or `< c`, its arguments determined
  by `f a ..`, that `c_arith` adds for each such application in the goal
  with no variable bound inside the goal.
* `c_norm`: the simp set that normalises the values `c_val` computes and
  the target's widths.
-/

/-- Expression rules of `c_val`: the value of a whole expression shape
(a macro's expansion, say) in one step, tried before the `@[c_val]`
lemmas of each transparency pass (which would take the expression apart). -/
register_label_attr c_expr

/-- Value lemmas of `c_val`, tried after the `@[c_expr]` rules. -/
register_label_attr c_val

/-- Value lemmas of `c_val`, tried after every `@[c_val]` one within each
matching pass (instance transparency, then, for arithmetic goals only,
default). -/
register_label_attr c_val_low

/-- Statement rules of `c_vcg`. -/
register_label_attr c_stmt

/-- Heads of continuation goals, besides `Exec`. -/
register_label_attr c_cont

/-- Rules of `c_enter`. -/
register_label_attr c_enter_rule

/-- Loop-cut rules of `c_loop`. -/
register_label_attr c_loop_rule

/-- Bounds `f a .. ≤ c` (or `<`) `c_arith` adds for each `f a ..` of the
goal, for `omega`. -/
register_label_attr c_bound

/-- The simp set that normalises values and target facts. -/
register_simp_attr c_norm

namespace VerifiedCC.Logic.VCG
open Lean Meta Elab Tactic

/-- `c_each_hyp (T) => tac`: `tac` with each hypothesis of a type
matching `T` in turn, the newest first, copied to be the newest (so that
`‹T›` in `tac` names it), until `tac` succeeds. -/
syntax (name := cEachHyp) "c_each_hyp " "(" term ")" " => " tacticSeq : tactic

@[tactic cEachHyp] def evalCEachHyp : Tactic := fun stx => withMainContext do
  let pat := stx[2]
  let tac := stx[5]
  let mut cands := #[]
  let s₀ ← saveState
  let p ← try some <$> Tactic.elabTerm pat none (mayPostpone := true) catch _ => pure none
  if let some p := p then
    let p ← instantiateMVars p
    -- Only hypotheses of the pattern's head (or, for a `∀`, any `∀`) are
    -- unified with it.
    let hd := p.getAppFn.constName?
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if hd.isSome && t.getAppFn.constName? != hd then continue
      if hd.isNone && p.isForall != t.isForall then continue
      let s ← saveState
      let fits ← try isDefEq p t catch _ => pure false
      s.restore
      if fits then cands := cands.push d.fvarId
  s₀.restore
  for h in cands.reverse do
    let s ← saveState
    try
      let g ← getMainGoal
      let (_, g') ← (← g.assert `_hsel (← h.getType) (mkFVar h)).intro1P
      replaceMainGoal [g']
      withMainContext (withoutRecover (evalTactic tac))
      return
    catch _ => s.restore
  throwError "c_each_hyp: no hypothesis applies"

/-- A hypothesis as written or reversed (`Eq.symm`, `Ne.symm`), at
reducible transparency. -/
macro "c_assum" : tactic => `(tactic| first
  | with_reducible assumption
  | (apply Eq.symm; with_reducible assumption)
  | (apply Ne.symm; with_reducible assumption))

end VerifiedCC.Logic.VCG
