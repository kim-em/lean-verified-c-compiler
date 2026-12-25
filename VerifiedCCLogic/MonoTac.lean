/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean.Elab.Tactic

/-!
# `mono_facts`

`mono_facts [f₁, …]` adds, for each equation hypothesis `hx` (its type
an `Eq` up to reducible unfolding) and each term `f` (the listed terms
and the local hypotheses whose type is an implication or a `∀` up to
reducible unfolding), the hypothesis `f … hx` when `hx` fits `f`'s last
premise (up to definitional equality), each other propositional premise
left open is filled by the first hypothesis of its type in context
order, with no backtracking, and the result has no metavariable, of
terms or of universes, left. It is a heuristic that adds facts and never
closes or changes the goal, so a missed application only leaves a goal
unproved. It saturates one round: what it adds is not itself fed
back. The proofs that a value a
pure expression has in one memory it has in another
(`vals_liveLE_all`) use it to turn each sub-expression's value in the
first memory into its value in the second.
-/

namespace VerifiedCC.Logic

open Lean Elab Tactic Meta in
elab "mono_facts" "[" ts:term,* "]" : tactic => withMainContext do
  let lctx ← getLCtx
  let hyps := lctx.foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d) #[]
  let mut srcs : Array (Option Syntax × Option Expr) := #[]
  for t in ts.getElems do srcs := srcs.push (some t.raw, none)
  for d in hyps do
    if (← whnfR (← instantiateMVars d.type)).isForall then srcs := srcs.push (none, some d.toExpr)
  for (stx, ex) in srcs do
    for hx in hyps do
      let hxT ← instantiateMVars hx.type
      unless (← whnfR hxT).isAppOfArity ``Eq 3 do continue
      let ok ← observing? do
        let f ← match stx, ex with
          | some t, _ => Term.withSynthesize (Term.elabTerm t none)
          | _, some e => pure e
          | _, _ => failure
        let (args, _, _) ← forallMetaTelescopeReducing (← inferType f)
        if args.isEmpty then failure
        let last := args[args.size - 1]!
        unless ← isDefEq (← inferType last) hxT do failure
        last.mvarId!.assign hx.toExpr
        -- Fill each other propositional premise left open with a hypothesis.
        for a in args do
          if ← a.mvarId!.isAssigned then continue
          let aT ← instantiateMVars (← inferType a)
          unless ← isProp aT do continue
          for d in hyps do
            if ← isDefEq aT d.type then
              a.mvarId!.assign d.toExpr
              break
        let pf ← instantiateMVars (mkAppN f args)
        if pf.hasMVar || (← inferType pf).hasMVar then failure
        pure pf
      if let some pf := ok then
        let g ← getMainGoal
        let g' ← g.assert `hm (← inferType pf) pf
        let (_, g'') ← g'.intro1P
        replaceMainGoal [g'']

end VerifiedCC.Logic
