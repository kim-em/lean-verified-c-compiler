/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import VerifiedCCSpec.C.CallSpec

/-!
# Tactics of `VerifiedCC.C.SemTestsCallSpec`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too. `cases_heads`
cases on hypotheses by their heads; `step_inv` inverts one step of `Step` with it, over
the lemmas below.
-/

namespace VerifiedCC.C.SemTestsCallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem

open Lean Meta Elab Tactic in
/-- Case on every hypothesis whose type is an application of one of `names`, recursively (up to `fuel` rounds per goal);
a hypothesis that cannot be split is left as it is. -/
partial def casesHeadsCore (names : Array Name) (fuel : Nat) (g : MVarId) : MetaM (List MVarId) := do
  if fuel = 0 then return [g]
  let fvs ← g.withContext do
      let lctx ← getLCtx
      let mut found : Array FVarId := #[]
      for d in lctx do
        if d.isImplementationDetail then continue
        let ty ← whnfR (← instantiateMVars d.type)
        if let .const n _ := ty.getAppFn then
          if names.contains n then
            found := found.push d.fvarId
      return found
  -- the first matching hypothesis that can be split; a failed split is
  -- undone (`observing?` restores the state, so `g` stays open)
  for fv in fvs do
    if let some subs ← observing? (g.cases fv) then
      let mut out := []
      for s in subs do
        out := out ++ (← casesHeadsCore names (fuel - 1) s.mvarId)
      return out
  return [g]

open Lean Meta Elab Tactic in
elab "cases_heads" "[" ns:ident,* "]" : tactic => do
  let names ← ns.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let gs ← getGoals
  let mut out := []
  for g in gs do
    out := out ++ (← casesHeadsCore names 8 g)
  setGoals out

theorem plug_src {x r r' e'} : Plug (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRet_src {x r r' e'} : PlugRet (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRed_src {x r r' e'} : PlugRed (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  unfold PlugRed; split
  · exact plugRet_src
  · exact plug_src


macro "step_inv" : tactic => `(tactic| (
  all_goals try unfold ExprConflict at *
  all_goals try simp only [plugRed_src, plugRet_src, plug_src] at *
  all_goals cases_heads [Plug2, Exists, And, Eq]
  all_goals cases_heads [Plug, Red, RedUB, VolStep, AtomicStep, AtomicVolStep, VolRMW, VolRMWRedex, AtomicRedex, VolRedex, AtomicUBSome, CallStep]))

end VerifiedCC.C.SemTestsCallSpec
