/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call

/-!
# Expressions with calls, up to a stop

`exec_calls` with a stop: an expression evaluated by its steps and the
calls it makes (as `exec_calls`), until it is done or reaches a form
`S` (`exec_calls_stop`), such as a call ready to be made that is not
silent, a call of the environment's or one in the open semantics. As in
`exec_calls`, a call's premise may instead reach `Q` inside the callee,
so an execution may end at `Q` before the expression is done or `S`
holds; the steps up to either are silent. Its call premise is, as in
`step_calls`, a `CallStep` of the whole expression, not of the given
ready call.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- **`exec_calls` up to the stop `S`** (module documentation). -/
theorem exec_calls_stop {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} (P S : Mem → RExpr → Prop) (μ : RExpr → Nat) (hc : NotAsm c)
    (hdone : ∀ m r, P m r → r.done.isSome ∨ S m r → Exec L E log Q (.expr r c k a stk m))
    (hshape : ∀ m r, P m r → r.done = none → ¬ S m r →
      (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀) ∧ (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀) ∧
      ¬ ExprConflict r ∧
      (∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
        (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s))
    (hprog : ∀ m r, P m r → r.done = none → ¬ S m r → ∃ s, Step L E log (.expr r c k a stk m) none s)
    (hred : ∀ m r, P m r → r.done = none → ¬ S m r → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m r₀ →
      Red ⟨L, a⟩ r₀ m x m' → P m' r' ∧ μ r' < μ r)
    (hcall : ∀ m r, P m r → r.done = none → ¬ S m r → ∀ l s, CallStep L E log r c k a stk m l s →
      l = none ∧ Exec L E log (fun s' => Q s' ∨ ∃ m' r', s' = .expr r' c k a stk m' ∧ P m' r' ∧ μ r' < μ r) s) :
    ∀ m r, P m r → Exec L E log Q (.expr r c k a stk m) := by
  intro m r
  induction hμ : μ r using Nat.strongRecOn generalizing m r with
  | _ n ih =>
    intro hP
    by_cases hS : S m r
    · exact hdone m r hP (.inr hS)
    cases hd : r.done with
    | some fp => exact hdone m r hP (.inl (by simp [hd]))
    | none =>
      obtain ⟨hp, hpr, hnc, hcs⟩ := hshape m r hP hd hS
      have hcls := fun {l s} (hs : Step L E log (.expr r c k a stk m) l s) => step_calls hp hpr hnc hd hc hcs hs
      refine .step (hprog m r hP hd hS) (fun l s hs => ?_) fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exact (hcall m r hP hd hS l s hcs').1
      · rcases hcls hs with ⟨-, r₀, x, r', m', hpl, hi, hr, rfl⟩ | hcs'
        · obtain ⟨hP', hlt⟩ := hred m r hP hd hS r₀ x r' m' hpl hi hr
          exact ih _ (hμ ▸ hlt) m' r' rfl hP'
        · refine (hcall m r hP hd hS none s hcs').2.bind fun s' hs' => ?_
          rcases hs' with hq | ⟨m', r', rfl, hP', hlt⟩
          · exact .done hq
          · exact ih _ (hμ ▸ hlt) m' r' rfl hP'

end VerifiedCC.Logic
