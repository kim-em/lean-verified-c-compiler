/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.StepCases
import VerifiedCC.Bridge.StepSlot
import VerifiedCC.Bridge.StepCall
import VerifiedCC.Bridge.StepTerm
import VerifiedCC.Bridge.StepWait
import VerifiedCC.Bridge.RetTyped
import VerifiedCC.Bridge.LiveOwner

/-!
# The memory bridge: `Bridge.correct`

The flat semantics of the units refines their block semantics
(`Bridge.Correct`, `Bridge/Correct.lean`), assembled from the step cases
(`Bridge/StepCases.lean`): the slot instructions and the other
instructions (`Bridge/StepSlot.lean`), calls (`Bridge/StepCall.lean`),
terminators (`Bridge/StepTerm.lean`, with `Bridge/RetTyped.lean`) and the
environment's steps (`Bridge/StepWait.lean`).

The premises besides `Correct`'s own are the open semantic gaps, each a
place where the flat semantics, as specified, has behaviours the block
semantics lacks (see their doc comments): `EnvAllocOwnedBad`,
`IdleAllowed` and `CallInNamesUnambiguous` (`Bridge/Inv.lean`). The facts
of the block semantics the step cases use are proved:
`RetTyped.retDstTyped`, `LiveOwner.liveNotEnv`. (A `ret none` of a
function with a result type, once a gap `RetNoneVoid`, is now matched:
the flat machine returns any bits there, as the source's `.void`.)

`Correct`'s own premise `FreshAllocs'` holds of linearised units
(`Linearise.freshAllocs`, `Proof/Linearise/Fresh.lean`); it is discharged
where the passes are composed.

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-- Distinct symbols, and no static function sharing its name with
another, give distinct names. -/
theorem funcNamesUnique_of {gs : List Cfg.Unit} (hs : FuncSymsUnique gs) (ha : CallInNamesUnambiguous gs) :
    FuncNamesUnique gs := by
  unfold FuncNamesUnique FuncSymsUnique at *
  have key : ∀ l : List (Nat × Func), l ⊆ funcsOf gs →
      (l.map fun p => symOfRef p.1 p.2.name).Nodup → (l.map fun p => p.2.name.name).Nodup := by
    intro l
    induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons x l ih =>
      intro hsub h
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h ⊢
      refine ⟨fun y hy he => h.1 y hy (ha y.1 y.2 x.1 x.2 (hsub (List.mem_cons_of_mem _ hy))
        (hsub List.mem_cons_self) he), ih (fun z hz => hsub (List.mem_cons_of_mem _ hz)) h.2⟩
  exact key _ (List.Subset.refl _) hs

/-- **The memory bridge**, given the open semantic gaps. -/
theorem correct {gs : List Cfg.Unit} {E : EnvSpec} (hgap : ∀ FL, EnvAllocOwnedBad gs FL)
    (hidle : IdleAllowed E) (hamb : CallInNamesUnambiguous gs) :
    Correct gs E :=
  correct_of_stepSim fun FL _ hwf hok hs hfresh =>
    stepSim_of_cases (waitSim hwf hok (funcNamesUnique_of hs hamb) (hgap FL) hidle LiveOwner.liveNotEnv) (slotSim hwf hok hfresh) opSim
      (callSim hwf hok) (TermStep.termSim hok (RetTyped.retDstTyped hok))

end VerifiedCC.Bridge
