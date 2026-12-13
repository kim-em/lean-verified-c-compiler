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

The premise besides `Correct`'s own is the one open semantic gap, a
place where the flat semantics, as specified, has behaviours the block
semantics lacks: `EnvAllocOwnedBad` (`Bridge/Inv.lean`). The facts of the
block semantics the step cases use are proved: `RetTyped.retDstTyped`,
`LiveOwner.liveNotEnv`. Two former gaps are closed by the block
semantics: a divergence the contract forbids is the environment's
violation (`Step.envIdleBad`, once `IdleAllowed`), and the environment
calls in at an address, which the layout gives one function
(`CallInTarget`, `findByAddr`; once `CallInNamesUnambiguous`). (A
`ret none` of a function with a result type, once `RetNoneVoid`, is
matched: the flat machine returns any bits there, as the source's
`.void`.)

`Correct`'s own premise `FreshAllocs'` holds of linearised units
(`Linearise.freshAllocs`, `Proof/Linearise/Fresh.lean`); it is discharged
where the passes are composed.

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-- **The memory bridge**, given the open semantic gap. -/
theorem correct {gs : List Cfg.Unit} {E : EnvSpec} (hgap : ∀ FL, EnvAllocOwnedBad gs FL) :
    Correct gs E :=
  correct_of_stepSim fun FL _ hwf hok hs hfresh =>
    stepSim_of_cases (waitSim hwf hok hs (hgap FL) LiveOwner.liveNotEnv) (slotSim hwf hok hfresh) opSim
      (callSim hwf hok) (TermStep.termSim hok (RetTyped.retDstTyped hok))

end VerifiedCC.Bridge
