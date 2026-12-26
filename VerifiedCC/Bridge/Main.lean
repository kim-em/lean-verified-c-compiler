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

There is no premise besides `Correct`'s own. The former gap
`EnvAllocOwnedBad` (an environment allocation over the units' memory,
which the flat machine rejects and the C semantics, knowing no layout
and no stack, allowed) is closed by the block semantics: an allocation
meeting the image's area (`EnvSpec.imageArea`) is a contract violation
(`Mem.EnvBadOps.allocBad`), and `Correct` asks the area to cover the
layout's memory of the units and their symbols (`ImageAreaOK`). The
facts of the block semantics the step cases use are proved: `RetTyped.retDstTyped`,
`LiveOwner.liveNotEnv`. Two former gaps are closed by the block
semantics: the environment computes silently whatever the contract
says (`Step.envIdle`; once `IdleAllowed`), and the environment
calls in at an address, which the layout gives one function
(`CallInTarget`, `findByAddr`; once `CallInNamesUnambiguous`). (A
`ret none` of a function with a result type, once `RetNoneVoid`, is
matched: the flat machine returns any bits there, as the source's
`.void`.)

`Correct`'s own premise `FreshAllocs'` is discharged where the passes
are composed, for the units after the passes (`middles`), from the slot
discipline: `freshAllocs_of_slotDisc` (`Proof/Opt/Slots.lean`) from
`Pre.slots` (`Main/Compose.lean`). (`Linearise.freshAllocs`,
`Proof/Linearise/Fresh.lean`, is the earlier route, for linearised units.)

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg Sem

/-- **The memory bridge.** -/
theorem correct {gs : List Cfg.Unit} {E : EnvSpec} : Correct gs E :=
  correct_of_stepSim fun _ _ hwf hab hA hok hs hfresh =>
    stepSim_of_cases (waitSim hwf hab hok hs hA LiveOwner.liveNotEnv) (slotSim hwf hab hok hfresh) (dynSim hok)
      (opSim hwf hok) (callSim hwf hab hok) (TermStep.termSim hwf.stackLo.2 hok (RetTyped.retDstTyped hok))

end VerifiedCC.Bridge
