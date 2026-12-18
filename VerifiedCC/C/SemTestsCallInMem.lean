/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env

/-!
# A test helper: the memories a call in's target and shape checks read (issue #487)

Definitions only, so the tests that use it import no proof.
-/

namespace VerifiedCC.C

/-- `m`, or a memory after the operations `ops` from `m`: for test
premises that quantify over the memories in which `EnvViolation` judges
`CallInTarget` and `CallInShape`, and the call-in steps `CallInTarget`.
`m` itself is also the memory `EnvRespOK` reads for `Step.envPlaceUB`,
when the operations have no result. -/
abbrev CallInMem (A : Nat → Prop) (m : Mem) (ops : List EnvOp) (m' : Mem) : Prop :=
  m' = m ∨ Mem.EnvOps A m ops m'

end VerifiedCC.C
