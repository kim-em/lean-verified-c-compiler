/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackFrontier

/-!
# The hardening guarantees, proved (milestone 11)

The statements are in `VerifiedCCSpec/Hardening.lean`;
`scripts/main-proved.txt` lists the theorems with them.
-/

namespace VerifiedCC.Main

/-- **The stack-frontier guarantee** (S1b2): `Proof/Emit/StackFrontier.lean`,
from S1a's `compileObj_stackProbed`. -/
theorem compile_stackFrontier : StackFrontierStatement Compile.compileObj :=
  Proof.Emit.StackFrontier.compileObj_stackFrontier

end VerifiedCC.Main
