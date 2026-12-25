/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Proof.Iface.Lower
import Lean.Elab.Command

/-!
# The shared pipeline imports no back end

Milestone 13, R0 (docs/design/AARCH64.md, section 7): the pipeline that
is parametric in the back end (`Compile/Pipeline.lean`) and the
lowering's interface facts (`Proof/Iface/Lower.lean`) import no back
end and no target instance, directly or not. This module imports only
those two (and Lean's elaborator, for the check), so its environment's
modules are exactly their import closure, and the check below fails the
build if a module of a back end or a target instance (`Backend.X64`,
`VerifiedCCSpec.Target.X64`, the asm library's `X86Asm`, Kraken's
`Kraken.X64`) is among them.
-/

namespace VerifiedCC.Compile.NeutralTests

open Lean Elab Command

/-- The module prefixes the shared modules must not reach. -/
def banned : List Name :=
  [`VerifiedCC.Backend.X64, `VerifiedCCSpec.Target.X64, `X86Asm, `Kraken.X64]

/-- The modules of `mods` under a banned prefix. -/
def bannedIn (mods : Array Name) : Array Name :=
  mods.filter fun m => banned.any (·.isPrefixOf m)

-- The check can fail: a banned module is found.
#guard bannedIn #[`VerifiedCC.Compile.Lower, `VerifiedCC.Backend.X64.Select, `Kraken.X64.Semantics] ==
  #[`VerifiedCC.Backend.X64.Select, `Kraken.X64.Semantics]
#guard bannedIn #[`VerifiedCC.Backend.Target, `VerifiedCCSpec.Target.Lift, `Kraken.OmniSemantics] == #[]

-- The check itself, over this module's import closure.
run_cmd do
  let bad := bannedIn (← getEnv).header.moduleNames
  unless bad.isEmpty do
    throwError m!"Compile/Pipeline.lean or Proof/Iface/Lower.lean reaches a back end or target instance: {bad.toList}"

end VerifiedCC.Compile.NeutralTests
