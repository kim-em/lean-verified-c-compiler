/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
Nothing trusted imports the proof tools `VerifiedCCLogic` (#241;
docs/TRUST.md): the import closure of the modules named on the command
line (`scripts/logic-imports.sh` names every module of the
specification, the compiler, `Main` and the driver) contains no module
of root `VerifiedCCLogic`. The closure is the elaborated environment's,
so the check is transitive and independent of how the import lines are
spelled.

Usage: `lake env lean --run scripts/LogicImports.lean MODULE...`
-/

open Lean

unsafe def main (mods : List String) : IO UInt32 := do
  if mods.isEmpty then IO.eprintln "usage: LogicImports MODULE..."; return 2
  initSearchPath (← findSysroot)
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let bad := env.header.moduleNames.filter (·.getRoot == `VerifiedCCLogic)
  if bad.isEmpty then
    IO.println s!"logic-imports: the trusted modules ({mods.length}) do not import VerifiedCCLogic"
    return 0
  for m in bad do
    IO.eprintln s!"FAIL logic-imports: the trusted modules' import closure contains {m}, a module of the proof tools VerifiedCCLogic"
  return 1
