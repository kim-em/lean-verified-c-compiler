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
of root `VerifiedCCLogic`. The closure is read from the compiled
modules' headers (`readModuleData`), so it is transitive and independent
of how the import lines are spelled, and modules whose declarations
could not share one environment (two executables' `main`) are checked
together.

Usage: `lake env lean --run scripts/LogicImports.lean MODULE...`
-/

open Lean

/-- The import closure of `roots`, from the `.olean` headers. -/
unsafe def closure (roots : Array Name) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut todo := roots.toList
  while true do
    match todo with
    | [] => break
    | m :: rest =>
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      order := order.push m
      let file ← findOLean m
      unless ← file.pathExists do throw <| IO.userError s!"no compiled module {m} ({file})"
      let (data, _) ← readModuleData file
      todo := data.imports.toList.map (·.module) ++ todo
  return order

unsafe def main (mods : List String) : IO UInt32 := do
  if mods.isEmpty then IO.eprintln "usage: LogicImports MODULE..."; return 2
  initSearchPath (← findSysroot)
  let all ← try closure (mods.toArray.map String.toName)
    catch e => IO.eprintln s!"logic-imports: {e}"; return 2
  let bad := all.filter (·.getRoot == `VerifiedCCLogic)
  if bad.isEmpty then
    IO.println s!"logic-imports: the trusted modules ({mods.length}) do not import VerifiedCCLogic"
    return 0
  for m in bad do
    IO.eprintln s!"FAIL logic-imports: the trusted modules' import closure contains {m}, a module of the proof tools VerifiedCCLogic"
  return 1
