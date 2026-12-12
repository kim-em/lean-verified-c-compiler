/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
`#print axioms` check for the main theorems (PLAN.md, *Proofs*): each named
theorem must exist and depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`.

Usage: `lake env lean --run scripts/CheckAxioms.lean MODULE NAME...`.
-/

open Lean

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main (args : List String) : IO UInt32 := do
  let mod :: names := args | IO.eprintln "usage: CheckAxioms MODULE NAME..."; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {} (loadExts := true)
  let mut ok := true
  for s in names do
    let n := s.toName
    unless env.contains n do
      IO.eprintln s!"check-axioms: {n} not found in {mod}"; ok := false; continue
    unless env.find? n matches some (.thmInfo _) do
      IO.eprintln s!"check-axioms: {n} is not a theorem"; ok := false; continue
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "<check-axioms>", fileMap := default } { env }
    IO.println s!"'{n}' depends on axioms: {axs.toList}"
    for a in axs do
      unless standardAxioms.contains a do
        IO.eprintln s!"check-axioms: {n} depends on non-standard axiom {a}"; ok := false
  return if ok then 0 else 1
