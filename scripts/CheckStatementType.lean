/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
Statement-type check for the proved main theorems
(scripts/main-proved.txt): each named theorem's type is, syntactically,
the constant of its statement definition (no arguments, no universe
levels), and that definition is a definition of type `Prop`. So a proved
theorem states exactly its committed statement, which
scripts/statement-deps.sh tracks.

Usage: `lake env lean --run scripts/CheckStatementType.lean MODULES NAME STATEMENT [NAME STATEMENT]...`,
where `MODULES` is a comma-separated list of modules to import.
-/

open Lean

def pairs : List String → Option (List (String × String))
  | [] => some []
  | n :: s :: rest => ((n, s) :: ·) <$> pairs rest
  | [_] => none

unsafe def main (args : List String) : IO UInt32 := do
  let mod :: rest := args | IO.eprintln "usage: CheckStatementType MODULES NAME STATEMENT..."; return 2
  let some ps := pairs rest | IO.eprintln "usage: CheckStatementType MODULES NAME STATEMENT..."; return 2
  if ps.isEmpty then IO.eprintln "check-statement-type: no theorem"; return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let imports := (mod.splitOn ",").toArray.map fun m => { module := m.toName }
  let env ← importModules imports {} (loadExts := true)
  let mut ok := true
  for (sn, ss) in ps do
    let n := sn.toName; let s := ss.toName
    let some (.thmInfo t) := env.find? n
      | IO.eprintln s!"check-statement-type: {n} is not a theorem of {mod}"; ok := false; continue
    let some (.defnInfo d) := env.find? s
      | IO.eprintln s!"check-statement-type: {s} is not a definition of {mod}"; ok := false; continue
    unless d.type == .sort .zero do
      IO.eprintln s!"check-statement-type: {s} is not a definition of a Prop"; ok := false; continue
    unless d.levelParams.isEmpty && t.levelParams.isEmpty do
      IO.eprintln s!"check-statement-type: {n} or {s} has universe parameters"; ok := false; continue
    if t.type == .const s [] then
      IO.println s!"'{n}' states {s}"
    else
      IO.eprintln s!"check-statement-type: the type of {n} is not {s}"; ok := false
  return if ok then 0 else 1
