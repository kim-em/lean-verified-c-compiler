/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
Audit for forbidden constructs (PLAN.md, *Proofs*): no declaration in this
repository's modules may be an axiom, use `sorryAx`, or carry the FFI-binding
attribute or `@[implemented_by]`. Run as `lake env lean --run scripts/Audit.lean`.
This complements the textual check in `scripts/audit.sh`, which also
catches constructs in files that are not imported.
-/

open Lean

/-- Modules of this repository: every module named on the command line
(`scripts/audit.sh` passes all tracked modules), and any module under these
prefixes that they import. -/
def ourPrefixes : List Name := [`VerifiedCCSpec, `VerifiedCC, `Main, `Driver, `DriverTests, `IntakeTests]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isOurs (extra : Array Name) (m : Name) : Bool :=
  extra.contains m || ourPrefixes.any (·.isPrefixOf m)

/-- Lean core generates `T.ctorIdx` for every inductive `T`, with
`@[implemented_by T.ctorIdx._impl]`. That is not project-supplied, so it
is the one permitted case: the name, the target and the inductive must
all match exactly. -/
def isGeneratedCtorIdx (env : Environment) (n impl : Name) : Bool :=
  match n with
  | .str t "ctorIdx" => impl == n.str "_impl" && (env.find? t matches some (.inductInfo _))
  | _ => false

unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let extra := args.toArray.map String.toName
  if extra.isEmpty then IO.eprintln "usage: Audit MODULE..."; return 2
  let env ← importModules (extra.map ({ module := · })) {} (loadExts := true)
  let mut bad : Array String := #[]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless isOurs extra m do continue
    count := count + 1
    if ci matches .axiomInfo _ then bad := bad.push s!"{m}: axiom {n}"
    -- Transitive axioms: only the three standard ones are permitted. This
    -- also catches `sorry` (`sorryAx`) and `native_decide` (`Lean.ofReduceBool`).
    let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
      { fileName := "<audit>", fileMap := default } { env }
    for a in axs do
      unless standardAxioms.contains a do
        bad := bad.push (if a == ``sorryAx then s!"{m}: {n} uses sorry" else s!"{m}: {n} depends on axiom {a}")
    if isExtern env n then bad := bad.push s!"{m}: {n} is @[{"ext" ++ "ern"}]"
    if let some impl := Compiler.implementedByAttr.getParam? env n then
      unless isGeneratedCtorIdx env n impl do
        bad := bad.push s!"{m}: {n} is @[implemented_by {impl}]"
  if count == 0 then
    IO.eprintln "audit: no declarations found in this repository's modules (misconfigured?)"
    return 1
  for b in bad do IO.eprintln s!"audit: {b}"
  if bad.isEmpty then
    IO.println s!"audit: {count} declarations checked, no forbidden constructs"
    return 0
  return 1
