/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The executable lean-cc links only what its code needs: the import closure
of its root module (`scripts/exe-imports.sh` reads it from lakefile.toml)
holds no test module (one with a name component containing `Tests`,
`Example` or `Fixture`, `testWords`, or one of `witnessModules`, the
witness probes' tests and their fixtures; a module named otherwise is not
recognised as one),
and not the umbrella module `VerifiedCC`, which imports the compiler
library's test suites (`SemTestsComplex` among them). When the program starts, Lean runs the
initialisers of every module of the closure, which compute the module's
closed values: with `import VerifiedCC` those of the complex-number
semantics tests (VerifiedCC/C/SemTestsComplex.lean), their software-float
checks, took about 1.8 s at every start of lean-cc (#167; hosted CI ran
about ten times slower).

The closure is the elaborated environment's, so the check is transitive
and independent of how the import lines are spelled. Modules of the
toolchain's library (`Init`, `Std`, `Lean`) are not judged.

Usage: `lake env lean --run scripts/ExeImports.lean MODULE`
-/

open Lean

/-- `p` with a trailing `/`, so that a prefix test is a directory test. -/
def asDir (p : String) : String := if p.endsWith "/" then p else p ++ "/"

/-- The words that mark a test module's name component: the test suites
(`*Tests*`), the regression examples (`Spike.Examples`, `FlatExamples`,
`CodegenProof.Example`) and the compiled-run fixtures
(`CodegenProof.Fixtures`, `NanFixture`). -/
def testWords : List String := ["Tests", "Example", "Fixture"]

/-- The test modules whose names contain none of `testWords`: the verdict of
every Cerberus witness probe, checked by elaboration, and the probes'
translations and theorems it checks (docs/design/CERBERUS-WITNESS.md). -/
def witnessModules : List Name :=
  [`VerifiedCC.Spike.WitnessCheck, `VerifiedCC.Spike.WitnessProbes]

/-- Why the module `m` may not be in the executable's import closure, if
it may not. -/
def refusal (m : Name) : Option String :=
  if m == `VerifiedCC then some "the umbrella module, which imports the compiler library's test suites"
  else if m.components.any (fun c => testWords.any (fun w => (c.toString.splitOn w).length > 1)) then
    some s!"a test module (a name component contains {", ".intercalate testWords})"
  else if witnessModules.contains m then some "a test module (the witness probes' tests)"
  else none

unsafe def main (args : List String) : IO UInt32 := do
  let [mod] := args | IO.eprintln "usage: ExeImports MODULE"; return 2
  let sysroot ← findSysroot
  initSearchPath sysroot
  let toolchain := asDir (← IO.FS.realPath (sysroot / "lib" / "lean")).toString
  let env ← importModules #[{ module := mod.toName }] {}
  let mut ok := true
  let mut n := 0
  for m in env.header.moduleNames do
    let path ← try pure (← IO.FS.realPath (← findOLean m)).toString catch _ => pure ""
    if !path.isEmpty && path.startsWith toolchain then continue
    n := n + 1
    if let some why := refusal m then
      IO.eprintln s!"FAIL exe-imports: the import closure of {mod} contains {m}: {why}"; ok := false
  if ok then
    IO.println s!"exe-imports: the import closure of {mod} ({n} modules outside the toolchain) has no test module (named with {", ".intercalate testWords}, or a witness module) and not the umbrella VerifiedCC"
    return 0
  return 1
