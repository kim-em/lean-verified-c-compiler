/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean

/-!
The executable lean-cc links only what its code needs: the import closure
of its root module (`scripts/exe-imports.sh` reads it from lakefile.toml)
holds no test module, none with a name component containing `Tests`, and
not the umbrella module `VerifiedCC`, which imports every test module.
Lean runs the initialisers of every module of the closure when the
program starts, closed terms included: with `import VerifiedCC` the
complex-number semantics tests (VerifiedCC/C/SemTestsComplex.lean)
computed their software-float checks, about 1.8 s, at every start of
lean-cc (#167; hosted CI ran about ten times slower).

The closure is the elaborated environment's, so the check is transitive
and independent of how the import lines are spelled. Modules of the
toolchain's library (`Init`, `Std`, `Lean`) are not judged.

Usage: `lake env lean --run scripts/ExeImports.lean MODULE`
-/

open Lean

/-- `p` with a trailing `/`, so that a prefix test is a directory test. -/
def asDir (p : String) : String := if p.endsWith "/" then p else p ++ "/"

/-- Why the module `m` may not be in the executable's import closure, if
it may not. -/
def refusal (m : Name) : Option String :=
  if m == `VerifiedCC then some "the umbrella module, which imports every test module"
  else if m.components.any (fun c => (c.toString.splitOn "Tests").length > 1) then
    some "a test module (a name component contains Tests)"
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
    IO.println s!"exe-imports: the import closure of {mod} ({n} modules outside the toolchain) has no test module and not the umbrella VerifiedCC"
    return 0
  return 1
