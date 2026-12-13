/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Target.ImageCheck

/-!
# A C file through the verified pipeline, for the tests

The driver's C path stops before code generation (milestone 3). The
tests still need the verified pipeline's output on C sources (written as
`.c` files): `lean-cc --emit-c-unit=FILE.c [-o OUT.s]` elaborates
`FILE.c` with lean-c-frontend and the first-slice intake (as
`-fsyntax-only` does, `frontendSlice1`), compiles it with
`Compile.compileUnit` (unit tag: the file's stem) and prints the asm
library's program (`Obj.asm`) as GNU `as` source.
-/

namespace Driver.CUnit

open VerifiedCC

/-- The unit tag of the C file `path`: its stem. -/
def tagOf (path : String) : String :=
  (System.FilePath.mk path).fileStem.getD "unit"

/-- Elaborate and compile the C file `path` through the verified
pipeline, or say why it cannot be. -/
def compileC (path : String) : IO (Except String Backend.X64.Obj) := do
  let fo ← match frontendOptions {} with
    | .ok fo => pure fo
    | .error e => return .error e
  match ← frontendSlice1 fo path with
  | .error e => return .error e
  | .ok p =>
    match Compile.compileUnit { unitTag := tagOf path } p with
    | .ok o => return .ok o
    | .error e => return .error s!"lean-cc: {path}: compileUnit fails: {reprStr e}"

/-- The compiled unit as the linked-image check's input: its sections as
pieces (each anchored by its start label, with its alignment, which the
check asks of its placement), its symbols and its writable objects
(`Obj.component`'s data). -/
def unitOfObj (name : String) (o : Backend.X64.Obj) : Target.ImageCheck.CompiledUnit where
  name
  pieces := o.sections.map fun s => { kind := s.kind, dirs := s.dirs, align := s.align }
  defs := o.defs
  writable := o.writable

end Driver.CUnit
