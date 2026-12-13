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
`Compile.compileUnit` (unit tag: `tagOf` the file's path) and prints the asm
library's program (`Obj.asm`) as GNU `as` source.
-/

namespace Driver.CUnit

open VerifiedCC

/-- The unit tag of the C file `path` (PR 21's third review): its stem,
with every character the asm library does not accept in a plain name
(`LeanX86Asm.Names.isPlainChar`) replaced by `_` and a `u` in front if it
does not start with a letter (so the tag is `Opts.TagOk`), then `_` and
the hash of the whole path in hexadecimal, so that `a/io.c` and `b/io.c`
get different tags, and so different labels (`Open.localLabel`, the
section anchors). Emission and the check derive it from the same path:
both resolve it first (`canonical`). -/
def tagOf (path : String) : String :=
  let stem := ((System.FilePath.mk path).fileStem.getD "unit").map fun c =>
    if LeanX86Asm.Names.isPlainChar c && c != '.' then c else '_'
  let stem := if stem.front.isAlpha then stem else "u" ++ stem
  stem ++ "_" ++ String.ofList (Nat.toDigits 16 (hash path).toNat)

/-- The path as the tag is derived from: resolved (`IO.FS.realPath`), so
that two spellings of one file (`a/io.c`, `./a/io.c`) give one tag; the
path itself if it cannot be resolved (the frontend then reports it). -/
def canonical (path : String) : IO String := do
  try return (← IO.FS.realPath path).toString catch _ => return path

/-- Elaborate and compile the C file `path` through the verified
pipeline, with the elaborated source, or say why it cannot be. -/
def compileCSrc (path : String) : IO (Except String (CFrontend.Ast.Program × Backend.X64.Obj)) := do
  let fo ← match frontendOptions {} with
    | .ok fo => pure fo
    | .error e => return .error e
  match ← frontendSlice1 fo path with
  | .error e => return .error e
  | .ok p =>
    match Compile.compileUnit { unitTag := tagOf (← canonical path) } p with
    | .ok o => return .ok (p, o)
    | .error e => return .error s!"lean-cc: {path}: compileUnit fails: {reprStr e}"

/-- Elaborate and compile the C file `path` through the verified
pipeline, or say why it cannot be. -/
def compileC (path : String) : IO (Except String Backend.X64.Obj) :=
  return (← compileCSrc path).map (·.2)

/-- The interface of the C units `srcs` (path, resolved as by `canonical`,
and elaborated source, in link order) with the environment
(`Open.ifaceOf`, the statements' `Main.ifaceOf`: the units' tags are
`tagOf` the paths, as `compileCSrc` gives them). -/
def ifaceOfC (srcs : List (String × CFrontend.Ast.Program)) : Target.Open.Iface :=
  Target.Open.ifaceOf { target := CFrontend.Target.x86_64_linux, units := srcs.map (·.2) } (srcs.map (tagOf ·.1))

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
