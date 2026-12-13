/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Target.ImageCheck
import VerifiedCC.Target.Open

/-!
# A C file through the verified pipeline

The driver compiles every C input with `Compile.compileUnit`, the function
both main theorems are about (`Driver/Main.lean`): lean-c-frontend and the
first-slice intake (`frontendSlice1`), then `compileUnit` with a unit tag
derived from the file's name (`tagOf`), and the asm library's program
(`Obj.asm`) printed as GNU `as` source. A unit the compiler rejects
(`CompileError.rejected`: outside the source domain, such as `Bounds1`)
or fails on (`CompileError.internal`, proved unreachable or owed,
docs/COMPLETENESS.md) gets a diagnostic (`errorMessage`) and a non-zero
exit, never a crash.

The same path serves `lean-cc --emit-c-unit=FILE.c [-o OUT.s]` (a C file
compiled on its own, `compileC`) and `--check-image --c-unit=FILE.c`.
-/

namespace Driver.CUnit

open VerifiedCC

/-- A unit tag the asm library accepts (`Opts.TagOk`): `s` with every
character but ASCII letters, digits and `_` replaced by `_`, prefixed with
`u_` unless it starts with a letter or `_` and does not start with the
compiler's reserved prefix `__vcc_` (so `9x` is `u_9x`, `d-x` is `d_x`,
`__vcc_a` is `u___vcc_a`, the empty string `u_`). -/
def sanitizeTag (s : String) : String :=
  let t := String.ofList (s.toList.map fun c => if c.isAlphanum && c.toNat < 128 || c == '_' then c else '_')
  if !t.isEmpty && (t.front.isAlpha || t.front == '_') && !t.startsWith "__vcc_" then t else "u_" ++ t

/-- The unit tag of the C file `path`, resolved (`canonical`): its stem,
sanitized (`sanitizeTag`), then `_` and the hash of the whole path in
hexadecimal (PR 21's third review), so that `a/io.c` and `b/io.c` get
different tags, and so different labels (`Open.localLabel`, the section
anchors), also when compiled by separate invocations (`lean-cc -c`).
Emission and the check derive it from the same resolved path. The
driver also makes the tags of one invocation distinct (`uniqueTag`: one
file given twice). -/
def tagOf (path : String) : String :=
  sanitizeTag ((System.FilePath.mk path).fileStem.getD "unit") ++ "_" ++ String.ofList (Nat.toDigits 16 (hash path).toNat)

/-- The path as the tag is derived from: resolved (`IO.FS.realPath`), so
that two spellings of one file (`a/io.c`, `./a/io.c`) give one tag; the
path itself if it cannot be resolved (the frontend then reports it). -/
def canonical (path : String) : IO String := do
  try return (← IO.FS.realPath path).toString catch _ => return path

/-- The tag of the next unit, from its (resolved) file's name
(`CUnit.tagOf`), made distinct from the tags of the units compiled
before it in this invocation (`used`) by a numeric suffix. -/
def uniqueTag (used : List String) (path : String) : String :=
  let t := tagOf path
  if !used.contains t then t else
    -- One of `used.length + 1` candidates is not among `used`.
    (((List.range (used.length + 1)).map fun k => s!"{t}_{k + 2}").find? (!used.contains ·)).getD t

/-- The diagnostic of a unit `compileUnit` does not compile: every
rejection (each `file:line:col: error: message [id]`, as the intake's)
and the summary line, or the internal error, which is a bug of lean-cc. -/
def errorMessage (path : String) (e : Compile.CompileError) : String :=
  intakeMessage path e

/-- Compile an elaborated unit with tag `tag`, or the diagnostic. -/
def compileProgram (path tag : String) (p : CFrontend.Ast.Program) : Except String Backend.X64.Obj :=
  match Compile.compileUnit { unitTag := tag } p with
  | .ok o => .ok o
  | .error e => .error (errorMessage path e)

/-- Elaborate and compile the C file `path` through the verified
pipeline, with the elaborated source, or say why it cannot be. `o` are
the driver options whose frontend options (`frontendOptions`: `-D`, `-U`,
`-I`, `-include`, `-std`, …) the unit is elaborated with: the standalone
check replays those the unit was compiled with (PR 21's fourth review).
`used` are the tags of the units compiled before it in the invocation
being replayed: the tag is `uniqueTag used` of the resolved path, as the
driver gives it (PR 21's fifth review: one file given twice). -/
def compileCSrc (path : String) (o : Options := {}) (used : List String := []) :
    IO (Except String (CFrontend.Ast.Program × Backend.X64.Obj)) := do
  let fo ← match frontendOptions o with
    | .ok fo => pure fo
    | .error e => return .error e
  match ← frontendSlice1 fo path with
  | .error e => return .error e
  | .ok p => return (compileProgram path (uniqueTag used (← canonical path)) p).map (p, ·)

/-- Elaborate and compile the C file `path` through the verified
pipeline, or say why it cannot be. -/
def compileC (path : String) : IO (Except String Backend.X64.Obj) :=
  return (← compileCSrc path).map (·.2)

/-- The interface of the C units `srcs` (elaborated source and unit tag,
in link order) with the environment (`Open.ifaceOf`, the statements'
`Main.ifaceOf`). -/
def ifaceOfTagged (srcs : List (CFrontend.Ast.Program × String)) : Target.Open.Iface :=
  Target.Open.ifaceOf { target := CFrontend.Target.x86_64_linux, units := srcs.map (·.1) } (srcs.map (·.2))

/-- The interface of the C units `srcs` (path, resolved as by `canonical`,
and elaborated source, in link order) with the environment, the units'
tags `tagOf` the paths, as `compileCSrc` gives them. -/
def ifaceOfC (srcs : List (String × CFrontend.Ast.Program)) : Target.Open.Iface :=
  ifaceOfTagged (srcs.map fun (path, p) => (p, tagOf path))

/-- The compiled unit as the linked-image check's input: its sections as
pieces (each anchored by its start label, with its alignment, which the
check asks of its placement), its symbols and its writable objects
(`Obj.component`'s data). -/
def unitOfObj (name : String) (o : Backend.X64.Obj) : Target.ImageCheck.CompiledUnit where
  name
  pieces := o.sections.map fun s => { kind := s.kind, dirs := s.dirs, align := s.align }
  defs := o.defs
  writable := o.writable

/-- The foreign functions the units `ps` call, with their contracts'
arities: the target interface's external functions (`Open.extOf`: the
prototyped declarations of external functions no unit defines and some
unit uses), each with its number of integer arguments. -/
def foreignOf (ps : List CFrontend.Ast.Program) : List Target.ImageCheck.ForeignFn :=
  ((Target.Open.extOf { target := CFrontend.Target.x86_64_linux, units := ps }).map fun (n, sig) =>
    ({ name := n, arity := sig.args.length } : Target.ImageCheck.ForeignFn)).eraseDups

end Driver.CUnit
