/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Build
import VerifiedCC

/-!
# `lean-cc`, the compiler driver

Milestone-1 state: C sources need `lean-c-frontend`, which is not yet
available, so `.c` inputs are rejected with an explicit error. The
hand-built fixture ASTs (`--fixture=NAME`) go through the placeholder
backend. Preprocessing (`-E`, `-M`, `-MM`) uses the external preprocessor
(`gcc -E`), which the trusted base lists. Assembly, objects and the link
step are handed to `gcc`, preserving argument order.
-/

open Driver VerifiedCC.Skeleton

def versionString : String := "0.1.0"

def versionBanner : String :=
  s!"lean-cc {versionString} (lean-verified-c-compiler)\n" ++
  "Milestone-1 skeleton: unverified placeholder backend; C input needs lean-c-frontend.\n" ++
  "Target: x86_64-pc-linux-gnu. Assembler, linker and preprocessor: the host gcc.\n"

/-- Expand `@file` response files, recursively (GCC semantics: a missing
file leaves the argument as it is). A file that is already being expanded
(a cycle) is an error; there is no depth limit. -/
partial def expandResponse (args : List String) (active : List String := []) : IO (List String) := do
  let mut out := #[]
  for a in args do
    if a.startsWith "@" && a.length > 1 then
      let path := dropS a 1
      if ← System.FilePath.pathExists path then
        let real := (← IO.FS.realPath path).toString
        if active.contains real then die s!"lean-cc: response file '{path}' includes itself"
        let s ← IO.FS.readFile path
        out := out ++ (← expandResponse (splitResponse s).toList (real :: active))
      else out := out.push a
    else out := out.push a
  return out.toList

/-- Compile one compilable input to assembly text. The settings this
backend cannot honour were refused before anything ran
(`placeholderRefusal`); it honours all the others as it is. -/
def compileToAsm (ref : IO.Ref Timing) (_settings : Codegen) (i : Input) : IO String := do
  match i.lang with
  | .fixture =>
    let some tu := Fixture.registry.lookup i.path
      | die s!"lean-cc: unknown fixture '{i.path}' (known: {Fixture.registry.map (·.1)})"
    match ← timed ref s!"placeholder-backend:{i.path}" (IO.lazyPure fun _ => Backend.compileUnit tu) with
    | .ok s => return s
    | .error e => die s!"lean-cc: {i.path}: {e}"
  | .c | .cpp_output =>
    die s!"lean-cc: {i.path}: compiling C requires lean-c-frontend, which is not yet available; milestone 1 compiles only the hand-built fixtures (--fixture=NAME)"
  | _ => die s!"lean-cc: {i.path}: not a compilable input"

def driver (ref : IO.Ref Timing) (o : Options) : IO Unit := do
  -- Informational queries are answered and nothing is compiled, as in GCC.
  if !o.queries.isEmpty then
    for q in o.queries do answerQuery versionBanner versionString o q
    return
  checkOutputNotInput o
  if o.mode == .preprocess || o.depsOnly then return (← preprocess ref o)
  -- `-S`, `-c` and linking (`Driver/Build.lean`), with this backend.
  build ref o (compileToAsm ref) placeholderRefusal

def main (args : List String) : IO UInt32 := do
  try
    let args ← expandResponse args
    match parse args with
    | .error e => IO.eprintln e; return 1
    | .ok o =>
      if o.verbose || o.dryRun then verboseBanner versionString
      let ref ← IO.mkRef ({} : Timing)
      try driver ref o
      finally
        if let some f := o.timeReport then writeTiming f args (← ref.get)
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
