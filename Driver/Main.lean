/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Build
import Driver.Frontend
import Driver.CheckImage
import VerifiedCC

/-!
# `lean-cc`, the compiler driver

Milestone-3 state: a `.c` input goes through `lean-c-frontend` and the
first-slice check (`Driver.Frontend`), which reports whether the program
is in the slice. Code generation for C is not there yet, so after a
successful check the driver stops with an explicit error, except under
`-fsyntax-only`, which asks for the check alone. Preprocessed (`.i`) input
is rejected. The hand-built fixture ASTs (`--fixture=NAME`) still go
through the placeholder backend. Preprocessing (`-E`, `-M`, `-MM`) uses the external preprocessor
(`gcc -E`), which the trusted base lists. Assembly, objects and the link
step are handed to `gcc`, preserving argument order.
-/

open Driver VerifiedCC.Skeleton

def versionString : String := "0.1.0"

def versionBanner : String :=
  s!"lean-cc {versionString} (lean-verified-c-compiler)\n" ++
  "Milestone-3 intake: C input is elaborated by lean-c-frontend and checked against the first slice;\n" ++
  "code generation for C is not implemented yet (only the unverified placeholder backend for fixtures).\n" ++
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

/-- Elaborate a C input and check it against the first slice, or fail
with the frontend's diagnostics and the slice's rejections. -/
def checkC (ref : IO.Ref Timing) (fo : CFrontend.Options) (i : Input) : IO Unit := do
  match ← timed ref s!"frontend+slice1:{i.path}" (frontendSlice1 fo i.path) with
  | .ok _ => pure ()
  | .error e => die e

/-- Compile one compilable input to assembly text. `fo` are the
frontend's options for C inputs, or the reason they cannot be had (an
unsupported preprocessor flag), for a C input only; that reason is
reported before any step runs (`cPreflight`), after the refusals made
while planning (`Driver/Build.lean`). The settings this backend cannot honour
were refused before anything ran (`placeholderRefusal`); it honours all
the others as it is. -/
def compileToAsm (ref : IO.Ref Timing) (fo : Except String CFrontend.Options) (_settings : Codegen) (i : Input) : IO String := do
  match i.lang with
  | .fixture =>
    let some tu := Fixture.registry.lookup i.path
      | die s!"lean-cc: unknown fixture '{i.path}' (known: {Fixture.registry.map (·.1)})"
    match ← timed ref s!"placeholder-backend:{i.path}" (IO.lazyPure fun _ => Backend.compileUnit tu) with
    | .ok s => return s
    | .error e => die s!"lean-cc: {i.path}: {e}"
  | .c => do
    -- The frontend reads a file; standard input was consumed by the host
    -- preprocessor where a dependency file, -save-temps or -H asked for it.
    if i.path == "-" then
      die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
    let fo ← match fo with
      | .ok f => pure f
      | .error e => die e
    checkC ref fo i
    die s!"lean-cc: {i.path}: in the first slice, but code generation for C is not implemented yet (use -fsyntax-only to check only)"
  | .cpp_output =>
    die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
  | _ => die s!"lean-cc: {i.path}: not a compilable input"

/-- Refuse to check C while `DEPENDENCIES_OUTPUT` or `SUNPRO_DEPENDENCIES`
is set: the frontend's host preprocessor inherits the environment, so it
would write (append to) the file named there, outside any plan. -/
def checkDepEnv : IO Unit := do
  for v in depEnvVars do
    if let some val ← IO.getEnv v then
      unless val.isEmpty do
        die s!"lean-cc: the environment variable {v} is set: lean-c-frontend's host preprocessor would write the dependency file it names, which lean-cc does not plan or check; it is not supported with C input (unset it, or use -MD/-MF)"

/-- What compiling C is known to refuse, checked before any step runs
(`build`'s `preflight`), so that no host step writes a file for an
invocation that cannot succeed: options the frontend cannot take
(`frontendOptions`), and C from standard input. -/
def cPreflight (o : Options) (fo : Except String CFrontend.Options) : IO Unit := do
  let cs := o.inputs.filter (·.lang == .c)
  if cs.isEmpty then return
  if let .error e := fo then die e
  unless o.dryRun do checkDepEnv
  -- (`-###` still shows how standard input would be read.)
  if cs.any (·.path == "-") && !o.dryRun then
    die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"

def driver (ref : IO.Ref Timing) (o : Options) : IO Unit := do
  -- Informational queries are answered and nothing is compiled, as in GCC.
  if !o.queries.isEmpty then
    for q in o.queries do answerQuery versionBanner versionString o q
    return
  checkOutputNotInput o
  if o.mode == .preprocess || o.depsOnly then return (← preprocess ref o)
  let ins := o.inputs
  -- The frontend's options are needed only for C inputs; a mapping error
  -- (an unsupported preprocessor flag) is reported only if there is one.
  let fo := frontendOptions o
  -- `-fsyntax-only`, as in GCC: check the C inputs, produce nothing.
  if o.syntaxOnly then
    -- As in compilation, and as GCC: standard input needs `-x`.
    if o.stdinNoLang then die "lean-cc: -E or -x required when input is from standard input"
    let fo ← if ins.any (·.lang == .c) then
        match fo with
        | .ok f => pure f
        | .error e => die e
      else pure {}
    -- Preprocessed C is refused as in compilation, before the filtering
    -- below would drop it unchecked.
    if let some i := ins.find? (·.lang == .cpp_output) then
      die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
    -- Outputs that -fsyntax-only would have to write are refused, not dropped.
    if let some a := o.depArgs[0]? then
      die s!"lean-cc: '{a}' is not supported with -fsyntax-only (no dependency file would be written)"
    if o.saveTemps.isSome then
      die "lean-cc: '-save-temps' is not supported with -fsyntax-only (no intermediate file would be written)"
    let cs := ins.filter (·.lang == .c)
    if cs.isEmpty then die "lean-cc: no C input files for -fsyntax-only"
    if cs.any (·.path == "-") then
      die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
    -- `-###` shows the check and runs nothing (no input need exist).
    if o.dryRun then
      for i in cs do
        IO.eprintln (" " ++ " ".intercalate (["lean-cc", "-cc1", "-fsyntax-only", i.path].map quoteWord))
      return
    checkDepEnv
    -- Every input is checked, then the driver fails if any was rejected.
    let mut failed := 0
    for i in cs do
      match ← timed ref s!"frontend+slice1:{i.path}" (frontendSlice1 fo i.path) with
      | .ok _ => pure ()
      | .error e => IO.eprintln e; failed := failed + 1
    if failed > 0 then die s!"lean-cc: {failed} of {cs.size} C inputs rejected"
    return
  -- `-S`, `-c` and linking (`Driver/Build.lean`), with this backend. After
  -- a link, the linked-image check (`Driver/CheckImage.lean`): no unit comes
  -- from the verified backend yet, so there is no model and it does nothing.
  build ref o (compileToAsm ref fo) placeholderRefusal (preflight := cPreflight o fo)
    (postLink := fun out => timed ref "check-image" (CheckImage.postLink out [] []))

def main (args : List String) : IO UInt32 := do
  try
    let args ← expandResponse args
    -- `--check-image` and `--emit-unit` (Driver/CheckImage.lean), selected
    -- by the first argument only (so no option's value selects them).
    if CheckImage.wants args then return ← CheckImage.main args
    match parse args with
    | .error e => IO.eprintln e; return 1
    | .ok o =>
      if o.verbose || o.dryRun then verboseBanner versionString
      let ref ← IO.mkRef ({} : Timing)
      try driver ref o
      finally
        -- `-###` runs nothing, so it writes no time report either.
        if let some f := o.timeReport then
          unless o.dryRun do writeTiming f args (← ref.get)
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
