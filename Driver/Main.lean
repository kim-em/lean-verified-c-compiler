/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Build
import Driver.Frontend
import Driver.CheckImage
import Driver.CLinkCheck
import VerifiedCC

/-!
# `lean-cc`, the compiler driver

A `.c` input goes through `lean-c-frontend` and the first-slice intake
(`Driver.Frontend`), then through the verified pipeline
(`Compile.compileUnit`, the function both main theorems are about:
lower, linearise, select, emit), whose program the asm library prints
as GNU `as` source (`Driver/CUnit.lean`). A unit outside the slice, or one
the compiler rejects (`CompileError.rejected`), gets its reasons and a
non-zero exit; an internal error (`CompileError.internal`, unreachable on
units in the slice) is reported as a bug of lean-cc. `-fsyntax-only` asks
for the intake alone. Preprocessed (`.i`) input is rejected.
Preprocessing (`-E`, `-M`, `-MM`) uses the external preprocessor (`gcc
-E`), which the trusted base lists. Assembly, objects and the link step
are handed to `gcc`, preserving argument order.

After a link that includes C compiled in this invocation, the
linked-image check (`Driver/CheckImage.lean`) runs on the linked file,
mandatory (lean-cc fails if the image does not match): a freestanding
link (`-nostdlib`), which the driver makes static and non-PIE with its
own startup code (`Driver.freestandingLink`), and a link with the host C
library, which it makes non-PIE with eager binding (`Driver.hostLink`,
`CheckImage.dynLinkFlags`). Only a link the user asks to be outside the
check's scope (`uncheckedReason`: their `-pie`, `-static` or `-z lazy`)
is not checked: the driver says so on standard error (`uncheckedNote`),
or, under `-fvcc-require-image-check`, refuses the link (`linkRefusal`).
This is a temporary deviation from PLAN.md (Testing, item 6), recorded
in `docs/TRUST.md`. The checked link is staged and published only after
the check, which also asks that the C units link as C (`C.Linked.WF`,
`CLinkCheck`), passes (`build`'s `stage`); a partial link (`-r`) is an
object, with no startup code and no check (`isPartialLink`). A final
link of an executable for which the build plan compiles no C here
(`uncheckedFinalLink`: objects of `lean-cc -c` or `-r`, archives, `-l`
libraries or assembly alone) is not checked either, as the driver does
not know the units of what it links: it gets a note
(`uncheckedFinalNote`), and `-fvcc-require-image-check` refuses it
(PR 21's ninth and tenth reviews).
-/

open Driver VerifiedCC

def versionString : String := "0.1.0"

def versionBanner : String :=
  s!"lean-cc {versionString} (lean-verified-c-compiler)\n" ++
  "Milestone 3: C input in the first slice is compiled by the verified pipeline (lean-c-frontend, compileUnit);\n" ++
  "the linked-image check runs on freestanding (-nostdlib) links.\n" ++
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
def checkC (ref : IO.Ref Timing) (fo : CFrontend.Options) (i : Input) : IO CFrontend.Ast.Program := do
  match ← timed ref s!"frontend+slice1:{i.path}" (frontendSlice1 fo i.path) with
  | .ok p => pure p
  | .error e => die e

/-- A C unit compiled in this invocation: its source, its program and the
compiled unit, for the linked-image check after the link. -/
structure Compiled where
  path : String
  prog : CFrontend.Ast.Program
  obj : Backend.X64.Obj

/-- Compile one compilable input to assembly text. `fo` are the
frontend's options for C inputs, or the reason they cannot be had (an
unsupported preprocessor flag), for a C input only; that reason is
reported before any step runs (`cPreflight`). The settings the verified
backend cannot honour were refused before anything ran (`verifiedRefusal`);
it honours all the others as it is. Each compiled unit is recorded in
`units`, for the linked-image check. -/
def compileToAsm (ref : IO.Ref Timing) (units : IO.Ref (Array Compiled))
    (fo : Except String CFrontend.Options) (_settings : Codegen) (i : Input) : IO String := do
  match i.lang with
  | .c => do
    -- The frontend reads a file; standard input was consumed by the host
    -- preprocessor where a dependency file, -save-temps or -H asked for it.
    if i.path == "-" then
      die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
    let fo ← match fo with
      | .ok f => pure f
      | .error e => die e
    let p ← checkC ref fo i
    let tag := CUnit.uniqueTag ((← units.get).toList.map (·.obj.tag)) (← CUnit.canonical i.path)
    match ← timed ref s!"compileUnit:{i.path}" (IO.lazyPure fun _ => CUnit.compileProgram i.path tag p) with
    | .ok obj =>
      units.modify (·.push { path := i.path, prog := p, obj })
      timed ref s!"print:{i.path}" (IO.lazyPure fun _ => obj.asm.print)
    | .error e => die e
  | .cpp_output =>
    die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
  | _ => die s!"lean-cc: {i.path}: not a compilable input"

/-- Refuse to check C while `DEPENDENCIES_OUTPUT` or `SUNPRO_DEPENDENCIES`
is set, to any value (`depEnvSet`, the frontend's own guard; issue #65):
the frontend's host preprocessor inherits the environment, so it would
write (append to) the file named there, outside any plan, or fail on an
empty name. -/
def checkDepEnv : IO Unit := do
  if let some v ← depEnvSet then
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
  -- `-S`, `-c` and linking (`Driver/Build.lean`), with the verified
  -- backend, then the linked-image check of a link of C compiled here.
  if let some e := linkRefusal o then die e
  let units ← IO.mkRef (#[] : Array Compiled)
  -- A partial link (`-r`) of C is an object: no startup code, no C
  -- library flags and no linked-image check (`isPartialLink`).
  let exe := o.mode == .link && o.inputs.any (·.lang == .c) && !isPartialLink o
  let free := exe && isFreestanding o
  -- A link with the C library the user asked to be outside the check's
  -- scope (decided on the effective options of the link, `uncheckedReason`).
  let unchecked := if free then none else uncheckedReason o
  -- A freestanding link gets the driver's startup object, assembled in a
  -- private directory (shown, not made, under `-###`).
  let startDir ← if free && !o.dryRun then some <$> mkTempDir else pure none
  let o₀ := o
  try
    let o ← if free then do
        let start := (startDir.getD dryRunScratch) ++ "/vcc-start.o"
        if let some d := startDir then
          IO.FS.writeFile (d ++ "/vcc-start.s") startupAsm
          timed ref "host:assemble-startup" (runOrDie "gcc" #["-c", "-x", "assembler", d ++ "/vcc-start.s", "-o", start])
        pure (freestandingLink o start)
      else if exe then pure (hostLink o)
      else pure o
    -- The executable is linked to a staging path and published only after
    -- the check passes (`build`'s `stage`); a link the check will not read
    -- (`unchecked`) is not staged (`stagedLink`, decided on the user's
    -- options), so the restrictions of staging (`checkStagedLink`) do not
    -- apply to it (PR 21's eleventh review).
    build ref o (compileToAsm ref units fo) verifiedRefusal (preflight := cPreflight o fo)
      (stage := stagedLink o₀)
      (postLink := fun path out => do
        let us := (← units.get).toList
        if us.isEmpty || !exe then return
        -- The freestanding startup calls `main` with no arguments: only
        -- `int main(void)` (PR 21's fifth review).
        if free then
          if let some e := CLinkCheck.mainProblem (us.map (·.prog)) then die s!"lean-cc: {out}: {e}"
        match unchecked with
        | some why => IO.eprintln (uncheckedNote out why)
        | none =>
          -- The source units link (`C.Linked.WF`, a premise of the
          -- refinement theorem), decided by `CLinkCheck.wfCheck`.
          if let some e := CLinkCheck.problem (us.map (·.prog)) then
            die s!"lean-cc: {out}: the C units do not link: {e}"
          -- The environment's return label: `__vcc_env_ret` (the driver's
          -- startup code), else `_start` (glibc's; `CheckImage.envRetFor`).
          timed ref "check-image" (CheckImage.postLink path
            (us.map fun u => CUnit.unitOfObj u.path u.obj) (CUnit.foreignOf (us.map (·.prog)))
            (iface := some (CUnit.ifaceOfTagged (us.map fun u => (u.prog, u.obj.tag)))) (display := out))
          -- The freestanding startup's call reaches the checked main, not
          -- a wrapper or another definition (PR 21's seventh review).
          if free then
            CheckImage.checkStartCall path (us.map fun u => CUnit.unitOfObj u.path u.obj)
              (CUnit.foreignOf (us.map (·.prog))) out)
    -- A final link with no C compiled here is not checked: the driver
    -- says so (`-fvcc-require-image-check` refused it above; PR 21's
    -- ninth and tenth reviews).
    if uncheckedFinalLink o && !o.dryRun then IO.eprintln (uncheckedFinalNote (o.output.getD "a.out"))
  finally
    if let some d := startDir then IO.FS.removeDirAll d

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
      -- The time report is written after the build, whatever its outcome:
      -- at the output, it would change the output after a failed check
      -- (PR 21's sixth review), so it is refused before anything runs.
      if let some f := o.timeReport then
        if !o.dryRun && (o.output.isSome || o.mode == .link) && (← samePath f (o.output.getD "a.out")) then
          IO.eprintln s!"lean-cc: {o.output.getD "a.out"}: the build also writes '{f}' there (an auxiliary output aliasing the output: the time report); it is refused"
          return 1
      try driver ref o
      finally
        -- `-###` runs nothing, so it writes no time report either.
        if let some f := o.timeReport then
          unless o.dryRun do
            -- Not where it aliases the output as `build` resolved it
            -- (`timeReportAllowed`; PR #74's first review).
            if ← timeReportAllowed f (← ref.get) then writeTiming f args (← ref.get)
            else IO.eprintln s!"lean-cc: {f}: the time report is not written: it names the output"
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
