/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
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

/-- Fail with a message on stderr. -/
def die {α : Type} (msg : String) : IO α := throw (IO.userError msg)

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

def run (cmd : String) (args : Array String) (verbose : Bool) : IO UInt32 := do
  if verbose then IO.eprintln (" ".intercalate (cmd :: args.toList))
  let child ← IO.Process.spawn { cmd, args, stdin := .inherit, stdout := .inherit, stderr := .inherit }
  child.wait

def runOrDie (cmd : String) (args : Array String) (verbose : Bool) : IO Unit := do
  let rc ← run cmd args verbose
  if rc != 0 then die s!"lean-cc: '{cmd}' failed with exit status {rc}"

/-- Peak resident set size in kB, from `/proc/self/status`. -/
def peakRssKb : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/status"
    for l in s.splitOn "\n" do
      if l.startsWith "VmHWM:" then
        return ((dropS l 6).trimAscii.toString.takeWhile Char.isDigit).toString.toNat!
    return 0
  catch _ => return 0

/-- Per-pass timing, recorded from the first milestone (PLAN.md, *Compile time*). -/
structure Timing where
  passes : Array (String × Nat) := #[]

def timed {α : Type} (ref : IO.Ref Timing) (name : String) (act : IO α) : IO α := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  ref.modify fun t => { t with passes := t.passes.push (name, t1 - t0) }
  return r

def hex4 (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (4 - d.length) ++ d

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.toNat < 0x20 then acc ++ "\\u" ++ hex4 c.toNat
    else acc.push c) ""

/-- One JSON line per invocation. Passes named `host:…` are stages
delegated to the host toolchain (wall time of the child process); the peak
memory is this process's own and excludes children. -/
def writeTiming (file : String) (args : List String) (t : Timing) : IO Unit := do
  let rss ← peakRssKb
  let passes := t.passes.toList.map fun (n, ns) => s!"\{\"pass\":\"{jsonEscape n}\",\"ns\":{ns}}"
  let argv := ",".intercalate (args.map fun a => s!"\"{jsonEscape a}\"")
  let line := s!"\{\"args\":[{argv}],\"passes\":[{",".intercalate passes}],\"peak_rss_kb\":{rss}}\n"
  let h ← IO.FS.Handle.mk file .append
  h.putStr line

/-- Base name without directory and suffix. -/
def stem (p : String) : String :=
  let base := (System.FilePath.mk p).fileName.getD p
  match (System.FilePath.mk base).fileStem with
  | some s => s
  | none => base

/-- Elaborate a C input and check it against the first slice, or fail
with the frontend's diagnostics and the slice's rejections. -/
def checkC (ref : IO.Ref Timing) (fo : LeanCFrontend.Options) (i : Input) : IO Unit := do
  match ← timed ref s!"frontend+slice1:{i.path}" (frontendSlice1 fo i.path) with
  | .ok _ => pure ()
  | .error e => die e

/-- Compile one compilable input to assembly text. `fo` are the
frontend's options for C inputs. -/
def compileToAsm (ref : IO.Ref Timing) (fo : LeanCFrontend.Options) (i : Input) : IO String := do
  match i.lang with
  | .fixture =>
    let some tu := Fixture.registry.lookup i.path
      | die s!"lean-cc: unknown fixture '{i.path}' (known: {Fixture.registry.map (·.1)})"
    match ← timed ref s!"placeholder-backend:{i.path}" (IO.lazyPure fun _ => Backend.compileUnit tu) with
    | .ok s => return s
    | .error e => die s!"lean-cc: {i.path}: {e}"
  | .c => do
    checkC ref fo i
    die s!"lean-cc: {i.path}: in the first slice, but code generation for C is not implemented yet (use -fsyntax-only to check only)"
  | .cpp_output =>
    die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
  | _ => die s!"lean-cc: {i.path}: not a compilable input"

def isCompilable (i : Input) : Bool := i.lang == .c || i.lang == .cpp_output || i.lang == .fixture

def langFlag : Lang → String
  | .asm => "assembler" | .asmCpp => "assembler-with-cpp" | .c => "c"
  | .cpp_output => "cpp-output" | _ => "none"

def mkTempDir : IO String := do
  let out ← IO.Process.output { cmd := "mktemp", args := #["-d", "-t", "lean-cc.XXXXXX"] }
  if out.exitCode != 0 then die "lean-cc: cannot create a temporary directory"
  return out.stdout.trimAscii.toString

def answerQuery : Query → IO Unit
  | .version => IO.print versionBanner
  | .dumpversion => IO.println versionString
  | .dumpmachine => IO.println "x86_64-pc-linux-gnu"
  -- The link step is performed by the host gcc, so its answers are the
  -- honest ones for file and program lookup.
  | .printFileName f => do let _ ← run "gcc" #[s!"-print-file-name={f}"] false
  | .printProgName p => do let _ ← run "gcc" #[s!"-print-prog-name={p}"] false

/-- Arguments common to every host preprocessing step. -/
def cppCommon (o : Options) : Array String :=
  o.cppFlags ++ o.cppArgs ++ (match o.std with | some s => #[s!"-std={s}"] | none => #[])

def hostRun (ref : IO.Ref Timing) (o : Options) (stage : String) (args : Array String) : IO Unit :=
  timed ref s!"host:{stage}" (runOrDie "gcc" args o.verbose)

def preprocess (ref : IO.Ref Timing) (o : Options) : IO Unit := do
  -- Only these produce preprocessor output; others (objects, …) are unused, as in GCC.
  let ins := o.inputs.filter fun i => i.lang == .c || i.lang == .asmCpp || i.lang == .cpp_output
  if ins.isEmpty then die "lean-cc: no input files"
  if o.output.isSome && ins.size > 1 && !o.depsOnly then
    die "lean-cc: cannot specify -o with -E and multiple files"
  for i in ins do
    let mut args := #["-E"] ++ cppCommon o ++ #["-x", langFlag i.lang, i.path]
    if let some out := o.output then args := args ++ #["-o", out]
    hostRun ref o "preprocess" args

/-- Dependency options for a preprocessed input compiled to a temporary
object in link mode, chosen as GCC chooses them, never from the temporary
object: the file is `OUT.d` with `-o OUT`, else `a-STEM.d`; the target is
`OUT`, else `STEM.o`, quoted for Make (`-MQ`). A user's `-MF`, `-MT` or
`-MQ` is kept. -/
def linkModeDeps (o : Options) (stemName : String) : Array String :=
  let wantsDeps := o.cppArgs.contains "-MD" || o.cppArgs.contains "-MMD"
  if !wantsDeps then #[] else
    let file := match o.output with
      | some out => #["-MF", (match (System.FilePath.mk out).extension with
          | some _ => (System.FilePath.mk out |>.withExtension "d").toString
          | none => out ++ ".d")]
      | none => #["-MF", s!"a-{stemName}.d"]
    let target := match o.output with
      | some out => out
      | none => stemName ++ ".o"
    (if o.cppArgs.contains "-MF" then #[] else file) ++
      (if o.cppArgs.contains "-MT" || o.cppArgs.contains "-MQ" then #[] else #["-MQ", target])

/-- Refuse an output path that is also an input (GCC refuses this too);
otherwise a link could overwrite its own source. -/
def checkOutputNotInput (o : Options) : IO Unit := do
  let some out := o.output | return
  if out == "-" || !(← System.FilePath.pathExists out) then return
  let outReal ← IO.FS.realPath out
  for i in o.inputs do
    if i.lang != .fixture && (← System.FilePath.pathExists i.path) then
      if (← IO.FS.realPath i.path) == outReal then
        die s!"lean-cc: input file '{i.path}' is the same as output file"

/-- Write assembly to a file, or to standard output for `-o -`. -/
def writeOut (path : String) (s : String) : IO Unit :=
  if path == "-" then IO.print s else IO.FS.writeFile path s

def driver (ref : IO.Ref Timing) (o : Options) : IO Unit := do
  -- Informational queries are answered and nothing is compiled, as in GCC.
  if !o.queries.isEmpty then
    for q in o.queries do answerQuery q
    return
  checkOutputNotInput o
  if o.mode == .preprocess || o.depsOnly then return (← preprocess ref o)
  let ins := o.inputs
  -- The frontend's options are needed only for C inputs; a mapping error
  -- (an unsupported preprocessor flag) is reported only if there is one.
  let hasC := ins.any (·.lang == .c)
  let fo ← if hasC then
      match frontendOptions o with
      | .ok f => pure f
      | .error e => die e
    else pure {}
  -- `-fsyntax-only`, as in GCC: check the C inputs, produce nothing.
  if o.syntaxOnly then
    -- Preprocessed C is refused as in compilation, before the filtering
    -- below would drop it unchecked.
    if let some i := ins.find? (·.lang == .cpp_output) then
      die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
    let cs := ins.filter (·.lang == .c)
    if cs.isEmpty then die "lean-cc: no C input files for -fsyntax-only"
    -- Every input is checked, then the driver fails if any was rejected.
    let mut failed := 0
    for i in cs do
      match ← timed ref s!"frontend+slice1:{i.path}" (frontendSlice1 fo i.path) with
      | .ok _ => pure ()
      | .error e => IO.eprintln e; failed := failed + 1
    if failed > 0 then die s!"lean-cc: {failed} of {cs.size} C inputs rejected"
    return
  -- In link mode, `-l` arguments alone are inputs too.
  if ins.isEmpty && (o.mode != .link || o.items.isEmpty) then die "lean-cc: no input files"
  let tmp ← mkTempDir
  try
    match o.mode with
    | .assemble =>
      let outs := ins.filter fun i => isCompilable i || i.lang == .asmCpp
      if o.output.isSome && outs.size > 1 then
        die "lean-cc: cannot specify -o with -S and multiple files"
      for i in outs do
        if isCompilable i then
          writeOut (o.output.getD (stem i.path ++ ".s")) (← compileToAsm ref fo i)
        else
          -- As with GCC, `-S` on assembly with preprocessing preprocesses it
          -- to standard output (GCC ignores `-o` here).
          hostRun ref o "preprocess" (#["-E"] ++ cppCommon o ++ #["-x", langFlag i.lang, i.path])
    | .compile =>
      let objs := ins.filter fun i => isCompilable i || i.lang == .asm || i.lang == .asmCpp
      if o.output.isSome && objs.size > 1 then
        die "lean-cc: cannot specify -o with -c and multiple files"
      for i in objs do
        let out := o.output.getD (stem i.path ++ ".o")
        if isCompilable i then
          let asmFile := tmp ++ "/" ++ stem i.path ++ ".s"
          IO.FS.writeFile asmFile (← compileToAsm ref fo i)
          hostRun ref o "assemble" #["-c", "-x", "assembler", asmFile, "-o", out]
        else
          hostRun ref o "assemble" (#["-c"] ++ cppCommon o ++ #["-x", langFlag i.lang, i.path, "-o", out])
    | _ =>
      let out := o.output.getD "a.out"
      let mut linkArgs : Array String := #[]
      let mut n := 0
      for it in o.items do
        match it with
        | .arg a => linkArgs := linkArgs.push a
        | .input i =>
          if isCompilable i then
            let asmFile := tmp ++ s!"/{n}-{stem i.path}.s"
            let objFile := tmp ++ s!"/{n}-{stem i.path}.o"
            n := n + 1
            IO.FS.writeFile asmFile (← compileToAsm ref fo i)
            hostRun ref o "assemble" #["-c", "-x", "assembler", asmFile, "-o", objFile]
            linkArgs := linkArgs.push objFile
          else if i.lang == .asm || i.lang == .asmCpp then
            let objFile := tmp ++ s!"/{n}-{stem i.path}.o"
            n := n + 1
            hostRun ref o "assemble"
              (#["-c"] ++ cppCommon o ++ linkModeDeps o (stem i.path) ++ #["-x", langFlag i.lang, i.path, "-o", objFile])
            linkArgs := linkArgs.push objFile
          else
            linkArgs := linkArgs.push i.path
      hostRun ref o "link" (linkArgs ++ #["-o", out])
      -- The linked-image check (Driver/CheckImage.lean): no unit comes from
      -- the verified backend yet, so there is no model and it does nothing.
      timed ref "check-image" (CheckImage.postLink out [] [])
  finally
    IO.FS.removeDirAll tmp

def main (args : List String) : IO UInt32 := do
  try
    let args ← expandResponse args
    -- `--check-image` and `--emit-unit` (Driver/CheckImage.lean), selected
    -- by the first argument only (so no option's value selects them).
    if CheckImage.wants args then return ← CheckImage.main args
    match parse args with
    | .error e => IO.eprintln e; return 1
    | .ok o =>
      let ref ← IO.mkRef ({} : Timing)
      try driver ref o
      finally
        if let some f := o.timeReport then writeTiming f args (← ref.get)
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
