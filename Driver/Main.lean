/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the MIT licence; see LICENSE.
-/
import Driver.Args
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

/-- Fail with a message on stderr. -/
def die {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- Expand `@file` response files, recursively (GCC semantics: a missing
file leaves the argument as it is). -/
partial def expandResponse (args : List String) (depth : Nat := 0) : IO (List String) := do
  if depth > 32 then die "lean-cc: response files nested too deeply"
  let mut out := #[]
  for a in args do
    if a.startsWith "@" && a.length > 1 then
      let path := dropS a 1
      if ← System.FilePath.pathExists path then
        let s ← IO.FS.readFile path
        out := out ++ (← expandResponse (splitResponse s).toList (depth + 1))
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

def writeTiming (file : String) (unit : String) (t : Timing) : IO Unit := do
  let rss ← peakRssKb
  let passes := t.passes.toList.map fun (n, ns) => s!"\{\"pass\":\"{jsonEscape n}\",\"ns\":{ns}}"
  let line := s!"\{\"unit\":\"{jsonEscape unit}\",\"passes\":[{",".intercalate passes}],\"peak_rss_kb\":{rss}}\n"
  let h ← IO.FS.Handle.mk file .append
  h.putStr line

/-- Base name without directory and suffix. -/
def stem (p : String) : String :=
  let base := (System.FilePath.mk p).fileName.getD p
  match (System.FilePath.mk base).fileStem with
  | some s => s
  | none => base

/-- Compile one compilable input to assembly text. -/
def compileToAsm (o : Options) (i : Input) : IO String := do
  match i.lang with
  | .fixture =>
    let some tu := Fixture.registry.lookup i.path
      | die s!"lean-cc: unknown fixture '{i.path}' (known: {Fixture.registry.map (·.1)})"
    let ref ← IO.mkRef ({} : Timing)
    let r ← timed ref "placeholder-backend" (IO.lazyPure fun _ => Backend.compileUnit tu)
    match r with
    | .ok s =>
      if let some f := o.timeReport then writeTiming f i.path (← ref.get)
      return s
    | .error e => die s!"lean-cc: {i.path}: {e}"
  | .c | .cpp_output =>
    die s!"lean-cc: {i.path}: compiling C requires lean-c-frontend, which is not yet available; milestone 1 compiles only the hand-built fixtures (--fixture=NAME)"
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

def preprocess (o : Options) : IO Unit := do
  let ins := o.inputs
  if ins.isEmpty then die "lean-cc: no input files"
  if o.output.isSome && ins.size > 1 && !o.depsOnly then
    die "lean-cc: cannot specify -o with -E and multiple files"
  for i in ins do
    let mut args := #["-E"] ++ o.cppArgs
    if let some s := o.std then args := args.push s!"-std={s}"
    args := args ++ #["-x", langFlag i.lang, i.path]
    if let some out := o.output then args := args ++ #["-o", out]
    runOrDie "gcc" args o.verbose

def driver (o : Options) : IO Unit := do
  for q in o.queries do answerQuery q
  if !o.queries.isEmpty && o.inputs.isEmpty then return
  if o.mode == .preprocess || o.depsOnly then return (← preprocess o)
  let ins := o.inputs
  if ins.isEmpty then die "lean-cc: no input files"
  let tmp ← mkTempDir
  try
    match o.mode with
    | .assemble =>
      if o.output.isSome && (ins.filter isCompilable).size > 1 then
        die "lean-cc: cannot specify -o with -S and multiple files"
      for i in ins do
        if isCompilable i then
          let s ← compileToAsm o i
          IO.FS.writeFile (o.output.getD (stem i.path ++ ".s")) s
    | .compile =>
      let objs := ins.filter fun i => isCompilable i || i.lang == .asm || i.lang == .asmCpp
      if o.output.isSome && objs.size > 1 then
        die "lean-cc: cannot specify -o with -c and multiple files"
      for i in objs do
        let out := o.output.getD (stem i.path ++ ".o")
        if isCompilable i then
          let s ← compileToAsm o i
          let asmFile := tmp ++ "/" ++ stem i.path ++ ".s"
          IO.FS.writeFile asmFile s
          runOrDie "gcc" #["-c", "-x", "assembler", asmFile, "-o", out] o.verbose
        else
          runOrDie "gcc" (#["-c"] ++ o.cppArgs ++ #["-x", langFlag i.lang, i.path, "-o", out]) o.verbose
    | _ =>
      let mut linkArgs : Array String := #[]
      let mut n := 0
      for it in o.items do
        match it with
        | .arg a => linkArgs := linkArgs.push a
        | .input i =>
          if isCompilable i then
            let s ← compileToAsm o i
            let asmFile := tmp ++ s!"/{n}-{stem i.path}.s"
            let objFile := tmp ++ s!"/{n}-{stem i.path}.o"
            n := n + 1
            IO.FS.writeFile asmFile s
            runOrDie "gcc" #["-c", "-x", "assembler", asmFile, "-o", objFile] o.verbose
            linkArgs := linkArgs.push objFile
          else if i.lang == .asm || i.lang == .asmCpp then
            let objFile := tmp ++ s!"/{n}-{stem i.path}.o"
            n := n + 1
            runOrDie "gcc" (#["-c"] ++ o.cppArgs ++ #["-x", langFlag i.lang, i.path, "-o", objFile]) o.verbose
            linkArgs := linkArgs.push objFile
          else
            linkArgs := linkArgs.push i.path
      let out := o.output.getD "a.out"
      runOrDie "gcc" (linkArgs ++ #["-o", out]) o.verbose
  finally
    IO.FS.removeDirAll tmp

def main (args : List String) : IO UInt32 := do
  try
    let args ← expandResponse args
    match parse args with
    | .error e => IO.eprintln e; return 1
    | .ok o => driver o; return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
