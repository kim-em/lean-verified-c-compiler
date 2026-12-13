/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# `lean-cc` command-line parsing

Pure parsing of a GCC-compatible command line into `Options`. The driver
is part of the trusted base (PLAN.md, *The correctness theorems*), so the
rules here are kept explicit:

* flags that do not affect the semantics of the generated code are
  accepted and ignored (`ignoredFlag`);
* flags that would change semantics, and flags this milestone does not
  support yet, are rejected with an error, never silently ignored;
* link-affecting arguments and inputs are kept in one ordered list, so
  link order is preserved exactly.
-/

namespace Driver

/-- `String.drop`, as a `String`. -/
def dropS (s : String) (n : Nat) : String := (s.drop n).toString

/-- What the driver should produce. -/
inductive Mode where
  /-- `-E`: preprocess only. Also used for `-M`/`-MM`. -/
  | preprocess
  /-- `-S`: assembly text. -/
  | assemble
  /-- `-c`: relocatable objects. -/
  | compile
  /-- No mode flag: link an executable. -/
  | link
  deriving Repr, BEq, Inhabited

/-- GCC's precedence between mode flags, regardless of order: `-E` over
`-S` over `-c`. -/
def Mode.rank : Mode → Nat
  | .preprocess => 3 | .assemble => 2 | .compile => 1 | .link => 0

def Mode.combine (a b : Mode) : Mode := if b.rank > a.rank then b else a

/-- The language of an input, from `-x` or the file suffix. -/
inductive Lang where
  | c | cpp_output | asm | asmCpp | object | archive | sharedObject
  /-- A milestone-1 hand-built AST from the fixture registry. -/
  | fixture
  deriving Repr, BEq, Inhabited

structure Input where
  path : String
  lang : Lang
  deriving Repr, BEq, Inhabited

/-- One element of the ordered link line. -/
inductive LinkItem where
  | input (i : Input)
  /-- A raw argument for the link step (`-l`, `-L`, `-Wl,`, …), verbatim. -/
  | arg (a : String)
  deriving Repr, BEq, Inhabited

/-- Informational queries, answered without compiling. -/
inductive Query where
  | version | dumpversion | dumpmachine
  | printFileName (f : String) | printProgName (p : String)
  deriving Repr, BEq, Inhabited

structure Options where
  mode : Mode := .link
  output : Option String := none
  /-- Inputs and link arguments, in command-line order. -/
  items : Array LinkItem := #[]
  /-- Preprocessor arguments (`-I`, `-D`, `-U`, `-include`, `-Wp,`, `-M…`), in order. -/
  cppArgs : Array String := #[]
  optLevel : String := "0"
  debug : Bool := false
  std : Option String := none
  queries : Array Query := #[]
  /-- `--time-report=FILE`: append per-pass timings as JSON lines. -/
  timeReport : Option String := none
  /-- `-M` or `-MM` was given (dependency output instead of preprocessing). -/
  depsOnly : Bool := false
  verbose : Bool := false
  /-- `-fsyntax-only`: check the C inputs (here: elaborate them and check
  them against the current language slice) and produce no output. -/
  syntaxOnly : Bool := false
  /-- Flags that change the host preprocessor's predefined macros or its
  diagnostics (`-O…`, `-fpie`/`-fno-pie`, `-W…`, `-w`, `-pedantic…`),
  forwarded to every preprocessing step. -/
  cppFlags : Array String := #[]
  deriving Repr, Inhabited

def Options.inputs (o : Options) : Array Input :=
  o.items.filterMap fun | .input i => some i | .arg _ => none

/-- Suffixes GCC would compile as some other source language. Passing such
a file on would let the host compiler build it, so the driver rejects it. -/
def foreignSourceSuffixes : List String :=
  [".cc", ".cp", ".cxx", ".cpp", ".CPP", ".c++", ".C", ".ii", ".m", ".mi", ".mm", ".M", ".mii",
   ".h", ".hh", ".H", ".hp", ".hxx", ".hpp", ".HPP", ".h++", ".tcc",
   ".f", ".for", ".ftn", ".F", ".FOR", ".fpp", ".FPP", ".FTN",
   ".f90", ".f95", ".f03", ".f08", ".F90", ".F95", ".F03", ".F08",
   ".go", ".d", ".di", ".dd", ".ads", ".adb", ".sx", ".D", ".rs", ".m2", ".mod", ".def"]

def isForeignSource (p : String) : Bool := foreignSourceSuffixes.any fun s => p.endsWith s

/-- Classify an input file by suffix, as GCC does. -/
def langOfPath (p : String) : Lang :=
  if p.endsWith ".c" then .c
  else if p.endsWith ".i" then .cpp_output
  else if p.endsWith ".s" then .asm
  else if p.endsWith ".S" then .asmCpp
  else if p.endsWith ".a" then .archive
  else if p.endsWith ".so" || (p.splitOn ".so.").length > 1 then .sharedObject
  else .object

def langOfX : String → Except String (Option Lang)
  | "c" => pure (some .c)
  | "cpp-output" => pure (some .cpp_output)
  | "assembler" => pure (some .asm)
  | "assembler-with-cpp" => pure (some .asmCpp)
  | "none" => pure none
  | l => throw s!"lean-cc: language '{l}' not supported (supported: c, cpp-output, assembler, assembler-with-cpp, none)"

/-- Flags that do not change the semantics of generated code. -/
def ignoredFlag (a : String) : Bool :=
  (a.startsWith "-W" && !a.startsWith "-Wl," && !a.startsWith "-Wp," && !a.startsWith "-Wa,")
  || a == "-pipe" || a == "-m64" || a == "-w" || a == "-pedantic" || a == "-pedantic-errors"
  || a.startsWith "-fdiagnostics-" || a == "-fno-diagnostics-color"
  || a == "-ffunction-sections" || a == "-fdata-sections"
  || a == "-fpie" || a == "-fPIE" || a == "-fno-pic" || a == "-fno-PIC"
  || a == "-fno-pie" || a == "-fno-PIE"
  || a == "-fno-common" || a == "-fvisibility=default"
  -- The compiler never exploits type-based aliasing, so these are no-ops.
  || a == "-fstrict-aliasing" || a == "-fno-strict-aliasing"

/-- Flags with no effect on generated code that do affect the host
preprocessor (predefined macros such as `__PIE__`, or whether a `#warning`
fails), so they are forwarded to it. -/
def forwardedToCpp (a : String) : Bool :=
  (a.startsWith "-W" && !a.startsWith "-Wl," && !a.startsWith "-Wp," && !a.startsWith "-Wa,")
  || a == "-w" || a == "-pedantic" || a == "-pedantic-errors"
  || a == "-fpie" || a == "-fPIE" || a == "-fno-pie" || a == "-fno-PIE"
  || a == "-fno-pic" || a == "-fno-PIC"

/-- C dialects accepted by `-std=`. They are passed to the frontend. -/
def knownStd : List String :=
  ["c99", "c11", "c17", "c18", "c2x", "c23", "gnu99", "gnu11", "gnu17", "gnu18", "gnu2x", "gnu23",
   "iso9899:1999", "iso9899:2011", "iso9899:2017", "iso9899:2018"]

/-- Split the contents of a GCC response file into arguments: whitespace
separates, single and double quotes group, backslash escapes one
character. -/
def splitResponse (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut nonEmpty := false
  let mut quote : Option Char := none
  let mut esc := false
  for ch in s.toList do
    if esc then
      cur := cur.push ch; nonEmpty := true; esc := false
    else if ch == '\\' then
      esc := true
    else match quote with
      | some q =>
        if ch == q then quote := none else cur := cur.push ch
      | none =>
        if ch == '\'' || ch == '"' then
          quote := some ch; nonEmpty := true
        else if ch.isWhitespace then
          if nonEmpty then out := out.push cur
          cur := ""; nonEmpty := false
        else
          cur := cur.push ch; nonEmpty := true
  if nonEmpty then out := out.push cur
  return out

/-- Flags taking a separate argument (or joined, for the first group). -/
def cppJoinable : List String := ["-I", "-D", "-U", "-isystem", "-iquote", "-idirafter"]

/-- Parse already-expanded arguments. -/
def parse (args : List String) : Except String Options := go args {} none
where
  go : List String → Options → Option Lang → Except String Options
  | [], o, _ => pure o
  | a :: rest, o, xl =>
    let next (o : Options) := go rest o xl
    let needArg (k : String → Options) : Except String Options :=
      match rest with
      | v :: rest' => go rest' (k v) xl
      | [] => throw s!"lean-cc: missing argument to '{a}'"
    if a == "-E" then next { o with mode := o.mode.combine .preprocess }
    else if a == "-S" then next { o with mode := o.mode.combine .assemble }
    else if a == "-c" then next { o with mode := o.mode.combine .compile }
    else if a == "-o" then needArg fun v => { o with output := some v }
    else if a.startsWith "-o" && a.length > 2 then next { o with output := some (dropS a 2) }
    else if a == "-x" then
      match rest with
      | v :: rest' => do let l ← langOfX v; go rest' o l
      | [] => throw "lean-cc: missing argument to '-x'"
    else if a.startsWith "-x" && a.length > 2 then do
      let l ← langOfX (dropS a 2); go rest o l
    else if a == "-v" then next { o with verbose := true }
    else if a == "-fsyntax-only" then next { o with syntaxOnly := true }
    else if a == "--version" then next { o with queries := o.queries.push .version }
    else if a == "-dumpversion" then next { o with queries := o.queries.push .dumpversion }
    else if a == "-dumpmachine" then next { o with queries := o.queries.push .dumpmachine }
    else if a.startsWith "-print-file-name=" then
      next { o with queries := o.queries.push (.printFileName (dropS a "-print-file-name=".length)) }
    else if a.startsWith "-print-prog-name=" then
      next { o with queries := o.queries.push (.printProgName (dropS a "-print-prog-name=".length)) }
    else if a.startsWith "--time-report=" then
      next { o with timeReport := some (dropS a "--time-report=".length) }
    else if a.startsWith "--fixture=" then
      next { o with items := o.items.push (.input ⟨dropS a "--fixture=".length, .fixture⟩) }
    -- Preprocessor.
    else if cppJoinable.contains a || a == "-include" || a == "-imacros" then
      needArg fun v => { o with cppArgs := o.cppArgs ++ #[a, v] }
    else if cppJoinable.any (fun p => a.startsWith p && a.length > p.length) then
      next { o with cppArgs := o.cppArgs.push a }
    else if a.startsWith "-Wp," then next { o with cppArgs := o.cppArgs.push a }
    else if a == "-M" || a == "-MM" then
      next { o with cppArgs := o.cppArgs.push a, depsOnly := true }
    else if a == "-MD" || a == "-MMD" || a == "-MP" then next { o with cppArgs := o.cppArgs.push a }
    else if a == "-MF" || a == "-MT" || a == "-MQ" then
      needArg fun v => { o with cppArgs := o.cppArgs ++ #[a, v] }
    else if (a.startsWith "-MF" || a.startsWith "-MT" || a.startsWith "-MQ") && a.length > 3 then
      next { o with cppArgs := o.cppArgs ++ #[(a.take 3).toString, dropS a 3] }
    else if a == "-pthread" then
      next { o with cppArgs := o.cppArgs.push a, items := o.items.push (.arg a) }
    -- Link.
    else if a == "-l" || a == "-L" then
      needArg fun v => { o with items := o.items.push (.arg (a ++ v)) }
    else if a.startsWith "-l" || a.startsWith "-L" || a.startsWith "-Wl," then
      next { o with items := o.items.push (.arg a) }
    else if a == "-Xlinker" then
      needArg fun v => { o with items := o.items ++ #[.arg "-Xlinker", .arg v] }
    else if a == "-static" || a == "-pie" || a == "-no-pie" then
      next { o with items := o.items.push (.arg a) }
    -- Code generation.
    else if a == "-O" then next { o with optLevel := "1", cppFlags := o.cppFlags.push a }
    else if a.startsWith "-O" then
      let l := dropS a 2
      if ["0", "1", "2", "s", "g"].contains l then next { o with optLevel := l, cppFlags := o.cppFlags.push a }
      else throw s!"lean-cc: unsupported optimisation level '{a}'"
    else if a == "-g" || a == "-g0" || a == "-g1" || a == "-g2" || a == "-g3" || a == "-ggdb" then
      next { o with debug := a != "-g0" }
    else if a.startsWith "-std=" then
      let s := dropS a 5
      if knownStd.contains s then next { o with std := some s }
      else throw s!"lean-cc: unsupported dialect '{a}'"
    else if forwardedToCpp a then next { o with cppFlags := o.cppFlags.push a }
    else if ignoredFlag a then next o
    else if a == "-shared" || a == "-fpic" || a == "-fPIC" then
      throw s!"lean-cc: '{a}' is not supported yet (shared libraries arrive in milestone 6)"
    else if a == "-" then throw "lean-cc: reading from standard input is not supported"
    else if a.startsWith "-" then
      throw s!"lean-cc: unsupported option '{a}' (rejected because it may change semantics)"
    else if xl.isNone && isForeignSource a then
      throw s!"lean-cc: {a}: unsupported source language"
    else
      let lang := xl.getD (langOfPath a)
      next { o with items := o.items.push (.input ⟨a, lang⟩) }

end Driver
