/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Flags

/-!
# `lean-cc` command-line parsing

Pure parsing of a GCC-compatible command line into `Options`. The driver
is part of the trusted base (PLAN.md, *The correctness theorems*), so the
rules here are kept explicit:

* flags that do not affect the semantics of the generated code are
  accepted and recorded (`Driver.classify`, in `Driver/Flags.lean`);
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
  /-- `-dumpfullversion`. -/
  | dumpfullversion
  /-- `--help`. -/
  | help
  /-- Another `-print-…` query about the host toolchain's installation
  (`-print-search-dirs`, `-print-libgcc-file-name`, …), answered by the host
  gcc, which performs the link and so owns those files. -/
  | printHost (flag : String)
  deriving Repr, BEq, Inhabited

structure Options where
  mode : Mode := .link
  output : Option String := none
  /-- Inputs and link arguments, in command-line order. -/
  items : Array LinkItem := #[]
  /-- Preprocessor arguments (`-I`, `-D`, `-U`, `-include`, `-Wp,`, `-M…`), in order. -/
  cppArgs : Array String := #[]
  std : Option String := none
  queries : Array Query := #[]
  /-- `--time-report=FILE`: append per-pass timings as JSON lines. -/
  timeReport : Option String := none
  /-- `-M` or `-MM` was given (dependency output instead of preprocessing). -/
  depsOnly : Bool := false
  verbose : Bool := false
  /-- Flags that change the host preprocessor's predefined macros or its
  diagnostics (`-O…`, `-fpie`/`-fno-pie`, `-W…`, `-w`, `-pedantic…`),
  forwarded to every preprocessing step. -/
  cppFlags : Array String := #[]
  /-- Code-generation settings recorded from the flags (`Driver/Flags.lean`). -/
  codegen : Codegen := {}
  /-- Dependency-file options (`-M`, `-MM`, `-MD`, `-MMD`, `-MF`, `-MT`,
  `-MQ`, `-MP`, `-MG`), in order. -/
  depArgs : Array String := #[]
  /-- Options that change only the text `-E` writes (`-dM`, `-dD`, `-dN`,
  `-dI`, `-dU`, `-C`, `-CC`, `-P`, `-H`); used only with `-E`. -/
  cppOutArgs : Array String := #[]
  /-- Assembler options (`-Wa,…`, `-Xassembler …`), as given. -/
  asmArgs : Array String := #[]
  /-- `-###`: print the steps, run nothing. -/
  dryRun : Bool := false
  /-- `-save-temps` (`cwd`) or `-save-temps=obj`. -/
  saveTemps : Option String := none
  /-- The input `-` (standard input) was given without `-x`. -/
  stdinNoLang : Bool := false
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

/-- Preprocessor flags taking a separate argument only. -/
def cppSeparate : List String :=
  ["-include", "-imacros", "-iprefix", "-iwithprefix", "-iwithprefixbefore", "-isysroot",
   "-imultilib"]

/-- GNU ld options whose operand is the next word (without their leading
dashes; ld accepts the long ones with one dash or two). Used to tell an
option from an operand: in `-Wl,-Map,-shared`, `-shared` is a file name. -/
def ldSeparateOperand : List String :=
  ["a", "A", "b", "c", "e", "f", "F", "h", "I", "l", "L", "m", "o", "P", "R", "T", "u", "y",
   "Y", "z", "dT", "architecture", "format", "mri-script", "dependency-file", "entry",
   "auxiliary", "filter", "gpsize", "soname", "dynamic-linker", "library", "library-path",
   "output", "out-implib", "plugin", "plugin-opt", "just-symbols", "remap-inputs-file",
   "remap-inputs", "script", "default-script", "undefined", "require-defined",
   "trace-symbol", "assert", "defsym", "fini", "init", "Map", "oformat",
   "retain-symbols-file", "rpath", "rpath-link", "sort-section", "section-ordering-file",
   "spare-dynamic-tags", "task-link", "section-start", "Tbss", "Tdata", "Ttext",
   "Ttext-segment", "Trodata-segment", "Tldata-segment", "version-script",
   "version-exports-section", "dynamic-list", "export-dynamic-symbol",
   "export-dynamic-symbol-list", "wrap", "ignore-unresolved-symbol", "error-handling-script",
   "audit", "depaudit", "exclude-libs", "build-id-dir"]

/-- The words the linker sees from the link items, in order, each with
the command-line argument it came from: the words of `-Wl,…`, the operand
of `-Xlinker`, and every other item (inputs, `-l`, …) as one word, since
the linker sees those too and an option may take one as its operand. -/
def linkerWords (items : Array LinkItem) : List (String × String) := Id.run do
  let mut ws : Array (String × String) := #[]
  let mut prevX := false
  for it in items do
    match it with
    | .input i => ws := ws.push (i.path, i.path); prevX := false
    | .arg a =>
      if prevX then ws := ws.push (a, s!"-Xlinker {a}"); prevX := false
      else if a == "-Xlinker" then prevX := true
      else if a.startsWith "-Wl," then
        ws := ws ++ ((dropS a 4).splitOn ",").toArray.map (·, a)
      else ws := ws.push (a, a)
  return ws.toList

/-- The first linker option, read with GNU ld's operand boundaries, that
asks for a shared object (`-shared`, `--shared`, `-Bshareable`, or `-G`
without a numeric small-data size), with the argument it came from. -/
def linkerAsksShared : List (String × String) → Option String
  | [] => none
  | (w, src) :: rest =>
    let name := if w.startsWith "--" then dropS w 2 else if w.startsWith "-" then dropS w 1 else ""
    if name == "shared" || name == "Bshareable" then some src
    else if w == "-G" then
      match rest with
      | (v, _) :: rest' => if v.toNat?.isSome then linkerAsksShared rest' else some src
      | [] => some src
    else if !name.isEmpty && ldSeparateOperand.contains name then
      match rest with
      | _ :: rest' => linkerAsksShared rest'
      | [] => none
    else linkerAsksShared rest

/-- Assembler options that change the target's ELF class or ABI, which
would override the fixed x86-64 System V target. -/
def asmChangesTarget (w : String) : Bool := w == "--32" || w == "--x32"

/-- Link-line flags taken verbatim, in order. -/
def linkWords : List String :=
  ["-static", "-pie", "-no-pie", "-rdynamic", "-s", "-r", "-nostdlib", "-nostartfiles",
   "-nodefaultlibs", "-nolibc", "-static-libgcc", "-shared-libgcc", "-fuse-linker-plugin",
   "-fno-use-linker-plugin", "-flto", "-fno-lto"]

/-- Parse already-expanded arguments. -/
def parse (args : List String) : Except String Options := do
  let o ← go args {} none
  if let some src := linkerAsksShared (linkerWords o.items) then throw (rejectMsg src whyPic)
  return o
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
    else if cppJoinable.contains a || cppSeparate.contains a then
      needArg fun v => { o with cppArgs := o.cppArgs ++ #[a, v] }
    else if cppJoinable.any (fun p => a.startsWith p && a.length > p.length) then
      next { o with cppArgs := o.cppArgs.push a }
    else if a.startsWith "-Wp," || a == "-nostdinc" || a == "-undef" || a == "-trigraphs" then
      next { o with cppArgs := o.cppArgs.push a }
    else if a == "-Xpreprocessor" then
      needArg fun v => { o with cppArgs := o.cppArgs ++ #[a, v] }
    else if a == "-traditional" || a == "-traditional-cpp" || a == "-ansi" then
      throw (rejectMsg a "lean-c-frontend accepts the C11, C17 and C23 dialects and their GNU forms (-std=)")
    -- Text of `-E` output only.
    else if ["-dM", "-dD", "-dN", "-dI", "-dU", "-C", "-CC", "-P", "-H"].contains a then
      next { o with cppOutArgs := o.cppOutArgs.push a }
    -- Dependency files.
    else if a == "-M" || a == "-MM" then
      next { o with depArgs := o.depArgs.push a, depsOnly := true }
    else if a == "-MD" || a == "-MMD" || a == "-MP" || a == "-MG" then
      next { o with depArgs := o.depArgs.push a }
    else if a == "-MF" || a == "-MT" || a == "-MQ" then
      needArg fun v => { o with depArgs := o.depArgs ++ #[a, v] }
    else if (a.startsWith "-MF" || a.startsWith "-MT" || a.startsWith "-MQ") && a.length > 3 then
      next { o with depArgs := o.depArgs ++ #[(a.take 3).toString, dropS a 3] }
    else if a == "-pthread" then
      next { o with cppArgs := o.cppArgs.push a, items := o.items.push (.arg a) }
    -- Both the host preprocessor and the link step: sysroot and program prefix.
    else if a == "--sysroot" || a == "-B" then
      needArg fun v =>
        let w := if a == "-B" then "-B" ++ v else "--sysroot=" ++ v
        { o with cppArgs := o.cppArgs.push w, items := o.items.push (.arg w) }
    else if a.startsWith "--sysroot=" || (a.startsWith "-B" && a.length > 2) then
      next { o with cppArgs := o.cppArgs.push a, items := o.items.push (.arg a) }
    -- Assembler.
    else if a.startsWith "-Wa," then
      if ((dropS a 4).splitOn ",").any asmChangesTarget then throw (rejectMsg a whyAbi)
      else next { o with asmArgs := o.asmArgs.push a }
    else if a == "-Xassembler" && (rest.head?.map asmChangesTarget).getD false then
      throw (rejectMsg s!"-Xassembler {rest.head!}" whyAbi)
    else if a == "-Xassembler" then
      needArg fun v => { o with asmArgs := o.asmArgs ++ #["-Xassembler", v] }
    -- Driver behaviour.
    else if a == "-###" then next { o with dryRun := true }
    else if a == "--verbose" then next { o with verbose := true }
    else if a == "-pipe" then next o
    else if a == "-save-temps" || a == "-save-temps=cwd" then next { o with saveTemps := some "cwd" }
    else if a == "-save-temps=obj" then next { o with saveTemps := some "obj" }
    else if a == "-dumpfullversion" then next { o with queries := o.queries.push .dumpfullversion }
    else if a == "--help" then next { o with queries := o.queries.push .help }
    else if ["-print-search-dirs", "-print-libgcc-file-name", "-print-multi-directory",
             "-print-multi-lib", "-print-multi-os-directory", "-print-multiarch",
             "-print-sysroot", "-print-sysroot-headers-suffix"].contains a then
      next { o with queries := o.queries.push (.printHost a) }
    -- Link.
    else if a == "-shared" || a == "-symbolic" || a == "-static-pie" then
      throw (rejectMsg a whyPic)
    else if a == "-l" || a == "-L" then
      needArg fun v => { o with items := o.items.push (.arg (a ++ v)) }
    else if a.startsWith "-l" || a.startsWith "-L" || a.startsWith "-Wl," then
      next { o with items := o.items.push (.arg a) }
    else if a == "-Xlinker" then
      match rest with
      | v :: rest' => go rest' { o with items := o.items ++ #[.arg "-Xlinker", .arg v] } xl
      | [] => throw s!"lean-cc: missing argument to '{a}'"
    else if a == "-T" || a == "-u" || a == "-z" then
      needArg fun v => { o with items := o.items ++ #[.arg a, .arg v] }
    else if linkWords.contains a || a.startsWith "-flto" || a.startsWith "-fuse-ld=" then
      next { o with items := o.items.push (.arg a) }
    else if a == "--param" then
      needArg fun v => { o with codegen := { o.codegen with tuning := o.codegen.tuning.push s!"--param={v}" },
                                cppFlags := o.cppFlags.push s!"--param={v}" }
    else if a.startsWith "-std=" then
      let s := dropS a 5
      if knownStd.contains s then next { o with std := some s }
      else throw s!"lean-cc: unsupported dialect '{a}'"
    -- Code generation, warnings and machine flags (`Driver/Flags.lean`).
    else match classify a with
    | .accept f => next { o with codegen := f o.codegen, cppFlags := o.cppFlags.push a }
    | .reject msg => throw msg
    | .other =>
    if a == "-" then
      match xl with
      | some l => next { o with items := o.items.push (.input ⟨a, l⟩) }
      | none => next { o with items := o.items.push (.input ⟨a, .c⟩), stdinNoLang := true }
    else if a.startsWith "-" then
      throw s!"lean-cc: unsupported option '{a}' (rejected because it may change semantics)"
    else if xl.isNone && isForeignSource a then
      throw s!"lean-cc: {a}: unsupported source language"
    else
      let lang := xl.getD (langOfPath a)
      next { o with items := o.items.push (.input ⟨a, lang⟩) }

end Driver
