/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Flags

/-!
# The arguments of the host tools, read with their operands

`lean-cc` hands options to the host preprocessor (`-Wp,…`,
`-Xpreprocessor`), assembler (`-Wa,…`, `-Xassembler`) and linker
(`-Wl,…`, `-Xlinker`), and reads the command lines gcc itself plans
(`gcc -###`) to find every file a step writes. All of these are read with
one operand-aware model: a table of each tool's options and their arity
(`Arity`), and one parser (`parseArgs`) that consumes an option's operand
together with the option, separate or joined, so that an operand is never
taken for an option (`-MT -MF` names the target `-MF`) and an option is
never missed in a joined spelling (`-MFfile`, `--MD=file`).

The tables have two uses:
* **forwarded** words (the user's `-Wp,`/`-Wa,`/`-Wl,` words) are
  validated: a word the model cannot classify is refused, not guessed; so
  are forwarded response files (`@file`), which the tool would expand
  after the driver's checks, and options that change the target;
* **planned** command lines (from `gcc -###`) are read for the files they
  write (`Spec.writes`); there an unknown word is a flag, because every
  word in them comes from options the driver has already validated.
-/

namespace Driver

/-- How an option takes its operand. -/
inductive Arity where
  /-- No operand. -/
  | flag
  /-- The next word (`-MD FILE`). -/
  | sep
  /-- The next word, or joined to the name (`-MF FILE`, `-MFFILE`). -/
  | sepOrJoined
  /-- Joined only (`-lNAME`); the name alone takes the next word too. -/
  | joined
  /-- `--name=VALUE` only. -/
  | eq
  /-- The next word, or after `=` (`--MD FILE`, `--MD=FILE`). -/
  | sepOrEq
  /-- No operand, or one after `=` (`--build-id`, `--build-id=sha1`). -/
  | flagOrEq
  deriving Repr, BEq, Inhabited

/-- One option of a tool. -/
structure Spec where
  name : String
  arity : Arity
  /-- The operand is a file the tool writes. -/
  writes : Bool := false
  /-- May the user forward it? (`-o` given to the assembler or linker
  behind gcc's back, for example, may not.) -/
  forward : Bool := true
  deriving Repr, Inhabited

/-- One argument as the tool reads it. `words` are the command-line words
it was made of. -/
inductive Arg where
  | opt (spec : Spec) (value : Option String) (words : List String)
  | operand (w : String)
  deriving Repr, Inhabited

def Arg.name? : Arg → Option String
  | .opt s _ _ => some s.name
  | .operand _ => none

def Arg.value? : Arg → Option String
  | .opt _ v _ => v
  | .operand _ => none

/-- The words of an argument, as given. -/
def Arg.words : Arg → List String
  | .opt _ _ ws => ws
  | .operand w => [w]

private def drop'' (s : String) (n : Nat) : String := (s.drop n).toString

/-- A long option of a tool that reads long options with one dash or two
(`getopt_long_only`: GNU `as` and `ld`): both spellings. -/
def long (name : String) (arity : Arity) (writes : Bool := false) (forward : Bool := true) : List Spec :=
  [⟨"-" ++ name, arity, writes, forward⟩, ⟨"--" ++ name, arity, writes, forward⟩]

/-- What to do with a word that no spec classifies. -/
inductive Unknown where
  /-- Refuse it (a forwarded position). -/
  | refuse
  /-- Take it as a flag (a command line gcc planned from validated options). -/
  | asFlag
  deriving BEq

/-- Read `ws` with `table`. An operand-taking option at the very end takes
no operand (gcc places further words after a forwarded one). Exact names
win over joined spellings, and a longer joined name over a shorter. `pre`
classifies a word before the table (special cases of a tool), returning
the argument and how many words it took. -/
def parseArgs (table : List Spec) (unknown : Unknown)
    (pre : String → List String → Option (Except String (Arg × Nat)) := fun _ _ => none)
    (ws : List String) : Except String (List Arg) :=
  go ws.length ws
where
  go : Nat → List String → Except String (List Arg)
  | 0, _ => pure []
  | _, [] => pure []
  | n + 1, w :: rest => do
    if let some r := pre w rest then
      let (a, k) ← r
      return a :: (← go n (rest.drop (k - 1)))
    if !w.startsWith "-" || w == "-" then return .operand w :: (← go n rest)
    match table.find? (·.name == w) with
    | some s =>
      match s.arity with
      | .sep | .sepOrJoined | .sepOrEq | .joined =>
        match rest with
        | v :: rest' => return .opt s (some v) [w, v] :: (← go n rest')
        | [] => return [.opt s none [w]]
      | _ => return .opt s none [w] :: (← go n rest)
    | none =>
      let joinedSpecs := table.filter fun s =>
        (s.arity == .sepOrJoined || s.arity == .joined) && w.startsWith s.name
      let eqSpecs := table.filter fun s =>
        (s.arity == .eq || s.arity == .sepOrEq || s.arity == .flagOrEq) && w.startsWith (s.name ++ "=")
      let best (l : List Spec) := l.foldl (fun (b : Option Spec) s =>
        match b with | some b => if s.name.length > b.name.length then some s else some b | none => some s) none
      match best eqSpecs, best joinedSpecs with
      | some s, _ => return .opt s (some (drop'' w (s.name.length + 1))) [w] :: (← go n rest)
      | none, some s => return .opt s (some (drop'' w s.name.length)) [w] :: (← go n rest)
      | none, none =>
        if unknown == .refuse then throw w
        return .opt ⟨w, .flag, false, true⟩ none [w] :: (← go n rest)

/-! ## The preprocessor (`cc1 -E`) -/

/-- The preprocessor's options taking an operand, as `cc1` reads them. -/
def cppTable : List Spec :=
  (["-D", "-U", "-I", "-A", "-MT", "-MQ", "-isystem", "-iquote", "-idirafter", "-iprefix",
    "-iwithprefix", "-iwithprefixbefore", "-isysroot", "-imultilib", "-imultiarch"].map
      (⟨·, .sepOrJoined, false, true⟩)) ++
  [⟨"-MF", .sepOrJoined, true, true⟩, ⟨"-MD", .sep, true, true⟩, ⟨"-MMD", .sep, true, true⟩,
   ⟨"-o", .sepOrJoined, true, false⟩] ++
  (["-include", "-imacros"].map (⟨·, .sep, false, true⟩)) ++
  -- Generated by gcc only.
  (["-dumpbase", "-dumpbase-ext", "-dumpdir", "-auxbase", "-auxbase-strip", "--param"].map
      (⟨·, .sep, false, false⟩)) ++
  (["-M", "-MM", "-MG", "-MP", "-P", "-C", "-CC", "-H", "-dM", "-dD", "-dN", "-dI", "-dU",
    "-nostdinc", "-undef", "-trigraphs"].map (⟨·, .flag, false, true⟩)) ++
  (["-E", "-quiet", "-lang-asm", "-fpch-preprocess"].map (⟨·, .flag, false, false⟩))

/-- Read the words forwarded to the preprocessor (`-Wp,`, `-Xpreprocessor`).
Besides the preprocessor's own options, the single-word flags of the
catalogue (`-f…`, `-m…`, `-W…`, `-O…`, `-std=`) are judged as on the
command line: so `-Xpreprocessor -m32` is refused like `-m32`. Anything
else, and a response file, is refused. `src` gives, for each word, the
argument it came from. -/
def parseCppForwarded (ws : List (String × String)) : Except String (List Arg) := do
  let srcOf (w : String) := ((ws.find? (·.1 == w)).map (·.2)).getD w
  for (w, src) in ws do
    if w.startsWith "@" then
      throw (rejectMsg src "a response file forwarded to a host tool would be read after lean-cc's checks")
  let pre (w : String) (_ : List String) : Option (Except String (Arg × Nat)) :=
    if w.startsWith "-std=" then some (pure (.opt ⟨w, .flag, false, true⟩ none [w], 1))
    else if (cppTable.any fun s => s.name == w || ((s.arity == .sepOrJoined) && w.startsWith s.name)) then none
    else match classify w with
      | .accept _ => some (pure (.opt ⟨w, .flag, false, true⟩ none [w], 1))
      | .reject msg => some (throw (msg.replace s!"'{w}'" s!"'{srcOf w}'"))
      | .other => none
  match parseArgs (cppTable.filter (·.forward)) .refuse pre (ws.map (·.1)) with
  | .ok as => pure as
  | .error w =>
    if w.startsWith "lean-cc: " then throw w
    else throw s!"lean-cc: unsupported option '{w}' forwarded to the preprocessor in '{srcOf w}' (rejected because it may change semantics)"

/-! ## The assembler (GNU `as`) -/

/-- Could GNU `as` read this word as a switch of target or ABI? Its option
parser is `getopt_long_only`, so a long option may have one dash or two
and be abbreviated: any non-empty prefix of `32`, `x32` or `64` (`-3`,
`--x`, `-64`, …) selects an ELF class. All are refused, `--64` included:
the target is fixed, so the assembler is never asked to choose one. -/
def asmChangesTarget (w : String) : Bool :=
  let name := if w.startsWith "--" then drop'' w 2 else if w.startsWith "-" then drop'' w 1 else ""
  !name.isEmpty && ("32".startsWith name || "x32".startsWith name || "64".startsWith name)

/-- The options of GNU `as` (x86-64) that a build may pass, and those gcc
gives it. -/
def asTable : List Spec :=
  (["noexecstack", "execstack", "fatal-warnings", "warn", "no-warn", "gen-debug", "gdwarf-2",
    "gdwarf-3", "gdwarf-4", "gdwarf-5", "gdwarf-sections", "gstabs", "gstabs+", "keep-locals",
    "statistics", "strip-local-absolute", "sectname-subst", "reduce-memory-overheads",
    "nocompress-debug-sections", "no-pad-sections", "divide", "mnaked-reg", "mno-naked-reg",
    "msse2avx", "mindex-reg", "mno-index-reg", "mamd64", "mintel64", "mshared",
    "mrelax-relocations=yes", "mrelax-relocations=no", "version"].flatMap (long · .flag)) ++
  (["compress-debug-sections", "gdwarf-cie-version", "size-check", "elf-stt-common",
    "generate-missing-build-notes", "hash-size", "msse-check", "moperand-check", "mavxscalar",
    "mevexlig", "mevexwig", "mevexrcig", "mmnemonic", "msyntax", "mx86-used-note", "mtune",
    "march", "listing-lhs-width", "listing-lhs-width2", "listing-rhs-width",
    "listing-cont-lines", "debug-prefix-map"].flatMap (long · .flagOrEq)) ++
  (["-g", "-W", "-w", "-R", "-Z", "-L", "-J", "-K", "-v", "-D", "-O", "-O0", "-O1", "-O2",
    "-Os"].map (⟨·, .flag, false, true⟩)) ++
  [⟨"-I", .sepOrJoined, false, true⟩] ++ long "defsym" .sepOrEq ++
  long "MD" .sepOrEq true ++ [⟨"-o", .sepOrJoined, true, false⟩]

/-- The assembler's listing options, `-a[cdghlmns]*[=FILE]`: the argument,
with the file it writes if any. -/
def asListing (w : String) : Option Arg :=
  if !w.startsWith "-a" || w.startsWith "--" then none else
    let body := drop'' w 2
    let (letters, file) := match body.splitOn "=" with
      | [l] => (l, none)
      | l :: rest => (l, some ("=".intercalate rest))
      | [] => ("", none)
    if letters.toList.all fun c => "cdghlmns".toList.contains c then
      some (.opt ⟨"-a", .flag, file.isSome, true⟩ file [w])
    else none

def asPre (w : String) (_ : List String) : Option (Except String (Arg × Nat)) :=
  (asListing w).map fun a => pure (a, 1)

/-- Read the words forwarded to the assembler (`-Wa,`, `-Xassembler`),
with the argument each came from: a target switch, a response file and
any word the model does not classify are refused. -/
def parseAsmForwarded (ws : List (String × String)) : Except String (List Arg) := do
  let srcOf (w : String) := ((ws.find? (·.1 == w)).map (·.2)).getD w
  for (w, src) in ws do
    if w.startsWith "@" then
      throw (rejectMsg src "a response file forwarded to a host tool would be read after lean-cc's checks")
    if asmChangesTarget w then throw (rejectMsg src whyAbi)
  match parseArgs (asTable.filter (·.forward)) .refuse asPre (ws.map (·.1)) with
  | .ok as => pure as
  | .error w => throw s!"lean-cc: unsupported assembler option '{w}' in '{srcOf w}' (rejected because it may change semantics)"

/-! ## The linker (GNU `ld`) -/

/-- GNU ld reads long options with one dash or two, and accepts any
unambiguous abbreviation (its option parser is `getopt_long_only`). The
spellings it reads as a request for a shared object: any abbreviation of
`shared` from `sh` on, or of `Bshareable` from `Bsh` on (`-s` alone is
`--strip-all`, `-B` and `-Bs` are ambiguous). -/
def ldAsksShared (w : String) : Bool :=
  let name := if w.startsWith "--" then drop'' w 2 else if w.startsWith "-" then drop'' w 1 else ""
  (name.length ≥ 2 && "shared".startsWith name) || (name.length ≥ 3 && "Bshareable".startsWith name)

/-- `strtoul`'s numbers, as GNU ld reads `-G`'s size: an optional sign,
then decimal digits, or `0x`/`0X` and hexadecimal digits. -/
def isLdNumber (s : String) : Bool :=
  let t := if s.startsWith "-" || s.startsWith "+" then drop'' s 1 else s
  if t.startsWith "0x" || t.startsWith "0X" then
    let h := drop'' t 2
    !h.isEmpty && h.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')
  else !t.isEmpty && t.toList.all Char.isDigit

/-- GNU ld options whose operand is the next word (without their leading
dashes). The single-letter ones also take it joined (`-lm`, `-znow`). -/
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

/-- GNU ld's options without an operand that builds pass (and that gcc
gives it). -/
def ldFlags : List String :=
  ["as-needed", "no-as-needed", "gc-sections", "no-gc-sections", "print-gc-sections",
   "no-print-gc-sections", "start-group", "end-group", "whole-archive", "no-whole-archive",
   "export-dynamic", "no-export-dynamic", "no-undefined", "Bsymbolic", "Bsymbolic-functions",
   "Bno-symbolic", "Bstatic", "Bdynamic", "static", "dy", "dn", "call_shared", "non_shared",
   "eh-frame-hdr", "no-eh-frame-hdr", "version", "strip-all", "strip-debug",
   "strip-discarded", "no-strip-discarded", "relax", "no-relax", "pie", "no-pie",
   "pic-executable", "relocatable", "emit-relocs", "discard-all", "discard-locals",
   "discard-none", "trace", "print-map", "cref", "stats", "warn-common", "warn-once",
   "fatal-warnings", "no-fatal-warnings", "allow-multiple-definition",
   "allow-shlib-undefined", "no-allow-shlib-undefined", "copy-dt-needed-entries",
   "no-copy-dt-needed-entries", "enable-new-dtags", "disable-new-dtags", "push-state",
   "pop-state", "no-warn-mismatch", "no-warn-search-mismatch", "error-unresolved-symbols",
   "warn-unresolved-symbols", "no-demangle", "no-dynamic-linker", "default-symver",
   "default-imported-symver", "no-keep-memory", "reduce-memory-overheads", "noinhibit-exec",
   "print-memory-usage", "nmagic", "omagic", "no-omagic", "warn-textrel", "no-warn-textrel",
   "undefined-version", "no-undefined-version", "warn-execstack", "no-warn-execstack",
   "error-execstack", "no-error-execstack", "warn-rwx-segments", "no-warn-rwx-segments",
   "error-rwx-segments", "no-error-rwx-segments", "dynamic-list-data", "gdb-index",
   "no-ld-generated-unwind-info", "ld-generated-unwind-info", "nostdlib", "no-add-needed",
   "add-needed", "check-sections", "no-check-sections", "accept-unknown-input-arch",
   "no-accept-unknown-input-arch", "no-define-common", "print-output-format",
   "print-sysroot", "traditional-format", "warn-constructors", "warn-multiple-gp",
   "warn-section-align", "warn-alternate-em", "ctf-variables", "no-ctf-variables",
   "print-map-discarded", "no-print-map-discarded", "print-map-locals",
   "no-print-map-locals", "enable-non-contiguous-regions",
   "enable-non-contiguous-regions-warnings", "force-group-allocation", "no-map-whole-files",
   "map-whole-files", "embedded-relocs", "disable-multiple-abs-defs", "Ur", "qmagic", "Qy",
   "EB", "EL", "dc", "dp", "help", "target-help", "no-warnings", "force-exe-suffix",
   "gc-keep-exported", "no-whole-archive", "dynamic-list-cpp-new",
   "dynamic-list-cpp-typeinfo", "flto"]

/-- GNU ld's table. -/
def ldTable : List Spec :=
  let writesOp := ["o", "output", "Map", "dependency-file", "out-implib"]
  (ldSeparateOperand.flatMap fun n =>
    let w := writesOp.contains n
    let fwd := n != "o" && n != "output" && n != "plugin" && n != "plugin-opt"
    if n.length == 1 then [⟨"-" ++ n, .sepOrJoined, w, fwd⟩]
    else long n .sepOrEq w fwd) ++
  ldFlags.flatMap (long · .flag) ++
  ["E", "M", "n", "N", "q", "r", "i", "s", "S", "t", "v", "V", "x", "X", "d", "O", "O0", "O1",
   "O2", "O3", "(", ")"].map (⟨"-" ++ ·, .flag, false, true⟩) ++
  (["build-id", "hash-style", "sort-common", "icf", "unresolved-symbols",
    "compress-debug-sections", "orphan-handling", "demangle", "verbose", "unique",
    "split-by-file", "split-by-reloc", "hash-size", "max-cache-size", "package-metadata",
    "ctf-share-types", "error-handling-script", "dynamic-list"].flatMap (long · .flagOrEq))

/-- The special case of ld's `-G`: a size from the next word if that is a
number (decimal or hexadecimal), else a request for a shared object;
joined (`-G0x10`), the size must be a number. A shared request is
`Except.error`. -/
def ldPre (w : String) (rest : List String) : Option (Except String (Arg × Nat)) :=
  if ldAsksShared w then some (throw w)
  else if w == "-G" then
    match rest with
    | v :: _ => if isLdNumber v then some (pure (.opt ⟨"-G", .sep, false, true⟩ (some v) [w, v], 2))
                else some (throw w)
    | [] => some (throw w)
  else if w.startsWith "-G" && !w.startsWith "--" then
    if isLdNumber (drop'' w 2) then some (pure (.opt ⟨"-G", .sep, false, true⟩ (some (drop'' w 2)) [w], 1))
    else some (throw w)
  else none

/-- Read the words the linker sees from the link items (the user's
forwarded words, in gcc's order, with the argument each came from): a
request for a shared object, a response file and any word the model does
not classify are refused. -/
def parseLdForwarded (ws : List (String × String)) : Except String (List Arg) := do
  let srcOf (w : String) := ((ws.find? (·.1 == w)).map (·.2)).getD w
  for (w, src) in ws do
    if w.startsWith "@" then
      throw (rejectMsg src "a response file forwarded to a host tool would be read after lean-cc's checks")
  match parseArgs (ldTable.filter (·.forward)) .refuse ldPre (ws.map (·.1)) with
  | .ok as => pure as
  | .error w =>
    if ldAsksShared w || w.startsWith "-G" then throw (rejectMsg (srcOf w) whyPic)
    else throw s!"lean-cc: unsupported linker option '{w}' in '{srcOf w}' (rejected because it may change semantics)"

/-! ## The gcc driver -/

/-- The gcc driver's options with an operand, as the steps lean-cc
composes use them, and its dependency options (where `-MD` and `-MMD` are
flags, unlike `cc1`'s). -/
def driverTable : List Spec :=
  [⟨"-o", .sepOrJoined, true, true⟩, ⟨"-MF", .sepOrJoined, true, true⟩,
   ⟨"-MT", .sepOrJoined, false, true⟩, ⟨"-MQ", .sepOrJoined, false, true⟩] ++
  (["-x", "-include", "-imacros", "-Xpreprocessor", "-Xassembler", "-Xlinker", "-T", "-u", "-z",
    "--param"].map (⟨·, .sep, false, true⟩)) ++
  (["-I", "-D", "-U", "-B", "-L", "-l", "-isystem", "-iquote", "-idirafter", "-iprefix",
    "-iwithprefix", "-iwithprefixbefore", "-isysroot", "-imultilib"].map (⟨·, .sepOrJoined, false, true⟩)) ++
  (["-M", "-MM", "-MD", "-MMD", "-MP", "-MG"].map (⟨·, .flag, false, true⟩))

/-- The files a gcc command line composed by lean-cc names as outputs
(`-o`, `-MF`), read with `driverTable`. -/
def driverWrites (args : List String) : List String :=
  match parseArgs driverTable .asFlag (fun _ _ => none) args with
  | .ok as => as.filterMap fun
      | .opt s (some v) _ => if s.writes then some v else none
      | _ => none
  | .error _ => []

/-! ## Command lines planned by gcc -/

/-- The files one command of `gcc -###` writes, read with the table of
the program it runs (`cc1`, `as`, `collect2`/`ld`): the operands of the
options marked `writes`, separate or joined. -/
def commandWrites : List String → List String
  | [] => []
  | prog :: args =>
    let base := (prog.splitOn "/").getLast!
    let parsed :=
      if base == "cc1" || base == "cpp" then parseArgs cppTable .asFlag (fun _ _ => none) args
      else if base == "as" || base.endsWith "-as" then parseArgs asTable .asFlag asPre args
      else if base == "collect2" || base == "ld" || base.startsWith "ld." || base.endsWith "-ld" then
        parseArgs ldTable .asFlag (fun _ _ => none) args
      else pure []
    match parsed with
    | .ok as => as.filterMap fun
        | .opt s (some v) _ => if s.writes then some v else none
        | _ => none
    | .error _ => []

end Driver
