/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Commons
import Driver.Frontend
import Driver.FnAddr
import Driver.UnitRecord
import Std.Async.System
import VerifiedCC.Compile.X64
import VerifiedCC.Target.ImageCheck
import VerifiedCCSpec.Target.X64.Open
-- Proved `@[csimp]` lemmas: the compiled `Open.ifaceOf` below runs `OpenFast.ifaceOfFast`.
import VerifiedCC.Target.OpenFast

/-!
# A C file through the verified pipeline

The driver compiles every C input with `Compile.compileUnit`, the function
both main theorems are about (`Driver/Main.lean`): lean-c-frontend and the
first-slice intake (`frontendSlice`), then `compileUnit` with a unit tag
derived from the file's name (`tagOf`), and the asm library's program
(`Obj.asm`) printed as GNU `as` source. A unit the compiler rejects
(`CompileError.rejected`: outside the source domain, such as `Bounds`)
or fails on (`CompileError.internal`, proved unreachable or owed,
docs/COMPLETENESS.md) gets a diagnostic (`errorMessage`) and a non-zero
exit, never a crash.

The same path serves `lean-cc --emit-c-unit=FILE.c [CODE-MODEL] [-O<level>] [-o OUT.s]`
(a C file compiled on its own, `compileC`) and `--check-image=IMAGE [-O<level>]
--c-unit=FILE.c`, each at its optimisation level (`Opts.optLevel`);
`CODE-MODEL` is one or more of `CheckImage.pieArgs`, the eight code-model
flags `-fpie`, `-fPIE`, `-fpic`, `-fPIC`, `-fno-pie`, `-fno-PIE`,
`-fno-pic` and `-fno-PIC`, the last of them winning (docs/DRIVER.md).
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
then `_` and the hash of the whole path in hexadecimal, the whole
sanitized (`sanitizeTag`, so that the stem `__vcc` gives `u___vcc_...`,
not the reserved prefix) (PR 21's third review), so that `a/io.c` and `b/io.c` get
different tags, and so different labels (`Open.localLabel`, the section
anchors), also when compiled by separate invocations (`lean-cc -c`).
Emission and the check derive it from the same resolved path. The
driver also makes the tags of one invocation distinct (`uniqueTag`: one
file given twice). -/
def tagOf (path : String) : String :=
  sanitizeTag ((System.FilePath.mk path).fileStem.getD "unit" ++ "_" ++ String.ofList (Nat.toDigits 16 (hash path).toNat))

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

/-- The code model of a compile at the effective PIE level `pie`
(`Options.pieLevel`, or a unit record's) and PIC level `pic`
(`Options.picLevel`, or the record's): `pie` at a PIE level above 0,
else `pic` at a PIC level above 0 (`-fpic`, `-fPIC`: the local aliases of
docs/design/CODE-MODELS.md, section 10, D1), else `nonPic`. -/
def codeModelOf (pie pic : Nat) : VerifiedAsm.CodeModel :=
  if pie != 0 then .pie else if pic != 0 then .pic else .nonPic

/-- Compile an elaborated unit with tag `tag`, under the profile `prof`,
the code model `cm` (the driver's `codeModelOf` of the compile's
levels), hidden visibility for the external definitions without a
`visibility` attribute when `hidden` (`-fvisibility=hidden`,
`Compile.Opts.hiddenDefault`), the optimisation level `lvl`
(`Codegen.optLevel`), with line rows when `lines`
(`Compile.Opts.debugLines`: the effective debug level is above 0), and
their file names under the debug prefix maps `maps`
(`Compile.Opts.debugPrefixMap`, `Codegen.debugPrefixMap`), or the
diagnostic. -/
def compileProgram (path tag : String) (prof : VerifiedCC.C.Profile) (cm : VerifiedAsm.CodeModel) (hidden : Bool)
    (lvl : OptLevel) (lines : Bool) (maps : List (String × String)) (p : LeanCFrontend.Ast.Program) :
    Except String Backend.X64.Obj :=
  match Compile.compileUnit { unitTag := tag, profile := prof, codeModel := cm, hiddenDefault := hidden, optLevel := lvl,
                              debugLines := lines, debugPrefixMap := maps } p with
  | .ok o => .ok o
  | .error e => .error (errorMessage path e)

/-- **What the driver compiles** (docs/TRUST.md, *The compiler the
theorems are about*): `compileProgram` returns `compileUnit`'s object
unchanged, and on an error its diagnostic. With `compileObj`'s definition
(`compileUnit`'s result, the compiler-side fields forgotten), the object
the driver emits is the one the main theorems are about. Its statement
is pinned in scripts/main-compiler.txt and checked by
scripts/check-axioms.sh. -/
theorem compileProgram_eq (path tag : String) (prof : VerifiedCC.C.Profile) (cm : VerifiedAsm.CodeModel) (hidden : Bool)
    (lvl : OptLevel) (lines : Bool) (maps : List (String × String)) (p : LeanCFrontend.Ast.Program) :
    compileProgram path tag prof cm hidden lvl lines maps p =
      Except.mapError (errorMessage path)
        (Compile.compileUnit { unitTag := tag, profile := prof, codeModel := cm, hiddenDefault := hidden, optLevel := lvl,
                               debugLines := lines, debugPrefixMap := maps } p) := by
  unfold compileProgram
  cases Compile.compileUnit { unitTag := tag, profile := prof, codeModel := cm, hiddenDefault := hidden, optLevel := lvl,
                              debugLines := lines, debugPrefixMap := maps } p <;> rfl

/-- **The text the driver assembles** for a unit (before its unit record,
`UnitRecord.noteAsm`), with the object it is printed from: the asm
library's printing of `compileProgram`'s object (`emitText_eq`).
`compileToAsm` (`Driver/Main.lean`) writes this text and records this
object for the linked-image check, so the object printed is the one
returned (PR #96's second review; docs/TRUST.md, *The compiler the
theorems are about*). -/
def emitText (path tag : String) (prof : VerifiedCC.C.Profile) (cm : VerifiedAsm.CodeModel) (hidden : Bool)
    (lvl : OptLevel) (lines : Bool) (maps : List (String × String)) (p : LeanCFrontend.Ast.Program) :
    Except String (Backend.X64.Obj × String) :=
  (compileProgram path tag prof cm hidden lvl lines maps p).map fun o => (o, o.asm.print)

/-- What `emitText` returns, pinned in scripts/main-compiler.txt. -/
theorem emitText_eq (path tag : String) (prof : VerifiedCC.C.Profile) (cm : VerifiedAsm.CodeModel) (hidden : Bool)
    (lvl : OptLevel) (lines : Bool) (maps : List (String × String)) (p : LeanCFrontend.Ast.Program) :
    emitText path tag prof cm hidden lvl lines maps p =
      Except.map (fun (o : Backend.X64.Obj) => (o, o.asm.print)) (compileProgram path tag prof cm hidden lvl lines maps p) :=
  rfl

/-- **A hidden library or reserved name in a compiled unit** (issue #245,
the ruling before round 11 of PR #469): an external symbol of the
object `ob` that is hidden, by an attribute or by `-fvisibility=hidden`
(`Compile.Opts.hiddenDefault`), and named as `ImageCheck.libraryName`
refuses (the check of a link refuses it too, `hiddenCallTarget`).
GCC may emit calls of such a name on its own, whose undefined symbol is
default, so the linked visibility would depend on GCC's code; refused
(a restriction). -/
def hiddenLibrarySymbol (ob : Backend.X64.Obj) : Option String :=
  ob.asm.symbols.findSome? fun s =>
    if s.binding != .local && s.visibility == .hidden && VerifiedCC.Target.ImageCheck.libraryName s.name
    then some s.name else none

/-- The refusal of `hiddenLibrarySymbol`, for the C file `path`. -/
def hiddenLibraryRefusal (path n : String) : String :=
  subsetRefusal .hiddenLibrary path s!"{n} would be hidden (by -fvisibility=hidden or a visibility attribute), which is " ": it is a name of the C library (C17 Annex B or Annex K, a POSIX or glibc function, or a name GCC's builtins call) or one C17 7.1.3 reserves for every use (a leading __, or _ and an uppercase letter), a conservative set that contains the names GCC may emit calls of on its own (memset, say), whose undefined symbol GCC 11 makes default, so the linked visibility would depend on GCC's code (issue #245, docs/COMPLETENESS.md); rename it, or make its effective visibility default: replace an explicit visibility(\"hidden\") with visibility(\"default\"), and under -fvisibility=hidden give a definition without an attribute visibility(\"default\")"

/-- `ob`, unless `hiddenLibrarySymbol` refuses it. -/
def checkHiddenLibrary (path : String) (ob : Backend.X64.Obj) : Except String Backend.X64.Obj :=
  match hiddenLibrarySymbol ob with
  | some n => .error (hiddenLibraryRefusal path n)
  | none => .ok ob

/-- **A definition of a name GNU ld assigns or makes** (issue #984): a
symbol the object `ob` defines, not local, named as `C.ldAssigned` lists
(`__bss_start`, `_edata`, `_end`, `_DYNAMIC`, `_GLOBAL_OFFSET_TABLE_`,
`__GNU_EH_FRAME_HDR`). GNU ld's default scripts assign the first three
over any definition (`int x __asm__("_edata") = 5;` then names ld's
address, and a load of `x` reads the bytes there, not 5), and ld makes
the others itself in some links; what a definition gives depends on the
link, which a compile cannot see. The source semantics refuses such a
definition only in a link that is not plain (`ResolveOK.ldAssign`); a
plain link's mismatch is found by the linked-image check alone, which a
hosted link with a static glibc or lazy binding does not get
(`Driver.uncheckedReason`). So the driver refuses it on every path that
compiles fresh C or a frozen AST to code (`compileToAsm`,
`Frozen.compile`, `compileC` for `--emit-c-unit`, `compileCSrc`), before
the hidden-library check, whose advice it would otherwise undercut (a
restriction). A local definition (`static`) is not refused: the unit's
references bind to it, and ld's symbol is another. A reference is not
refused here. -/
def ldAssignedSymbol (ob : Backend.X64.Obj) : Option String :=
  ob.asm.symbols.findSome? fun s =>
    if s.binding != .local && s.definedHere && VerifiedCC.C.ldAssigned.contains s.name then some s.name else none

/-- The refusal of `ldAssignedSymbol`, for the unit `path`
(`Driver.ldAssignedRefusal`, the intake's). -/
def ldAssignedRefusal (path n : String) : String := Driver.ldAssignedRefusal path n

/-- `ldAssignedSymbol` as a check. -/
def ldAssignedGate (path : String) (ob : Backend.X64.Obj) : Except String Unit :=
  match ldAssignedSymbol ob with
  | some n => .error (ldAssignedRefusal path n)
  | none => .ok ()

/-- `ob`, unless `ldAssignedSymbol` or then `hiddenLibrarySymbol` refuses it. -/
def checkSymbols (path : String) (ob : Backend.X64.Obj) : Except String Backend.X64.Obj :=
  (ldAssignedGate path ob).bind fun _ => checkHiddenLibrary path ob

/-- **The dynamic-allocation gate** (docs/design/HARDENING.md section 5,
S2a; docs/DRIVER.md, *The rule*): the refusal of the
unit `p` of the C file `path` compiled under `-fstack-clash-protection`
(`stackClash`) when it has a dynamic allocation
(`VerifiedCC.C.hasDynAlloc`: a variable length array's allocation or a
`__builtin_alloca` call). The stack-frontier guarantee of the flag
(`Main.StackFrontierStatement`) covers static frames only until S2b, so
such a unit is not compiled under it. Trusted driver code, not a refusal
of `compileObj`'s: the totality statements (`Accepted`, `TotalStatement`)
and `Correctness.lean` are unchanged. Every path that compiles a unit or
replays one runs it, from the setting of the compile or the one its unit
record names (`UnitRecord.Record.stackClash`, `FrozenNote.stackClash`):
`-S` and `-c` (`compileToAsm`, `compileC`), the frozen compile
(`Frozen.compile`), the replay of a record (`compileRecorded`, for the
checked link and `--check-image`), the standalone check's compile
(`compileCSrc`) and the checks of an AST record (`AstRecord`). Vacuous
for every compiled body today: the driver profile's VLA refusal
(`Driver.frontendProfile`), the intake's `slice.vla` and the frontend's
refusal of `__builtin_alloca` (`unsupported.builtin`) keep every dynamic
allocation out of the bodies that are compiled. One kind of unit
reaches it (#880): a unit with a VLA (or, in a supplied AST, an embedder
`alloca`) in an inline definition of `sharedFunctions`, which neither
the frozen intake nor the replay of an AST record of either producer
(`AstRecord.checkSource` does not reapply the elaborator's profile)
checks, and which neither the semantics nor the lowering reads, so
nothing dynamic is compiled; frozen compilation is the route that writes
such a unit today. The gate refuses it under the flag all the same.
Milestone 9's admission PR (7b) lifts those refusals and keeps it. -/
def dynAllocRefusal (path : String) (stackClash : Bool) (p : LeanCFrontend.Ast.Program) : Option String :=
  if stackClash && VerifiedCC.C.hasDynAlloc p then
    some s!"lean-cc: {path}: a dynamic allocation (a variable length array or __builtin_alloca) is not compiled under -fstack-clash-protection: its guarantee covers static frames only (docs/TRUST.md, The finite stack); compile without -fstack-clash-protection, or without the dynamic allocation"
  else none

/-- `dynAllocRefusal` as a check. -/
def dynAllocGate (path : String) (stackClash : Bool) (p : LeanCFrontend.Ast.Program) : Except String Unit :=
  match dynAllocRefusal path stackClash p with
  | some e => .error e
  | none => .ok ()

/-- Elaborate and compile the C file `path` through the verified
pipeline, with the elaborated source, or say why it cannot be. `o` are
the driver options whose frontend options (`frontendOptions`: `-D`, `-U`,
`-I`, `-include`, `-std`, …) the unit is elaborated with: the standalone
check replays those the unit was compiled with (PR 21's fourth review).
`used` are the tags of the units compiled before it in the invocation
being replayed: the tag is `uniqueTag used` of the resolved path, as the
driver gives it (PR 21's fifth review: one file given twice). -/
def compileCSrc (path : String) (o : Options := {}) (used : List String := [])
    (memo : Option ProbeMemo := none) :
    IO (Except String (LeanCFrontend.Ast.Program × Backend.X64.Obj)) := do
  let fo ← match frontendOptions o with
    | .ok fo => pure fo
    | .error e => return .error e
  match ← frontendSlice fo path (macroMaps := macroPrefixMaps o.codegen.prefixMaps) (memo := memo) with
  | .error e => return .error e
  -- The profile of the options (`Options.cProfile`): the edition of
  -- their `-std=` and the trailing-array level of their
  -- `-fstrict-flex-arrays`, the two inputs it varies with, the other
  -- choices having one value each, so the standalone check derives the
  -- semantic profile from those two. The unit it reconstructs still
  -- depends on the preprocessing flags (`-D`, `-U`, `-I`, ...) and the
  -- PIE and PIC levels (`pieMacros`), which it must be given as at the compile.
  -- The optimisation level is the one given (`o.codegen.optLevel`).
  | .ok p =>
    -- The driver's function-address refusal (`Driver.FnAddr`), as at
    -- the compile: PIC (fn-addr-pic).
    if let some e := FnAddr.addrRefusal (codeModelOf o.pieLevel o.picLevel == .pic) p then return .error e
    let tag := uniqueTag used (← canonical path)
    return ((dynAllocGate path o.codegen.stackClashProtection p).bind fun _ =>
      (compileProgram path tag o.cProfile
      (codeModelOf o.pieLevel o.picLevel) o.codegen.hidden o.codegen.optLevel o.codegen.debugLines
        o.codegen.debugPrefixMap p).bind
        (checkSymbols path)).map (p, ·)

/-- Elaborate and compile the C file `path` through the verified
pipeline, with the driver options `o` (`frontendOptions`,
`frontendSlice`, then `emitText`, as `compileCSrc` but for its text): on
success, the object and its assembly text as `emitText` returns it,
which the driver emits before the unit record's note (issue #110);
otherwise why it cannot be. It is the text to which `-S` and `-c`
append the note, before `-S` writes it and `-c` assembles it, for a compile of the one
unit with the options `o` (under the code model of its PIE and PIC
levels, `o.pieLevel` and `o.picLevel`, and at its optimisation level,
`o.codegen.optLevel`), and the unit's own tag, not one `uniqueTag`
gives a repeated input (Codex round 9 on PR #206), for the same
elaborated program: each command elaborates the file afresh, so a unit
whose text depends on the translation (`__TIME__`, C17 6.10.8.1p1) can
differ between two (Codex round 45 on PR #206). -/
def compileC (path : String) (o : Options := {}) : IO (Except String (Backend.X64.Obj × String)) := do
  let fo ← match frontendOptions o with
    | .ok fo => pure fo
    | .error e => return .error e
  match ← frontendSlice fo path (macroMaps := macroPrefixMaps o.codegen.prefixMaps) with
  | .error e => return .error e
  | .ok p =>
    -- The driver's function-address refusal (`Driver.FnAddr`), as at
    -- the compile: PIC (fn-addr-pic).
    if let some e := FnAddr.addrRefusal (codeModelOf o.pieLevel o.picLevel == .pic) p then return .error e
    let tag := uniqueTag [] (← canonical path)
    return (dynAllocGate path o.codegen.stackClashProtection p).bind fun _ =>
      (emitText path tag o.cProfile (codeModelOf o.pieLevel o.picLevel) o.codegen.hidden o.codegen.optLevel
        o.codegen.debugLines o.codegen.debugPrefixMap p).bind
      fun (ob, t) => (checkSymbols path ob).map (·, t)

/-! ## Unit records (docs/DRIVER.md, *Checking separate links*) -/

/-- Does a path among the preprocessor arguments `args` (an `-I` directory
or an `-include` file) read against the working directory? -/
def relativeIn : List String → Bool
  | [] => false
  | a :: rest =>
    if a == "-I" || a == "-include" then
      match rest with
      | v :: rest' => !v.startsWith "/" || relativeIn rest'
      | [] => false
    else if a == "-D" || a == "-U" then
      match rest with
      | _ :: rest' => relativeIn rest'
      | [] => false
    else if a.startsWith "-I" && a.length > 2 then !(dropS a 2).startsWith "/" || relativeIn rest
    else relativeIn rest

/-- The include-path variables the frontend reads (`ExternalCpp.probe`:
`CPATH`, `C_INCLUDE_PATH`), whose directories it passes to its
preprocessor, which reads them against its working directory. -/
def includePathVars : List String := ["CPATH", "C_INCLUDE_PATH"]

/-- Does a directory of the search-path value `v` (`ExternalCpp.splitSearchPath`:
an empty element is the current directory) read against the working
directory? -/
def relativeSearchPath (v : String) : Bool :=
  (LeanCFrontend.ExternalCpp.splitSearchPath v).any (!·.startsWith "/")

/-- The name of a C unit's compilation unit (`DW_AT_name`) for the
source `path` as given, as GCC 11.5 names it: the path itself (`<stdin>`
for `-`), whatever `#line` makes the presumed names, under the debug
prefix maps `maps` (`Target.mapName`); the placeholder
(`Target.placeholderFile`) when the mapped name is one the file table
cannot hold (`Target.fileNameOk`). -/
def debugUnitName (maps : List (String × String)) (path : String) : String :=
  let n := VerifiedCC.Target.mapName maps (if path == "-" then "<stdin>" else path)
  if VerifiedCC.Target.fileNameOk n then n else VerifiedCC.Target.placeholderFile

/-- The `.file 0` line the driver puts before a C unit's printed
program (outside it, and outside the unit record's hash), when the
record `r` names DWARF version 5 and the unit has a file table (`files`
not empty, so it has code and line rows): the compilation directory
`r.compDir` (`debugCompDir`) as the line table's directory 0, and the
unit's name (`debugUnitName` of `r.path` under `r.debugMaps`) as the
compilation unit's name (`DW_AT_name`, which GNU `as` 2.41 takes from
`.file 0`; without it `as` would name the unit after the table's first
file, which can be a header's). Before the program, not after it: with
`as` 2.41 a `.file 0` after the numbered `.file` directives rewrites
their directory entries (after `.file 1 "inc/h.h"`, a late `.file 0 "/L"
"sub/a.c"` leaves entry 1 as `sub/h.h`), and a relative name gets
another entry's directory (`.file 0 "/L" "a.c"` after `.file 1
"/L/h.h"` names the unit `/L/a.c`); first, it takes directory 0 and the
numbered entries keep theirs. None under DWARF 4 and older (with `as`
2.41 a `.file 0` makes the line table and the compilation unit version 5
even under `--gdwarf-4`; there `as` names the unit after the table's
first file) or for a unit without a file table (no code, or level 0). A
function of the record and of the compiled object, which the replay
compiles again, so it regenerates this line (docs/DRIVER.md, *Line
tables*). -/
def file0Asm (r : UnitRecord.Record) (files : List String) : String :=
  if r.dwarfVersion == 5 && !files.isEmpty then
    s!"\t.file 0 {VerifiedAsm.Print.stringLit r.compDir.toUTF8.toList} {VerifiedAsm.Print.stringLit (debugUnitName r.debugMaps r.path).toUTF8.toList}\n"
  else ""

/-- The name `file0Asm` writes, when it writes one: the names besides the
file table's that the assembler's compilation-directory rule would see
(`Build.compDirFileRefusal?`). -/
def file0Names (r : UnitRecord.Record) (files : List String) : List String :=
  if r.dwarfVersion == 5 && !files.isEmpty then [debugUnitName r.debugMaps r.path] else []

/-- The compilation directory a C unit's debug information names: the
physical working directory (`Options.cwd`) under the unit's debug prefix
maps (`Codegen.debugPrefixMap`, `Target.mapName`), as GCC 11.5 maps
it. -/
def debugCompDir (o : Options) : String :=
  VerifiedCC.Target.mapName o.codegen.debugPrefixMap o.cwd

/-- The record of the unit compiled from `path` (as given) with the driver
options `o`, tag `tag` and printed assembly `asm` (`UnitRecord`): the
frontend options are those `frontendOptions` reads (`-std=`, `-w`, the
preprocessor arguments, and the PIE and PIC levels, `Options.pieLevel`
and `Options.picLevel`, as the flags and the host's default resolved
them; #187's first review). The
record also keeps the backend's optimisation level, `level`, which the
frontend does not read (its optimisation macros are the same at every
level): the level the unit was compiled at, which the caller passes
(`compileToAsm` its `settings.optLevel`), not read from
`o.codegen.optLevel`. The working directory is recorded only when
a path the compile reads against it is relative: the source's, one of
the options' (`relativeIn`), or a directory of an include-path variable
(`includePathVars`, `relativeSearchPath`; PR 61's second review),
whose values the record keeps for the replay (PR 61's third review);
otherwise it is `/`, so that the record does not depend on the
directory it is compiled in. At a debug level above 0 the record also
keeps the debug prefix maps (`debugMaps`) and the compilation directory
the debug sections name (`compDir`, `debugCompDir`: the physical working
directory under the maps, so that value depends on the directory only
as the maps leave it); at level 0 both are empty. `transTime` is the
date and time of translation the intake had, when the unit may have
used them (`Intake.transTime`: a file it read or a `-D` operand (the whole definition, name and value) names
`__DATE__` or `__TIME__`, or the preprocessed output holds an
expansion's text, as a name formed by token pasting leaves it), which the
replay expands them with (`compileRecorded`). -/
def recordOf (path : String) (o : Options) (level : OptLevel) (tag asm : String)
    (transTime : Option (String × String) := none) : IO UnitRecord.Record := do
  let cpath := (← IO.getEnv "CPATH").getD ""
  let cIncludePath := (← IO.getEnv "C_INCLUDE_PATH").getD ""
  let envRelative := relativeSearchPath cpath || relativeSearchPath cIncludePath
  let cwd ← if !path.startsWith "/" || relativeIn o.cppArgs.toList || envRelative then
      (·.toString) <$> IO.currentDir else pure "/"
  pure { path, canonical := ← canonical path, cwd, tag,
         hash := UnitRecord.hex16 (UnitRecord.fnv1a64 asm), std := o.std.getD "", flexArrays := o.cProfile.flexArrays,
         noWarnings := o.cppFlags.contains "-w", pie := o.pieLevel, pic := o.picLevel, hidden := o.codegen.hidden,
         stackClash := o.codegen.stackClashProtection, level,
         debugLevel := o.codegen.debugLevel, dwarfVersion := if o.codegen.debugLines then o.codegen.dwarfVersionOf else 0,
         debugMaps := o.codegen.debugPrefixMap, compDir := if o.codegen.debugLines then debugCompDir o else "",
         cppArgs := o.cppArgs.toList, cpath, cIncludePath,
         transDate := (transTime.map (·.1)).getD "", transTime := (transTime.map (·.2)).getD "" }

/-- Write `bytes` to the file `path` (created, or truncated), flushed
before it returns, so that a write the file system refuses only at the
flush (a full device, a quota: `-o /dev/full`) is an error, not a short
file reported as written: `IO.FS.writeBinFile` leaves the flush to the
handle's finaliser, which drops its result (#385, a2). -/
def writeFileChecked (path : String) (bytes : ByteArray) : IO Unit :=
  IO.FS.withFile path .write fun h => do h.write bytes; h.flush

/-- `bytes` written to standard output and flushed, so that a write error
(`>/dev/full`) fails the command, as `writeFileChecked` does for a file
(#442's first review). -/
def writeStdoutChecked (bytes : ByteArray) : IO Unit := do
  let h ← IO.getStdout
  h.write bytes
  h.flush

/-- `s` quoted for the POSIX shell. -/
def shQuote (s : String) : String := "'" ++ s.replace "'" "'\\''" ++ "'"

/-- The environment variables with which GCC's preprocessor writes a
dependency file that no option names (`Driver.depEnvVars`): cleared for
the replay's preprocessor (PR 61's first review), so that a replay
writes no dependency file (it may still write the frontend's own headers,
`callerDirVars`, and its private scratch). -/
def replayClearedEnv : List String := ["DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES"]

/-- The script through which the replay runs the frontend's host
compiler `cc` (`LeanCFrontend.Options.hostCC`: for its probe of the
environment; the built-in preprocessor, not this, supplies the text the
replay elaborates), with `replayClearedEnv`
cleared. It runs in the directory the replay has entered
(`withRecordedCwd`, which says why that is the recorded one), which it
inherits, so that the probe runs where the built-in preprocessor reads
the source (no second entry by path). With `path`, the caller's `PATH`
made absolute (`callerPathAbs`), it sets that `PATH`, so that what `cc`
runs by name (a wrapper's companion beside it on a relative entry) is
found as it was from the caller's directory (#442's fourth review), but
for an entry beginning with `~`, kept for bash's reading of it
(`absPathEntries`; docs/DRIVER.md states the limits). -/
def replayCppScript (cc : String) (path : Option String := none) : String :=
  "#!/bin/sh\n" ++ String.join (replayClearedEnv.map (s!"unset {·}\n")) ++
    (match path with | some p => s!"PATH={shQuote p}\nexport PATH\n" | none => "") ++
    s!"exec {shQuote cc} \"$@\"\n"

/-- The caller's `PATH`, each relative entry (an empty one, the current
directory, too) made absolute against `base`, the caller's directory or
an alias of it, which has no `:` (`callerPathAbs` makes sure). An entry
beginning with `~` is kept: bash reads `~/bin` as the home directory's,
from any directory, where a prefix would change it (#442's eighth
review; its other forms, `~+` and `~-`, are among the documented limits,
docs/DRIVER.md). -/
def absPathEntries (path : String) (base : String) : String :=
  ":".intercalate (path.splitOn ":" |>.map fun d =>
    if d.startsWith "/" || d.startsWith "~" then d
    else if d.isEmpty then base else (System.FilePath.mk base / d).toString)

/-- Whether `callerPathAbs` names the caller's directory through a link in
the replay's private directory: `PATH` has a relative entry (an empty one
too) and the caller's directory has a `:`. Otherwise its value depends on
`PATH` and the caller's directory only. -/
def callerPathNeedsLink : IO Bool := do
  let some p ← IO.getEnv "PATH" | return false
  let cwd := (← IO.currentDir).toString
  return (p.splitOn ":").any (fun d => !d.startsWith "/" && !d.startsWith "~") && cwd.contains ':'

/-- `absPathEntries` of the caller's `PATH` for the replay, written in its
private directory `dir`. A caller's directory with a `:`, which no `PATH`
entry can hold, is named through a symbolic link `dir/caller` to it
(#442's fifth review); a `dir` with a `:` itself then fails. -/
def callerPathAbs (dir : String) : IO (Option String) := do
  let some p ← IO.getEnv "PATH" | return none
  let cwd := (← IO.currentDir).toString
  if !(← callerPathNeedsLink) then return some (absPathEntries p cwd)
  if dir.contains ':' then
    throw (IO.userError s!"the caller's directory {cwd} has a ':', which a PATH entry cannot hold, and so does the replay's scratch directory {dir}; set TMPDIR to a directory without one")
  let link := dir ++ "/caller"
  let r ← IO.Process.output { cmd := "/bin/ln", args := #["-s", "--", cwd, link] }
  if r.exitCode != 0 then throw (IO.userError s!"{link}: {r.stderr.trimAscii}")
  return some (absPathEntries p link)

/-- The files the Lean runtime's process launcher (libuv's, an
`execvp`-like search) would try for the name `cc` (no `/`) on the search
path `path`, in order: each entry joined with `cc`, an empty entry the
current directory (`.`), and an unset `PATH` libuv's default
`/usr/bin:/bin` (not glibc `execvp`'s; #442's third review). -/
def hostCCCandidates (path : Option String) (cc : String) : List String :=
  (path.getD "/usr/bin:/bin").splitOn ":" |>.map fun d =>
    (System.FilePath.mk (if d.isEmpty then "." else d) / cc).toString

/-- The host compiler `cc` as the driver's own launch of it finds it,
made absolute: the replay runs it after entering the recorded directory
(`withRecordedCwd`), where a relative `PATH` entry (`PATH=tools/bin:$PATH`)
would name another directory (#385, a1). The search models the Lean
runtime's launcher (libuv's) in `hostCCCandidates`, here rather than by a
shell, whose functions, builtins and default `PATH` differ (#442's second
review): a name with a `/` is not searched for (a relative one is
anchored to the caller's directory); otherwise the first
candidate that is a regular file the caller may execute, checked before
the replay. That is the launcher's choice but for a candidate it cannot
run though it is one (a script whose interpreter is missing, which the
launcher passes over): the replay takes it and then fails. A name not found fails here, before the recorded directory
is entered, where the same search could find another compiler (#442's
first review). -/
def resolveHostCC (cc : String) : IO String := do
  let cwd ← IO.currentDir
  let abs (p : String) : String := if p.startsWith "/" then p else (cwd / p).toString
  if cc.contains '/' then return abs cc
  let cands := hostCCCandidates (← IO.getEnv "PATH") cc
  -- The first candidate that is a regular file with execute permission,
  -- printed as it is (a newline in it kept), by a shell given no
  -- environment, so that no exported function stands for `[` or
  -- `printf` (#442's third review).
  let script := "for f do if [ -f \"$f\" ] && [ -x \"$f\" ]; then printf '%s' \"$f\"; exit 0; fi; done; exit 1"
  let r ← IO.Process.output { cmd := "/usr/bin/env", args := #["-i", "/bin/sh", "-c", script, "sh"] ++ cands.toArray }
  if r.exitCode != 0 || r.stdout.isEmpty then
    throw (IO.userError s!"the host compiler '{cc}' is not found on PATH from {cwd}")
  -- Spelled as the search found it: an absolute candidate is kept as it
  -- is, so a wrapper that reads its own `$0` sees the launch's (an
  -- absolute path that depends on the current directory, such as
  -- `/proc/self/cwd/tools`, is outside the threat model; #442's seventh
  -- review).
  return abs r.stdout
/-- The driver options of the record `r`: its preprocessor arguments, its
dialect (and so the edition of its profile, `Options.withStd`), its
profile's trailing-array level (`Profile.flexArrays`), `-w`,
its PIE and PIC levels, and its stack-clash setting, under which the
replay re-checks the dynamic-allocation gate (`dynAllocGate`). -/
def replayDriverOptions (r : UnitRecord.Record) : Options :=
  ({ cppArgs := r.cppArgs.toArray,
     cppFlags := if r.noWarnings then #["-w"] else #[],
     codegen := { pie := some r.pie, pic := r.pic, stackClashProtection := r.stackClash,
                  profile := { VerifiedCC.C.Profile.base with flexArrays := r.flexArrays },
                  debugLevel := r.debugLevel,
                  dwarfVersion := if r.debugLevel == 0 then none else some r.dwarfVersion,
                  prefixMaps := (r.debugMaps.map fun (a, b) => s!"-fdebug-prefix-map={a}={b}").toArray } } : Options).withStd (if r.std.isEmpty then none else some r.std)

/-- The frontend's options for the record `r`: its options decoded and
validated as the driver validates a compile's (`frontendOptions`, the
frontend's allowlist), or why they are not ones it takes. Nothing of a
record reaches a subprocess but through these (PR 61's second review). -/
def replayOptions (r : UnitRecord.Record) : Except String LeanCFrontend.Options :=
  frontendOptions (replayDriverOptions r)

/-- Run `act` with `CPATH` and `C_INCLUDE_PATH` (`includePathVars`) set as
the record `r` has them (unset when empty), which the frontend's probe
reads from the driver's environment (`ExternalCpp.probe`), and restored
afterwards as they were (unset, or set, an empty value included): the
replay's probe reads the search-path lists its compile had (an empty
value unset, which gives the same, empty, list; PR 61's third review;
which header cache it selects is the caller's, `callerDirVars`). The host compiler's processes never see them
(`ExternalCpp.childEnv`). -/
def withRecordedSearchPaths {α : Type} (r : UnitRecord.Record) (act : IO α) : IO α := do
  let saved ← includePathVars.mapM fun v => return (v, ← IO.getEnv v)
  let set (v : String) (val : Option String) : IO Unit :=
    match val with
    | some x => Std.Async.System.setEnvVar v x
    | none => Std.Async.System.unsetEnvVar v
  -- The record's, unset when empty; the caller's restored as they were
  -- (set and empty kept so).
  let recorded (x : String) : Option String := if x.isEmpty then none else some x
  try
    set "CPATH" (recorded r.cpath)
    set "C_INCLUDE_PATH" (recorded r.cIncludePath)
    act
  finally
    for (v, val) in saved do set v val

/-- The variables naming directories of the caller's that the replay's
frontend reads: where it writes its own headers
(`LeanCFrontend.Headers.directory`: `XDG_CACHE_HOME`, else `HOME`; the
caller's, not the compile's, which the record does not keep: the
directory holds only the frontend's bundled headers, none of which
spells `__FILE__` or another name of its own path, so where they are
does not reach the output through the headers' text. In both
preprocessor modes the frontend's probe writes the directory, rewriting a
bundled header whose text differs, and refuses the run if any other entry
is there (`Headers.materialiseIn`; with neither variable set the probe
fails, `cpp.probe`). The built-in preprocessor then answers a lookup by
the directory's own name from its bundled headers in memory, and reads
no header or resource in the directory from the disk under any spelling
whose real path is the directory's (a bind mount of it is another
directory, read from the disk; docs/TRUST.md) (`Env.frontendPath?`, `Env.onDiskIO`,
`intakeCppHost`; the primary file is read as given, `readMain`). The external one also checks the
directory again before the host compiler runs and, when the run returns
a captured result, again before that result is used (`Headers.validate`;
an I/O error of the run is `cpp.failed` at once). What remains trusted is in docs/TRUST.md. The location can still change the include search:
an `-I` naming the compile's cache directory is dropped there as a
duplicate of a system directory, and kept with another cache, so such a
unit's replay may find other headers, and is refused as stale if the
assembly's hash then differs; a compile whose options name the frontend's private
cache is outside what the replay reproduces) and the
time zone database (`TZDIR`, which the built-in preprocessor's local time
reads for `__DATE__` and `__TIME__` when `SOURCE_DATE_EPOCH` gives no
nonnegative integer it can parse, and for `__TIMESTAMP__`, the
modification time, in local time, of the file it is expanded in (a
header included), whatever the epoch, or, when the file's metadata or
the local zone cannot be read, the placeholder `"??? ??? ?? ??:??:??
????"`, which a change of modification time then leaves as it is; `TZ`'s relative names are looked
up in it and the system's zoneinfo directories, not in the working
directory). -/
def callerDirVars : List String := ["XDG_CACHE_HOME", "HOME", "TZDIR"]

/-- Run `act` in the record `r`'s working directory, and return to the
driver's afterwards, or say why that directory cannot be entered. The
frontend's built-in preprocessor (its default, `LeanCFrontend.Options.cpp`)
reads the source, the `-include` files and the relative directories of
`-I` and of the include-path variables against the process's working
directory, and the frontend's options have none, so the replay runs in
the recorded one: the paths are read as spelled, as at the compile, and
`__FILE__` (the presumed file name, which a `#line` may set) is spelled as
at the compile. A relative `XDG_CACHE_HOME`, `HOME` or
`TZDIR` (`callerDirVars`) is the caller's: it is read against the
driver's directory for the replay, and set back afterwards. Within `act`,
no path relative to the caller's directory may be resolved. A directory
replaced during the build is outside what lean-cc defends against
(docs/DRIVER.md). -/
def withRecordedCwd {α : Type} (r : UnitRecord.Record) (act : IO (Except String α)) :
    IO (Except String α) := do
  let saved ← IO.currentDir
  let vars ← callerDirVars.mapM fun v => return (v, ← IO.getEnv v)
  let set (v : String) (val : Option String) : IO Unit :=
    match val with
    | some x => Std.Async.System.setEnvVar v x
    | none => Std.Async.System.unsetEnvVar v
  match ← (IO.Process.setCurrentDir r.cwd).toBaseIO with
  | .error e => return .error s!"its working directory {r.cwd} cannot be entered: {e}"
  | .ok () => pure ()
  try
    for (v, val) in vars do
      if let some x := val then
        if !x.isEmpty && !x.startsWith "/" then set v (some (saved / x).toString)
    act
  finally
    for (v, val) in vars do set v val
    IO.Process.setCurrentDir saved

/-- The replay scripts (`replayCppScript`) of one loop of replays (a
checked link's, `--check-image`'s): each script is written once, in a
private directory that `scratch` makes, and given to every later replay of
the loop whose script would have the same name and text (not to a replay
whose script names the caller's directory through a link in its own
directory, `callerPathNeedsLink`, which has its own as without sharing),
so that those replays name one host compiler. That makes the compiler
part of the frontend's probe key the same (`Driver.probeCheckedMemo`): a
successful probe is reused, while the header cache is ready, for the
replays whose other inputs (recorded directory, dialect, include-path
variables) agree too, and runs again for the others. A replay shares
only while the header cache is ready (`Driver.headerCacheReady`); before
that it has its own script and resolution, as without sharing. A replay whose script the loop does not have yet (its resolution
not made, or of other text) makes its
private directory before it finds the host compiler, as without sharing:
the loop keeps one made directory spare (`spare`) for a new script. The
loop's owner removes the directories (`cleanup`) after its last replay,
before the checks that follow the loop and any publication, and again
however it ends. And, for the replays that share, the host compiler as
`resolveHostCC` found it for a name, `PATH` and caller's directory is
found once per loop: what this
trusts is that the files on `PATH` do not change within the loop, as the
probe's memo trusts of the host compiler. -/
structure ReplayScripts where
  scratch : IO String
  /-- Each script written: its name and text, and its path. -/
  made : IO.Ref (Array ((String × String) × String))
  /-- Each private directory made and not yet removed, for `cleanup`. -/
  dirs : IO.Ref (Array String)
  /-- A directory made and holding no script yet. -/
  spare : IO.Ref (Option String)
  /-- Each resolution: the name, `PATH` and caller's directory, and what
  `resolveHostCC` found. -/
  found : IO.Ref (Array ((String × Option String × String) × String))
  /-- The loop's probes of the host compiler (`Driver.probeCheckedMemo`). -/
  probes : ProbeMemo

/-- No replay script yet; directories from `scratch`. -/
def ReplayScripts.new (scratch : IO String) : IO ReplayScripts :=
  return { scratch, made := ← IO.mkRef #[], dirs := ← IO.mkRef #[], spare := ← IO.mkRef none,
           found := ← IO.mkRef #[], probes := ← ProbeMemo.new }

/-- Remove every directory `rs` made, each attempted, forgetting its
scripts: one whose removal fails is kept for a later `cleanup`, and the
first failure is thrown. -/
def ReplayScripts.cleanup (rs : ReplayScripts) : IO Unit := do
  rs.made.set #[]
  rs.spare.set none
  let mut err : Option IO.Error := none
  let mut kept : Array String := #[]
  for d in (← rs.dirs.get).reverse do
    try IO.FS.removeDirAll d catch e =>
      kept := kept.push d
      if err.isNone then err := some e
  rs.dirs.set kept.reverse
  if let some e := err then throw e

/-- A private directory for the next new script: the spare one, made now
if there is none. -/
def ReplayScripts.reserve (rs : ReplayScripts) : IO String := do
  if let some d ← rs.spare.get then return d
  let d ← rs.scratch
  rs.dirs.modify (·.push d)
  rs.spare.set (some d)
  return d

/-- What `rs` found for the name `cc`, `PATH` `path` and caller's directory
`cwd`, if it has resolved them (`resolve`). -/
def ReplayScripts.resolved? (rs : ReplayScripts) (cc : String) (path : Option String) (cwd : String) :
    IO (Option String) :=
  return ((← rs.found.get).find? (·.1 == (cc, path, cwd))).map (·.2)

/-- `resolveHostCC cc`, once per name, `PATH` and caller's directory in
`rs`. -/
def ReplayScripts.resolve (rs : ReplayScripts) (cc : String) : IO String := do
  let key := (cc, ← IO.getEnv "PATH", (← IO.currentDir).toString)
  if let some f ← rs.resolved? key.1 key.2.1 key.2.2 then return f
  let f ← resolveHostCC cc
  rs.found.modify (·.push (key, f))
  return f

/-- The script named `name` with the text `text` in `rs`: the one written
before, or a new one in the spare directory (`reserve`). -/
def ReplayScripts.script (rs : ReplayScripts) (name text : String) : IO String := do
  if let some (_, p) := (← rs.made.get).find? (·.1 == (name, text)) then return p
  let dir ← rs.reserve
  let script := dir ++ "/" ++ name
  writeFileChecked script text.toUTF8
  IO.setAccessRights script { user := { read := true, write := true, execution := true } }
  rs.spare.set none
  rs.made.modify (·.push ((name, text), script))
  return script

/-- Run `k` with the frontend's options for the record `r` (`replayOptions`),
its preprocessor the replay's (`replayCppScript`, written in a private
directory that `scratch` makes, removed after `k`; with `scripts`, the
loop's script of the same name and text, `ReplayScripts.script`, kept for
the loop's later replays, but for a script that names the caller's
directory through a link in its own directory, `callerPathNeedsLink`,
which is the replay's own as without `scripts`) and the include-path
variables the record's (`withRecordedSearchPaths`), in the record's
working directory (`withRecordedCwd`), or say why the record's options are
not ones the frontend takes, or its directory cannot be entered.
Invariant of the working-directory change: the driver runs the replays
one after the other, with no other task of its own (tasks the frontend
leaves running are its own, issue #318), and no path relative to the caller's
directory is resolved within the call (a relative path the caller keeps,
such as the output or `--check-image`'s image, is read before or after
it, in the caller's directory, never within it: `withRecordedCwd`). The driver's `scratch`
is `Driver.mkTempDir`, a fresh private directory as every scratch
directory of the build (PR #43's fourth review). -/
def withReplayCpp {α : Type} (scratch : IO String) (r : UnitRecord.Record)
    (k : LeanCFrontend.Options → IO (Except String α)) (scripts : Option ReplayScripts := none) :
    IO (Except String α) := do
  let fo ← match replayOptions r with
    | .ok fo => pure fo
    | .error e => return .error e
  -- Named as the compiler it runs, which the frontend's diagnostics name.
  let name := (System.FilePath.mk fo.hostCC).fileName.getD "cc"
  -- Shared unless the script would name the caller's directory through a
  -- link in its own directory, or that directory cannot be read (then the
  -- per-unit path below reports it, as without `scripts`), or the
  -- frontend's header cache is not ready (`Driver.headerCacheReady`): this
  -- replay's probe would then write it, which could change what a later
  -- resolution or scratch directory finds (a `PATH` entry or `TMPDIR`
  -- through the cache's directory), so it takes the per-unit path, and the
  -- loop's resolutions and scripts are all made while the cache is ready.
  let shared ← match scripts with
    | none => pure none
    | some rs => do
      match ← callerPathNeedsLink.toBaseIO with
      | .ok false => if ← Driver.headerCacheReady then pure (some rs) else pure none
      | _ => pure none
  if let some rs := shared then
    do
      -- Its private directory first, as below (`reserve`), unless the
      -- loop has this replay's script already: one whose resolution
      -- (`ReplayScripts.resolve`) the loop has made, of the text it gives.
      -- A replay that would resolve the compiler again (a new `PATH`, say)
      -- makes it before the resolution, as without sharing.
      let known : IO Bool := do
        let cwd := (← IO.currentDir).toString
        let pathV ← IO.getEnv "PATH"
        let some cc ← rs.resolved? fo.hostCC pathV cwd | return false
        let text := replayCppScript cc (pathV.map (absPathEntries · cwd))
        return (← rs.made.get).any (·.1 == (name, text))
      if !((← known.toBaseIO).toOption.getD false) then discard rs.reserve
      -- Found from the caller's directory, before the replay leaves it, as
      -- below; `callerPathAbs` needs no directory here.
      let found : IO (String × Option String) := do
        let cwd := (← IO.currentDir).toString
        return (← rs.resolve fo.hostCC, (← IO.getEnv "PATH").map (absPathEntries · cwd))
      let (cc, path) ← match ← found.toBaseIO with
        | .ok v => pure v
        | .error e => return .error (toString e)
      let script ← rs.script name (replayCppScript cc path)
      return ← withRecordedCwd r (withRecordedSearchPaths r (k { fo with hostCC := script }))
  let dir ← scratch
  try
    let script := dir ++ "/" ++ name
    -- Found from the caller's directory, before the replay leaves it; a
    -- failure is the replay's, which its caller names with the unit and
    -- the image (#442's eleventh review).
    let found : IO (String × Option String) := do return (← resolveHostCC fo.hostCC, ← callerPathAbs dir)
    let (cc, path) ← match ← found.toBaseIO with
      | .ok v => pure v
      | .error e => return .error (toString e)
    writeFileChecked script (replayCppScript cc path).toUTF8
    IO.setAccessRights script { user := { read := true, write := true, execution := true } }
    withRecordedCwd r (withRecordedSearchPaths r (k { fo with hostCC := script }))
  finally
    IO.FS.removeDirAll dir

/-- The environment as the replay's frontend sees it (`getEnv`, with
`replayClearedEnv` unset): its preprocessor (`replayCppScript`) unsets
those before it runs the compiler, so a dependency variable the user set
writes no file there, and the frontend's guard against them
(`frontendSlice`, `depEnvSet`) does not refuse the replay (PR #43 added
the guard; the replay already clears them). -/
def replayGetEnv (getEnv : String → IO (Option String)) (v : String) : IO (Option String) :=
  if replayClearedEnv.contains v then pure none else getEnv v

/-- Recompile the unit of the record `r` as it was compiled: elaborated
with its frontend options, as spelled, by a preprocessor running in its
working directory (`withReplayCpp`), and compiled with its recorded tag
(not a fresh `uniqueTag`: the anchors in the image carry that one) and
the code model of its recorded PIE and PIC levels (`codeModelOf`), its
recorded visibility (`-fvisibility=hidden`, `hiddenDefault`), and at its
recorded optimisation level (`r.level`; docs/design/OPT.md, *Separate
links replay the level*). The
elaborated source, the compiled unit, and whether its printed assembly
has the recorded hash. When the regenerated assembly's hash and the
recorded one differ (a source, header or option changed since the
compile, say, or the note itself was altered), the callers refuse the unit as stale before
comparing any image (`staleMessage`: the delivery link and
`--check-image`). -/
def compileRecorded (scratch : IO String) (r : UnitRecord.Record)
    (onCompiled : Backend.X64.Obj → IO Unit := fun _ => pure ())
    (scripts : Option ReplayScripts := none) :
    IO (Except String (LeanCFrontend.Ast.Program × Backend.X64.Obj × Bool)) :=
  withReplayCpp scratch r (scripts := scripts) fun fo => do
    -- A replay, not a fresh compile: the #984 intake check is not run
    -- (`frontendSliceFull`'s `fresh`); the object gate is the compile's.
    -- With the compile's date and time of translation, when its record
    -- has them (`Record.transDate`), so that `__DATE__` and `__TIME__`
    -- expand as they did there.
    let transTime := if r.transDate.isEmpty then none else some (r.transDate, r.transTime)
    match ← frontendSlice fo r.path (replayGetEnv fun v => IO.getEnv v) (fresh := false) (transTime := transTime)
        (memo := scripts.map (·.probes)) with
    | .error e => return .error e
    | .ok p =>
      -- The dynamic-allocation gate, under the recorded setting.
      if let .error e := dynAllocGate r.path (replayDriverOptions r).codegen.stackClashProtection p then
        return .error e
      -- The profile of its dialect (as `compileCSrc`), at its level.
      -- With line rows at its recorded debug level, their names under its
      -- recorded maps.
      match compileProgram r.path r.tag (replayDriverOptions r).cProfile (codeModelOf r.pie r.pic) r.hidden r.level
          (replayDriverOptions r).codegen.debugLines (replayDriverOptions r).codegen.debugPrefixMap p with
      | .error e => return .error e
      | .ok ob =>
        -- Told of the object inside the replay's scope, so that a failure
        -- removing its scratch directory does not lose it (`--time-report`).
        onCompiled ob
        return .ok (p, ob, UnitRecord.hex16 (UnitRecord.fnv1a64 ob.asm.print) == r.hash)

/-- The refusal of the image `out` for the recorded unit `d` whose
recompiled assembly does not hash as its record says: the image holds the
object's bytes as compiled then, and a definition the source has lost
since would be taken for foreign code by a check against the recompiled
unit (PR 61's third review). -/
def staleMessage (out : String) (d : UnitRecord.Record) : String :=
  s!"lean-cc: {out}: the unit {d.path} (compiled in {d.cwd}) recompiles to other assembly than its object's: its source, a header or an option changed since it was compiled, so the image's bytes of it cannot all be checked; rebuild the object from {d.path}"

/-- The interface of the C units `srcs` (elaborated source and unit tag,
in the order the check and its model number the units, which the
statements' component indexing shares; not necessarily the system
link's command-line order) with the environment: `Open.ifaceOf` of the raw units
under the common rule (`C.Linked.dropShadowedCommons`, as `Main.srcJ`),
each with `Profile.base` (where `Main.srcJ` takes each unit's recorded
profile). The statements read `Open.ifaceOf` of the resolved source
`Main.srcAt`, which is `srcJ` with the commons a foreign regular
definition overrides (`Main.overriddenCommons`) made declarations. The
two agree here by two facts. First, the linked-image check refuses a
winning foreign regular definition of a name of our commons
(`ImageCommons.overrideProblems`, `CommonEvidence.notOverridden`). Those
names are the compiled units' common requests, which correspond, unit by
unit and name by name, to the source's common definitions
(`Links.Setting.contribs_perm`, `Links.Setting.unit_contribs`), and the
model's resolution of a name is `expectedResolution` of those
contributions with the foreign ones, by component (`LinkOk.res_eq`,
`LinkWithFacts.linkWith_resolution`), so for an accepted image
`Main.overriddenCommons` is empty and `srcAt` is `srcJ`.
Second, `Open.ifaceOf` reads the units, the target and the retained
names, never a unit's profile, so `srcJ`'s recorded profiles and the
`Profile.base` given here yield the same interface. -/
def ifaceOfTagged (srcs : List (LeanCFrontend.Ast.Program × String)) : Target.Open.Iface :=
  Target.Open.ifaceOf ({ target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := srcs.map (·.1) } : VerifiedCC.C.Linked).dropShadowedCommons (srcs.map (·.2))

/-- The prototypes of the foreign functions the C units `srcs` refer to,
and, for their declarations `T f();` without one and with no parameter
list (which C17 6.7.6.3p14 says nothing about the parameters of), the
contract of arity zero the admitted call form, with no argument, gives,
when no unit has a call through a pointer that passes an argument
(`ImageCheck.argCallInd`, issue #1437: such a call may reach `f` with
its definition's parameters)
(`ImageCheck.protosOf`, which takes a unit's declaration only when that
unit itself refers to the function, `C.usedSyms`), for the prototype comparison
(`ImageCheck.arityProblems`). PR C3 removes the link model's arity gates
(`LinkError.arity`, `noArity`), not this comparison or its inputs: after
C3, in a check given the C units' prototypes (`--c-unit`; a mixed
`--check-image` with a registry `--unit` passes none), `--foreign=get:1`
against the units' `int get(void);`, in a unit that refers to `get`, is
still refused. -/
def protosOfTagged (srcs : List (LeanCFrontend.Ast.Program × String)) : List Target.ImageCheck.ForeignFn :=
  Target.ImageCheck.protosOf { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := srcs.map (·.1) }

/-- The interface of the C units `srcs` (path, resolved as by `canonical`,
and elaborated source, in link order) with the environment, the units'
tags `tagOf` the paths, as `compileCSrc` gives them. -/
def ifaceOfC (srcs : List (String × LeanCFrontend.Ast.Program)) : Target.Open.Iface :=
  ifaceOfTagged (srcs.map fun (path, p) => (p, tagOf path))

/-- The compiled unit as the linked-image check's input: its sections as
pieces (each anchored by its start label, with its alignment, which the
check asks of its placement), its symbols, its writable objects
(`Object.component`'s data), its hidden symbols (`visProblems`) and its
table of volatile accesses (`Obj.vols`, which the check carries into the
placed component unchecked). -/
def unitOfObj (name : String) (o : Backend.X64.Obj) : Target.ImageCheck.CompiledUnit where
  name
  pieces := o.sections.map fun s => { kind := s.kind, dirs := s.dirs, align := s.align }
  defs := o.defs
  writable := o.writable
  hidden := o.asm.symbols.filterMap fun s =>
    if s.binding != .local && s.visibility == .hidden then some s.name else none
  vols := o.vols

/-- Does a unit among `us` have code or data that the linked-image check
compares with the image (a piece with a directive of nonzero size, or a
common definition, whose storage the common-aware check establishes:
docs/design/COMMON-EVIDENCE.md, section 5.6)? A unit of declarations
alone has none, so a check of it alone compares nothing (PR 61's second
review). A common-only unit has no piece, and is checked all the same. -/
def hasCheckedBytes (us : List Target.ImageCheck.CompiledUnit) : Bool :=
  us.any fun u => u.pieces.any (fun p => p.dirs.any (·.size > 0)) || u.defs.any (·.form != .regular)

/-- The foreign functions the units `ps` refer to, with their contracts:
the prototyped declarations of external functions no unit defines, and
those without a prototype and with no parameter list (`T f();`), each
in a unit that refers to the function (`ImageCheck.protosOf`), each with
its prototype's contract, or for `T f();` the contract of arity zero its
admitted calls, which pass no argument, give, when no unit has a call
through a pointer that passes an argument (`ImageCheck.argCallInd`,
issue #1437; with one, `f` has no contract here, and the link needs it
from `--foreign`)
(`ImageCheck.protoOf`: its numbers of INTEGER-class parameters, pointers
included, and of SSE-class ones, `float` and `double`, and its result's
class; of a variadic one, its fixed parameters' (those the prototype specifies)). The floats
slice admits `float` and `double` parameters and results, so a contract
derived here may have SSE-class parameters and an SSE-class result
(a declared `double ext(double);`). The contracts stay after PR C3, which
removes the link model's arity gates (`LinkError.arity`, `noArity`) but
not the prototype comparison that reads them (`ImageCheck.arityProblems`)
or the contract rule. -/
def foreignOf (ps : List LeanCFrontend.Ast.Program) : List Target.ImageCheck.ForeignFn :=
  (Target.ImageCheck.protosOf { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }).eraseDups

/-- The functions of the C units `ps` whose contract `foreignOf` withholds
(`ImageCheck.unprotoNeed`, issue #1437) and that no contract of `foreign`
names, as problems (`ImageCheck.unprotoProblems`): the driver's check
after a link and `--check-image` refuse the image with any, whether or not
the lowered code mentions the function. -/
def unprotoMissing (ps : List LeanCFrontend.Ast.Program) (foreign : List Target.ImageCheck.ForeignFn) : List String :=
  (Target.ImageCheck.unprotoProblems (Target.ImageCheck.unprotoNeed
    { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }) foreign).map toString

end Driver.CUnit
