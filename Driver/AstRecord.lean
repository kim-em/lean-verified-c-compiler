/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CUnit
import Driver.Frozen
import Driver.Pins
import Driver.Sha256
import LeanCFrontend.Ast.Json
import LeanCFrontend.Check.Checker

/-!
# AST records (`-fvcc-ast-record=FILE`, `--check-ast-record=`)

The sidecar record of one compiled C unit, which ties the object to the
AST it was compiled from (docs/LVCC-COMPILE.md, issue #290). It is a JSON
object, its members in a fixed order, written in one line: `encode`
renders it, and the same inputs give the same bytes. The format, its
version and every member are documented in docs/LVCC-COMPILE.md, *The
record*. Two producers write it: `lean-cc -c` (`producer.input`
`"c-source"`, `toJson`) and the frozen-AST compile API (`lean-cc
--compile-frozen`, `"frozen-ast"`, `frozenToJson`; docs/LVCC-COMPILE.md,
*Frozen units*). Both record a program only when its encoding reads back
as the program itself (`Frozen.roundTrip`).

The record is not trusted for soundness. `checkWith` (`lean-cc
--check-ast-record=REC OBJ`) recomputes everything in it that the object
and the embedded post-intake unit determine: the object's digest, the
unit's digest and canonical encoding, the unit's compilation
(`CUnit.compileProgram`, at the identity's level,
`config.codegen.optLevel`, which returns `compileUnit`'s `Obj`; the main
theorems' `Compile.compileObj` projects it to their `Object` with
`X64.Obj.toObject`, `CUnit.compileProgram_eq`) and
the printed assembly's digest, and the object's own unit record
(`.note.vcc.unit`, `UnitRecord`), whose hash, tag and level must be those
of the replayed compilation, and whose visibility (a source note's) must
be the record's `config.codegen.visibility`. The intake is replayed from the record's
pre-intake AST and intake inputs: a C source's system files, or a frozen
unit's manifest and pinned record (`checkFrozen`: `FrozenIntake.pruned`,
and only when its unit differs from the record's,
`FrozenIntake.checkPruned` for the intake's diagnostic), never from
source.
-/

namespace Driver.AstRecord

open LeanCFrontend VerifiedCC

/-- The record's format word. -/
def formatName : String := "vcc-ast-record"

/-- The record's format version: 2 since the profile names its edition
(`config.profile.std`), which version 1's did not; 3 since the
visibility became a theorem input (`Opts.hiddenDefault`, #245); 4 since
the proof identity names the optimisation level too
(`config.codegen.optLevel`, `identity`, #424), which version 3's left
as provenance, and a frozen unit is compiled and replayed at it. A
record of another version is refused (`producerOf`) after its JSON is
parsed and checked for repeated members and its `format` read, and
before its producer and other fields are read; no older version is read compatibly (greenfield), and
version 4 also required the PIC fields, as every later version does,
7 too (`config.codegen.pic`, and in a C source's record `source.pic`; a frozen
unit's has no `source`). 5 since the debug settings are recorded
(`config.codegen.debugLevel` and `dwarfVersion`) and the proof identity
names `Compile.Opts.debugLines` (`identity`, D1b3a); 6 since the debug
prefix maps are recorded (`config.codegen.debugPrefixMap`) and the proof
identity names them (`Compile.Opts.debugPrefixMap`, D1b3b). A C source's
record names the files its preprocessing read (`source.reads`, for the
tracker's sample theorems, docs/design/TRACKER-THEOREMS.md section 3.6)
since version 6 too: the version is no compatibility discriminator
(docs/LVCC-COMPILE.md). 7 since the profile names its trailing-array
level (`config.profile.flexArrays`, `C.Profile.flexArrays`; slice S2a of
#1037), which a record of version 6 lacks and `profileOf?` refuses
without. The current writer of version 7 also records the
preprocessing's `__has_include`, `__has_include_next` and `__has_embed`
lookups (`source.lookups`, #1482), which a record of the earlier
version-7 writer lacks and the check refuses without. -/
def formatVersion : Nat := 7

/-- The kind of intake inputs a record of a C source carries: the sorted
set of presumed file names (which `#line` can change) of tokens with
`sysFile = true`, whose presumed file is a system header by its include
context (not `sysHeader`, the token's own flag, which `#pragma GCC
system_header` in a quoted header also sets), which `Slice.prune` reads. -/
def systemFilesKind : String := "system-files"

/-- The kind of intake inputs a record of a frozen unit carries: the
canonical text of the manifest (`FrozenIntake.manifestText`) and of the
pinned record (`Pinned.Record.render`) of its elaboration, from which the
interim classification is computed (`SystemFiles.systemFiles`, through
`FrozenIntake.pruned`). -/
def pinnedRecordKind : String := "pinned-record"

/-- What a record of a unit compiled from C source (`lean-cc -c`) is made
of. -/
structure Source where
  /-- `lean-cc`'s version string. -/
  version : String
  /-- SHA-256 of the running `lean-cc` executable (`executableSha256`). -/
  executableSha256 : String
  /-- The intake of the unit (`frontendSliceFull`). -/
  intake : Intake
  /-- The canonical encoding of `intake.unit` (`JsonCodec.encodeChecked`). -/
  unitDocument : String
  /-- The options the unit was compiled with (`Compile.Opts`). -/
  opts : Compile.Opts
  /-- The path the tag is derived from (`CUnit.tagOf`): `CUnit.canonical`
  of the source, its real path, or the path as given when it has none. -/
  tagPath : String
  /-- The driver's code-generation settings, its PIE level and its PIC
  level (`Options.picLevel`). -/
  codegen : Codegen
  pieLevel : Nat
  picLevel : Nat
  /-- The object's bytes, and the printed assembly it was assembled from. -/
  object : ByteArray
  asm : String
  /-- The object's own unit record (`CUnit.recordOf`). -/
  note : UnitRecord.Record

/-- A profile, field by field. -/
def profileJson (p : C.Profile) : Json :=
  .obj #[("aliasing", .str (match p.aliasing with | .unchecked => "unchecked")),
         ("restrict", .str (match p.restrict with | .ignored => "ignored")),
         ("fpContract", .str (match p.fpContract with | .off => "off")),
         ("loops", .str (match p.loops with | .preserved => "preserved")),
         ("overflow", .str (match p.overflow with | .undefined => "undefined")),
         ("std", .str (match p.std with | .c99 => "c99" | .c17 => "c17")),
         ("flexArrays", .num p.flexArrays.val)]

/-- Is `j` the object `e`, its members in any order (each once)? -/
def sameMembers (j e : Json) : Bool :=
  match j, e with
  | .obj fs, .obj gs =>
    fs.size == gs.size && gs.all (fun (k, v) => (fs.filter (·.1 == k)).map (·.2.render) == #[v.render])
  | _, _ => false

def visibilityName : Visibility → String
  | .default => "default" | .hidden => "hidden" | .internal => "internal" | .protected => "protected"

/-- `n` as a JSON number. -/
def num (n : Nat) : Json := .num n

/-- The natural number a JSON number is, whatever its spelling (`1`,
`1.0`, `10e-1`), if it is one (with a positive exponent, at most 400 trailing
zeros, as the frontend's `Json.int?`). -/
def natOf? : Json → Option Nat
  | .num m e =>
    if m < 0 then none
    -- Zero first, and the power bounded, so that a spelling such as
    -- `0e-1000000000` or `1e1000000000` is not expanded.
    else if m == 0 then some 0
    else if e ≥ 0 then (if e ≤ 400 then some (m.toNat * 10 ^ e.toNat) else none)
    -- A nonzero value with fewer digits than `-e` is not an integer.
    else if (-e).toNat > (toString m.toNat).length then none
    else if m.toNat % 10 ^ (-e).toNat == 0 then some (m.toNat / 10 ^ (-e).toNat) else none
  | _ => none

/-- The profile a record names, if it is one (`profileJson`, its members
in any order, each once): today `C.Profile.ofStd` of an edition at a
trailing-array level from 0 to 3 (`flexArrays`, a member it must have,
read by value as the other numeric members are, `natOf?`), the choice
fields having one value each. -/
def profileOf? (j : Json) : Option C.Profile := do
  let .obj fs := j | none
  let some (_, v) := fs.find? (·.1 == "flexArrays") | none
  let n ← natOf? v
  if h : n < 4 then
    -- The level spelled canonically, so that the members compare as text.
    let canon := Json.obj (fs.map fun (k, w) => (k, if k == "flexArrays" then .num n else w))
    ([C.Std.c99, .c17].map fun e => { C.Profile.ofStd e with flexArrays := ⟨n, h⟩ }).find?
      fun p => sameMembers canon (profileJson p)
  else none

/-- Debug prefix maps (`Compile.Opts.debugPrefixMap`) as a record holds
them: a list of `[OLD, NEW]` pairs, in command-line order. -/
def mapsJson (maps : List (String × String)) : Json :=
  .arr (maps.map fun (a, b) => Json.arr #[.str a, .str b]).toArray

/-- The `config.codegen` member: the effective code-generation settings,
with the PIE and PIC levels. -/
def codegenJson (c : Codegen) (pie pic : Nat) : Json :=
  .obj #[("optLevel", .str (optLevelName c.optLevel)), ("pie", num pie), ("pic", num pic),
         ("visibility", .str (visibilityName c.visibility)),
         ("functionSections", .bool c.functionSections),
         ("dataSections", .bool c.dataSections),
         ("stackClashProtection", .bool c.stackClashProtection),
         ("debugLevel", num c.debugLevel),
         ("dwarfVersion", num (if c.debugLines then c.dwarfVersionOf else 0)),
         ("debugPrefixMap", mapsJson c.debugPrefixMap)]

/-- The members both producers' records begin with: the format, the
producer (`input` names which), the toolchain, the pins, and the
pre-intake AST (`ast`, its canonical encoding `doc`). -/
def head (version exe input doc : String) (sha : String := Sha256.hashString doc) : Array (String × Json) := #[
    ("format", .str formatName), ("version", num formatVersion),
    ("producer", .obj #[("tool", .str "lean-cc"), ("version", .str version), ("input", .str input),
                        ("executableSha256", .str exe)]),
    ("toolchain", .obj #[("pinned", .str Pins.toolchain), ("leanVersion", .str Lean.versionString),
                         ("leanGithash", .str Lean.githash)]),
    ("pins", .obj (Pins.packages.toArray.map fun (k, v) => (k, .str v))),
    ("ast", .obj #[("encoding", .str Ast.JsonCodec.formatName), ("encodingVersion", num Ast.JsonCodec.formatVersion),
                   ("sha256", .str sha), ("document", .str doc)])]

/-- The `object` member: the object's digest and size, and its printed
assembly's digest. -/
def objectJson (object : ByteArray) (asm : String) : Json :=
  .obj #[("sha256", .str (Sha256.hashBytes object)), ("size", num object.size),
         ("asmSha256", .str (Sha256.hashString asm))]

/-- The `config` member: the unit tag (`{tag, namespace, root, path}`:
the tag `compileProgram` takes, and what it is derived from; a C
source's has no namespace or root, and its path is `source.canonical`:
the resolved source path, or the path as given when it has none), the profile, and the effective code-generation settings. -/
def configJson (s : Source) : Json :=
  .obj #[("unitTag", .obj #[("tag", .str s.opts.unitTag), ("namespace", .null), ("root", .null),
                             ("path", .str s.tagPath)]),
         ("profile", profileJson s.opts.profile),
         ("codegen", codegenJson s.codegen s.pieLevel s.picLevel)]

/-- The `intakeInputs` member of a C source's record. -/
def intakeInputsJson (sys : Std.HashSet String) : Json :=
  .obj #[("kind", .str systemFilesKind),
         ("systemFiles", .arr ((sys.toArray.qsort (· < ·)).map .str))]

/-- The `source.reads` member of a C source's record: the files whose
contents the frontend's built-in preprocessor read (`Intake.reads`:
headers and `#embed` resources, not the main file), as it named them,
sorted and each once; `null` with the host preprocessor, which does not
report them. -/
def readsJson : Option (List String) → Json
  | none => .null
  | some rs => .arr ((rs.eraseDups.toArray.qsort (· < ·)).map .str)

/-- Is `rs` sorted, each entry once, as `readsJson` writes it? -/
def readsCanonical (rs : List String) : Bool :=
  (rs.zip (rs.drop 1)).all fun (a, b) => a < b

/-- One entry of `source.lookups` (`FileLookup`): an object of the
members `op`, `name`, `quoted`, `dir`, `start` and `found`, in that
order, `dir` and `found` `null` when there is none. -/
def lookupJson (l : FileLookup) : Json :=
  .obj #[("op", .str l.op), ("name", .str l.name), ("quoted", .bool l.quoted),
         ("dir", (l.dir.map Json.str).getD .null), ("start", num l.start),
         ("found", (l.found.map Json.str).getD .null)]

/-- The `source.lookups` member of a C source's record: the lookups of
`__has_include`, `__has_include_next` and `__has_embed` the built-in
preprocessor made (`Intake.lookups`, issue #1482), a found file and an absent one alike,
each once, sorted by their JSON text (`lookupJson`, rendered), which
determines the entry; `null` with the host preprocessor, as `reads`
is. -/
def lookupsJson : Option (List FileLookup) → Json
  | none => .null
  | some ls =>
    let es := (ls.toArray.map fun l => let e := lookupJson l; (e.render, e)).qsort (·.1 < ·.1)
    .arr <| (es.foldl (init := #[]) fun (acc : Array (String × Json)) x =>
      if acc.back?.map (·.1) == some x.1 then acc else acc.push x).map (·.2)

/-- The lookup an entry of `source.lookups` is (`lookupJson`), if it is
one: exactly its six members, in their order, of their types, `op` one
of `fileLookupOps`, `start` a natural number. -/
def lookupOf? : Json → Option FileLookup
  | .obj #[("op", .str op), ("name", .str name), ("quoted", .bool quoted), ("dir", dir), ("start", start),
           ("found", found)] => do
    unless fileLookupOps.contains op do none
    let dir ← match dir with | .null => some none | .str d => some (some d) | _ => none
    let found ← match found with | .null => some none | .str f => some (some f) | _ => none
    let start ← natOf? start
    some { op, name, quoted, dir, start, found }
  | _ => none

/-- Is `es` the `source.lookups` of some lookups, as `lookupsJson` writes
it: each entry a lookup (`lookupOf?`) in its canonical form, the entries
sorted by their JSON text, each once? -/
def lookupsCanonical (es : List Json) : Bool :=
  es.all (fun e => (lookupOf? e).any (lookupJson · == e)) &&
    let ts := es.map (·.render)
    (ts.zip (ts.drop 1)).all fun (a, b) => a < b

/-- **The record** of a unit compiled from C source, as JSON. -/
def toJson (s : Source) : Except String Json := do
  -- The record names the code model by the PIE and PIC levels (`identity`).
  unless s.pieLevel ≤ 2 do
    throw "the PIE level is not 0, 1 or 2"
  unless s.picLevel ≤ 2 do
    throw "the PIC level is not 0, 1 or 2"
  unless s.picLevel == 0 || s.pieLevel == 0 do
    throw "a nonzero PIC level needs PIE level 0"
  unless s.opts.codeModel == CUnit.codeModelOf s.pieLevel s.picLevel do
    throw "the unit's code model is not the one of its PIE and PIC levels"
  unless s.note.pie == s.pieLevel && s.note.pic == s.picLevel do
    throw "the unit record's PIE or PIC level is not the compile's"
  -- The record names the level by `opts` (`identity`), which the note
  -- and the code-generation settings must agree with (the check compares
  -- the note's level with the record's).
  unless s.note.level == s.opts.optLevel do
    throw "the unit record's optimisation level is not the compile's"
  -- The trailing-array level, which the check compares likewise.
  unless s.note.flexArrays == s.opts.profile.flexArrays do
    throw "the unit record's trailing-array level is not the compile's"
  unless s.codegen.optLevel == s.opts.optLevel do
    throw "the code-generation settings' optimisation level is not the compile's"
  -- The record names `Opts.hiddenDefault` by `codegen.visibility`, which
  -- is default or hidden (`hiddenOf` reads no other).
  unless s.codegen.visibility == .default || s.codegen.visibility == .hidden do
    throw "the unit's visibility is not default or hidden"
  unless s.opts.hiddenDefault == s.codegen.hidden && s.note.hidden == s.codegen.hidden do
    throw "the unit's visibility is not the one of its code-generation settings"
  -- The stack-clash setting, under which the check re-runs the
  -- dynamic-allocation gate (`stackClashOf`), is the note's.
  unless s.note.stackClash == s.codegen.stackClashProtection do
    throw "the unit record's stack-clash setting is not the one of its code-generation settings"
  -- The debug settings: the note's, and `Opts.debugLines` the level's.
  unless s.note.debugLevel == s.codegen.debugLevel &&
      s.note.dwarfVersion == (if s.codegen.debugLines then s.codegen.dwarfVersionOf else 0) do
    throw "the unit record's debug settings are not the ones of its code-generation settings"
  unless s.opts.debugLines == s.codegen.debugLines do
    throw "the unit's line rows are not the ones of its debug level"
  -- The debug prefix maps: the note's and `Opts.debugPrefixMap` the
  -- settings'.
  unless s.note.debugMaps == s.codegen.debugPrefixMap && s.opts.debugPrefixMap == s.codegen.debugPrefixMap do
    throw "the unit's debug prefix maps are not the ones of its code-generation settings"
  -- No compilation directory or maps at level 0, as the note's decode
  -- requires (`UnitRecord.decode`).
  unless s.note.debugLevel != 0 || (s.note.compDir.isEmpty && s.note.debugMaps.isEmpty) do
    throw "the unit record has a compilation directory or debug prefix maps at debug level 0"
  -- Above it, the directory a compile gives, as the note's decode
  -- requires (`UnitRecord.compDirProblem`).
  if let some e := UnitRecord.compDirProblem s.note.debugLevel s.note.cwd s.note.debugMaps s.note.compDir then
    throw s!"the unit record is refused: {e}"
  -- And a pair `debugOf` reads back: level 0 with version 0, or level 1
  -- or 2 with a version from 2 to 5.
  unless (s.note.debugLevel == 0 && s.note.dwarfVersion == 0) ||
      ((s.note.debugLevel == 1 || s.note.debugLevel == 2) && 2 ≤ s.note.dwarfVersion && s.note.dwarfVersion ≤ 5) do
    throw "the unit's debug settings are not level 0, or level 1 or 2 with a DWARF version from 2 to 5"
  -- The profile's edition is the one the note's dialect selects, as the
  -- check asks (`checkWith`).
  unless editionOf (if s.note.std.isEmpty then none else some s.note.std) == some s.opts.profile.std do
    throw "the profile's edition is not the one the unit record's dialect selects"
  -- Each program recorded only when its encoding reads back as itself
  -- (`Frozen.roundTrip`, #480).
  let elaborated ← Frozen.roundTrip "the elaborated program" s.intake.elaborated
  let unitDoc ← Frozen.roundTrip "the unit" s.intake.unit
  unless unitDoc == s.unitDocument do throw "the unit document is not the unit's canonical encoding"
  let n := s.note
  pure <| .obj (head s.version s.executableSha256 "c-source" elaborated ++ #[
    ("intakeInputs", intakeInputsJson s.intake.systemFiles),
    ("unit", .obj #[("sha256", .str (Sha256.hashString s.unitDocument)), ("document", .str s.unitDocument)]),
    ("config", configJson s),
    ("object", objectJson s.object s.asm),
    ("source", .obj #[("noteFormat", .str UnitRecord.version), ("path", .str n.path),
                      ("canonical", .str n.canonical), ("cwd", .str n.cwd), ("std", .str n.std),
                      ("noWarnings", .bool n.noWarnings), ("pie", num n.pie), ("pic", num n.pic),
                      ("cppArgs", .arr (n.cppArgs.toArray.map .str)), ("cpath", .str n.cpath),
                      ("cIncludePath", .str n.cIncludePath), ("compDir", .str n.compDir),
                      ("transDate", .str n.transDate), ("transTime", .str n.transTime),
                      ("reads", readsJson s.intake.reads),
                      ("lookups", lookupsJson s.intake.lookups)])])

/-- The record's text: its JSON, then a newline. -/
def encode (s : Source) : Except String String := return (← toJson s).render ++ "\n"

/-- What a record of a frozen unit (`lean-cc --compile-frozen`) is made
of. -/
structure FrozenSource where
  version : String
  executableSha256 : String
  /-- The compile, with its inputs and settings (`Frozen.Output`). -/
  out : Frozen.Output
  /-- The object's bytes. -/
  object : ByteArray

/-- **The record** of a frozen unit, as JSON: the members of a C source's
record (`toJson`), with the intake inputs of kind `pinnedRecordKind`, the
unit tag's namespace, root and path (`Frozen.tagOf`), and a `frozen`
member (the note's format, the manifest's digest and the logical primary
file) in place of `source`. -/
def frozenToJson (s : FrozenSource) : Json :=
  let o := s.out
  .obj (head s.version s.executableSha256 "frozen-ast" o.astDocument o.astSha256 ++ #[
    ("intakeInputs", .obj #[("kind", .str pinnedRecordKind),
                            ("manifest", .str (FrozenIntake.manifestText o.input.manifest)),
                            ("record", .str o.input.record.render)]),
    ("unit", .obj #[("sha256", .str (Sha256.hashString o.unitDocument)), ("document", .str o.unitDocument)]),
    ("config", .obj #[("unitTag", .obj #[("tag", .str o.note.tag), ("namespace", .str o.note.ns),
                                          ("root", .str o.note.root), ("path", .str o.note.path)]),
                      ("profile", profileJson o.opts.profile),
                      -- The stack-clash setting is copied from `out.note`;
                      -- that the object's note is that one is the CLI's
                      -- check (`Main`), and the record check rejects a
                      -- disagreement.
                      ("codegen", codegenJson { o.settings.codegen with stackClashProtection := o.note.stackClash } o.note.pie 0)]),
    ("object", objectJson s.object o.asm),
    ("frozen", .obj #[("noteFormat", .str UnitRecord.frozenVersion),
                      ("manifest", .str o.input.record.manifest), ("main", .str o.input.record.main)])])

/-- The text of a frozen unit's record: its JSON, then a newline. -/
def frozenEncode (s : FrozenSource) : String := (frozenToJson s).render ++ "\n"

/-- SHA-256 of the running `lean-cc` executable (`/proc/self/exe`,
through the process directory `/proc/self` resolves to, so that a `/proc`
of another PID namespace names this process too; the
file the process runs even if its path was replaced meanwhile; else
`IO.appPath`), by the
host's `sha256sum` (coreutils): the executable is large (about 150 MB),
which `Sha256.hashBytes` takes seconds for. Not trusted for soundness:
the record names the compiler, and the check of a C source record
compares it with its own (a frozen record's is provenance: its check
does not hash the executable).
lean-cc must be run directly: started through the dynamic loader, the
process's executable is the loader (outside the threat model,
docs/DRIVER.md). -/
def executableSha256 : IO String := do
  let procSelf : Option System.FilePath ←
    try pure (some (← IO.FS.realPath (System.FilePath.mk "/proc/self"))) catch _ => pure none
  -- `IO.appPath` only as the fallback (on Linux it reads /proc too).
  let exe : String ← match procSelf with
    | some d =>
      let e : System.FilePath := d / "exe"
      if ← e.pathExists then pure e.toString else pure (← IO.appPath).toString
    | none => pure (← IO.appPath).toString
  let out ← IO.Process.output { cmd := "sha256sum", args := #["--", exe], env := #[("LC_ALL", some "C")] }
  -- GNU sha256sum escapes a name with a backslash or newline, and then
  -- starts its line with a backslash.
  let line := if out.stdout.startsWith "\\" then (out.stdout.drop 1).toString else out.stdout
  let d := (line.take 64).toString
  if out.exitCode != 0 || d.length != 64 || !d.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    throw (IO.userError s!"lean-cc: sha256sum of {exe} failed: {out.stderr.trimAscii}")
  return d

/-! ## Reading and checking a record -/

/-- The member `k` of `j`, or why there is none. -/
def field (j : Json) (path : List String) : Except String Json :=
  path.foldlM (init := j) fun j k => match j.get? k with
    | some v => .ok v
    | none => .error s!"the record has no member '{".".intercalate path}'"

/-- Is the member at `path` of `j` the natural number `n` (`natOf?`)? -/
def isNat (j : Json) (path : List String) (n : Nat) : Bool :=
  match field j path with
  | .ok v => natOf? v == some n
  | .error _ => false

def strField (j : Json) (path : List String) : Except String String := do
  match ← field j path with
  | .str s => pure s
  | _ => throw s!"the record's '{".".intercalate path}' is not a string"

/-- Does no object in `j` repeat a member name? `Json.get?` reads the
first of repeated members, other readers the last, so a record with
repeated members could name one unit to the check and another to its
consumer: it is refused. -/
partial def noRepeats : Json → Bool
  | .obj fs =>
    let ks := fs.map (·.1)
    (ks.toList.eraseDups.length == ks.size) && fs.all (noRepeats ·.2)
  | .arr xs => xs.all noRepeats
  | _ => true

/-- A record's PIE level, `config.codegen.pie`: 0, 1 or 2 (as a unit
record's, `UnitRecord.decode`). -/
def pieLevelOf (j : Json) : Except String Nat := do
  let some pie := (natOf? (← field j ["config", "codegen", "pie"])).filter (· ≤ 2)
    | throw "the record's PIE level is not 0, 1 or 2"
  return pie

/-- A record's PIE and PIC levels, `config.codegen.pie` and
`config.codegen.pic`: the PIC level is 0, 1 or 2, and 0 unless the PIE
level is 0 (as a unit record's, `UnitRecord.codeModelOfWord`). -/
def levelsOf (j : Json) : Except String (Nat × Nat) := do
  let pie ← pieLevelOf j
  let some pic := (natOf? (← field j ["config", "codegen", "pic"])).filter (· ≤ 2)
    | throw "the record's PIC level is not 0, 1 or 2"
  unless pic == 0 || pie == 0 do
    throw "the record's nonzero PIC level needs PIE level 0"
  return (pie, pic)

/-- `Compile.Opts.hiddenDefault` of a record: whether its
`config.codegen.visibility` is `hidden`; `default` is the other value
the verified backend compiles under (`protected` and `internal` it
refuses, so no record has them). -/
def hiddenOf (j : Json) : Except String Bool := do
  match ← strField j ["config", "codegen", "visibility"] with
  | "hidden" => return true
  | "default" => return false
  | v => throw s!"the record's visibility '{v}' is not default or hidden"

/-- A record's `config.codegen.stackClashProtection`: whether the unit was
compiled under `-fstack-clash-protection`, under which its check re-runs
the dynamic-allocation gate (`CUnit.dynAllocGate`; `checkSource`,
`checkFrozen`) and which the object's unit record must also name. Not a
theorem input (no `Compile.Opts` field: the flag changes no code), so not
in the proof identity (`identityOfInputs`). -/
def stackClashOf (j : Json) : Except String Bool := do
  match ← field j ["config", "codegen", "stackClashProtection"] with
  | .bool b => return b
  | _ => throw "the record's stack-clash setting is not a boolean"

/-- A record's debug level, `config.codegen.debugLevel`: 0, 1 or 2. The
proof identity reads it alone (`identityOfInputs`: whether it is above
0 is `Compile.Opts.debugLines`); `debugOf` reads it with the version. -/
def debugLevelOf (j : Json) : Except String Nat := do
  let some l := (natOf? (← field j ["config", "codegen", "debugLevel"])).filter (· ≤ 2)
    | throw "the record's debug level is not 0, 1 or 2"
  return l

/-- A record's debug settings, `config.codegen.debugLevel` and
`config.codegen.dwarfVersion`: the level 0, 1 or 2, and the DWARF version
0 at level 0, else 2 to 5 (as a unit record's, `UnitRecord.debugOfWord`).
At a level above 0 the unit is compiled with line rows
(`Compile.Opts.debugLines`); the version is an assembler option, outside
the assembly. -/
def debugOf (j : Json) : Except String (Nat × Nat) := do
  let l ← debugLevelOf j
  let some v := natOf? (← field j ["config", "codegen", "dwarfVersion"])
    | throw "the record's DWARF version is not a number"
  unless (l == 0 && v == 0) || (l > 0 && 2 ≤ v && v ≤ 5) do
    throw "the record's DWARF version is not 0 at debug level 0, or from 2 to 5 above it"
  return (l, v)

/-- A record's debug prefix maps, `config.codegen.debugPrefixMap`: a list
of `[OLD, NEW]` string pairs (`mapsJson`), in command-line order. The
proof identity reads them as they are (`identityOfInputs`); `debugMapsOf`
also requires none at debug level 0, where the driver compiles with
none (`Codegen.debugPrefixMap`). -/
def mapsOf (j : Json) : Except String (List (String × String)) := do
  match ← field j ["config", "codegen", "debugPrefixMap"] with
  | .arr xs => xs.toList.mapM fun
      | .arr #[.str a, .str b] => .ok (a, b)
      | _ => .error "the record's debug prefix maps are not pairs of strings"
  | _ => throw "the record's debug prefix maps are not a list"

/-- A record's debug prefix maps (`mapsOf`), none at debug level 0. -/
def debugMapsOf (j : Json) : Except String (List (String × String)) := do
  let m ← mapsOf j
  if (← debugLevelOf j) == 0 && !m.isEmpty then
    throw "the record has debug prefix maps at debug level 0, where no name is written"
  return m

/-- The name of a code model in a record's proof identity. -/
def codeModelName : VerifiedAsm.CodeModel → String
  | .nonPic => "nonPic"
  | .pie => "pie"
  | .pic => "pic"

/-- **The proof identity** of a record (#293, section 6): the canonical
encodings of the theorems' own inputs for the unit, the post-intake unit
(`unit.document`) and its `Compile.Opts` (the tag, `config.unitTag.tag`,
the profile, `config.profile`, the code model of the PIE and PIC
levels, `CUnit.codeModelOf` of `config.codegen.pie` and `.pic`,
`hiddenDefault`, whether `config.codegen.visibility` is `hidden`, the
optimisation level, `config.codegen.optLevel`: version 4; and
`debugLines`, whether `config.codegen.debugLevel` is above 0: version 5;
and `debugPrefixMap`, `config.codegen.debugPrefixMap`: version 6;
docs/design/OPT.md, *Separate links replay the level*). Provenance is left out: the
pre-intake AST and the intake inputs (which the check replays,
`checkWith`), what the tag is derived from, the levels beyond their code
model and the other code-generation settings, how the record was produced (`producer`, `toolchain`, `pins`)
and the object. Two records name the same theorem input exactly when
their identities are equal strings: the comparison is of the encodings,
not of their digests. That equal encodings are equal programs holds
because both producers record a unit only when its encoding decodes to
the unit itself, compared structurally (`Frozen.roundTrip`, #480): a
program the encoding cannot represent exactly gets no record. A link's
identity is the ordered list of its units'. `unit.document` is taken as
it is: a caller compares records the check accepted (whose documents
are canonical) or documents it encoded itself
(`Ast.JsonCodec.encodeChecked`, of a program it has checked the same way:
`Frozen.roundTrip`); two encodings of one AST spelled differently have
different identities.

This is the encoding alone, of members a caller supplies as theorem
inputs (no format or version is read): a record is compared by
`identity`, which first requires this lean-cc's format and version. -/
def identityOfInputs (j : Json) : Except String String := do
  unless noRepeats j do throw "the record repeats a member name"
  let doc ← strField j ["unit", "document"]
  let some prof := profileOf? (← field j ["config", "profile"])
    | throw "the record's profile is not one this lean-cc knows"
  let (pie, pic) ← levelsOf j
  let hidden ← hiddenOf j
  let some lvl := optLevelOfName? (← strField j ["config", "codegen", "optLevel"])
    | throw "the record's optimisation level is not one this lean-cc knows"
  let dl ← debugLevelOf j
  let maps ← mapsOf j
  return (Json.obj #[("unit", .str doc),
    ("opts", .obj #[("unitTag", .str (← strField j ["config", "unitTag", "tag"])),
                    ("profile", profileJson prof),
                    ("codeModel", .str (codeModelName (CUnit.codeModelOf pie pic))),
                    ("hiddenDefault", .bool hidden),
                    ("optLevel", .str (optLevelName lvl)),
                    ("debugLines", .bool (dl > 0)),
                    ("debugPrefixMap", mapsJson maps)])]).render

/-- **The proof identity of a record** (`identityOfInputs`), for a record
of this lean-cc's format and version only: the members of another
version have another meaning (main's version 3, #469, whose
`config.codegen.optLevel` was provenance, its `-O0` unit compiled with the optional rules, so it is
not version 4's `-O0` input), and are not read as this version's. -/
def identity (j : Json) : Except String String := do
  unless noRepeats j do throw "the record repeats a member name"
  unless (match j.get? "format" with | some (.str f) => f == formatName | _ => false) do
    throw "the file is not an AST record"
  unless isNat j ["version"] formatVersion do
    throw s!"an AST record of another version than this lean-cc's ({formatVersion}) has no identity here"
  -- A record's debug settings are a pair `debugOf` reads back, though
  -- the identity names the level alone, and its maps are none at level 0.
  let _ ← debugOf j
  let _ ← debugMapsOf j
  identityOfInputs j

/-- Do two records name the same unit (`identity`: the same post-intake
program, by `Frozen.roundTrip`, and the same `Compile.Opts`)? As
`identity`, it compares the records' documents as given: it means the
same unit only for records `--check-ast-record` accepted, or documents
the caller's own round trip produced (two unchecked values with one
`"not an AST"` document compare equal). -/
def sameIdentity (a b : Json) : Except String Bool := return (← identity a) == (← identity b)

/-- `cond`, or the error `msg`. -/
def ensure (cond : Bool) (msg : String) : Except String Unit := if cond then .ok () else .error msg


/-- Is `b` an ELF64 little-endian relocatable object (`ET_REL`)? -/
def isRelocatable (b : ByteArray) : Bool :=
  b.size ≥ 64 && b.get! 0 == 0x7f && b.get! 1 == 0x45 && b.get! 2 == 0x4c && b.get! 3 == 0x46 &&
    b.get! 4 == 2 && b.get! 5 == 1 && b.get! 16 == 1 && b.get! 17 == 0

/-- The strings of a JSON array, or why it is not one. -/
def strings (what : String) : Json → Except String (List String)
  | .arr xs => xs.toList.mapM fun | .str s => .ok s | _ => .error s!"the record's {what} are not strings"
  | _ => .error s!"the record's {what} are not a list"

/-- The replay of a C source's record `j` (`producer.input`
`"c-source"`): its intake from the recorded system files `sys`
(`sourceInputs`), its compile with the recorded tag (derived from the
source path), and the object's unit record (`UnitRecord.Record`), with
the source block. `p` is the record's pre-intake AST, `doc` its unit
document, `q` that unit, `notes` the object's unit records. -/
def checkSource (j : Json) (sys : List String) (p q : Ast.Program) (doc : String) (notes : List String) :
    Except String Unit := do
  -- The intake, replayed: the elaborated AST the record embeds, pruned by
  -- the recorded system files, is exactly the unit.
  ensure ((Ast.JsonCodec.encodeChecked (Frontend.Slice.prune sys.contains p)).toOption == some doc)
    "the record's unit is not the intake of its AST (pruned by its system files)"
  let tag ← strField j ["config", "unitTag", "tag"]
  let some prof := profileOf? (← field j ["config", "profile"])
    | throw "the record's profile is not one this lean-cc compiles under"
  let (pie, pic) ← levelsOf j
  let hidden ← hiddenOf j
  -- The level the identity names (`identity`), which the unit is
  -- recompiled at and which the object's note must also record.
  let some lvl := optLevelOfName? (← strField j ["config", "codegen", "optLevel"])
    | throw "the record's optimisation level is not one this lean-cc compiles at"
  -- The dynamic-allocation gate, under the recorded setting.
  let sc ← stackClashOf j
  CUnit.dynAllocGate "the record's unit" sc q
  -- With line rows at the recorded debug level.
  let (dl, dv) ← debugOf j
  let dm ← debugMapsOf j
  let ob ← CUnit.compileProgram "the record's unit" tag prof (CUnit.codeModelOf pie pic) hidden lvl (dl > 0) dm q
  let asm := ob.asm.print
  ensure ((← strField j ["object", "asmSha256"]) == Sha256.hashString asm)
    "the record's unit compiles to other assembly than the record names"
  -- The object's own unit record: the one compilation that made it.
  let [n] := notes | throw s!"the object carries {notes.length} lean-cc unit records, not one"
  let d ← UnitRecord.decode n
  ensure (d.tag == tag && d.level == lvl && d.hash == UnitRecord.hex16 (UnitRecord.fnv1a64 asm))
    "the object's unit record names another tag, optimisation level or assembly than the record's unit compiles to"
  -- The provenance the note also records: the source, the tag's path,
  -- the dialect, the PIE and PIC levels, the visibility, the stack-clash
  -- setting, the debug level and DWARF version (the pair, compared
  -- exactly, though levels 1 and 2 compile to the same assembly), the
  -- debug prefix maps, the compilation directory, the
  -- preprocessing inputs, and the date and time of translation. (`codegen`'s section switches change no
  -- compiled code and are informational.)
  let jn (b : Bool) : Json := .bool b
  ensure ((← strField j ["source", "noteFormat"]) == UnitRecord.version &&
      (← strField j ["source", "path"]) == d.path && (← strField j ["source", "canonical"]) == d.canonical &&
      (← strField j ["source", "cwd"]) == d.cwd && (← strField j ["config", "unitTag", "path"]) == d.canonical &&
      (← strField j ["source", "std"]) == d.std &&
      (← field j ["source", "noWarnings"]).render == (jn d.noWarnings).render &&
      isNat j ["source", "pie"] d.pie && pie == d.pie && isNat j ["source", "pic"] d.pic && pic == d.pic &&
      hidden == d.hidden && sc == d.stackClash && dl == d.debugLevel && dv == d.dwarfVersion && dm == d.debugMaps &&
      (← strings "preprocessor arguments" (← field j ["source", "cppArgs"])) == d.cppArgs &&
      (← strField j ["source", "cpath"]) == d.cpath && (← strField j ["source", "cIncludePath"]) == d.cIncludePath &&
      (← strField j ["source", "compDir"]) == d.compDir &&
      (← strField j ["source", "transDate"]) == d.transDate && (← strField j ["source", "transTime"]) == d.transTime)
    "the object's unit record names another source, directory, dialect, PIE or PIC level, visibility, stack-clash setting, debug setting, compilation directory, preprocessing or date and time of translation than the record"
  -- The files the preprocessor read: provenance the note does not
  -- record and the check cannot replay (it does not preprocess), so
  -- only their form is checked: `null`, or the sorted names, each once.
  match ← field j ["source", "reads"] with
  | .null => pure ()
  | r => do
    let rs ← strings "files the preprocessor read" r
    ensure (readsCanonical rs) "the record's files the preprocessor read are not sorted, each once"
  -- The lookups of `__has_include`, `__has_include_next` and
  -- `__has_embed` likewise (issue #1482): `null`, or the canonical
  -- entries, sorted, each once.
  match ← field j ["source", "lookups"] with
  | .null => pure ()
  | .arr es =>
    ensure (lookupsCanonical es.toList)
      "the record's file lookups (__has_include, __has_include_next, __has_embed) are not lookups in their canonical form (op, name, quoted, dir, start, found), sorted by their JSON text, each once"
  | _ => throw "the record's file lookups (__has_include, __has_include_next, __has_embed) are not a list"
  -- The profile's edition is the one the dialect selects (`editionOf`).
  ensure (editionOf (if d.std.isEmpty then none else some d.std) == some prof.std)
    "the record's profile names another edition of C than its dialect selects"
  -- And its trailing-array level is the object's unit record's: two
  -- levels can give the same assembly, so this check binds the level,
  -- which the planned rules (S2a) can give different bounds.
  ensure (d.flexArrays == prof.flexArrays)
    s!"the record's profile names trailing-array level {prof.flexArrays.val} (-fstrict-flex-arrays), the object's unit record level {d.flexArrays.val}"
  -- The tag of a C source unit: derived from its resolved path, with no
  -- namespace or root (those are a frozen unit's).
  ensure ((← field j ["config", "unitTag", "namespace"]) == .null && (← field j ["config", "unitTag", "root"]) == .null)
    "the record's unit tag has a namespace or root: for a C source unit, namespace and root must be null"
  ensure (tag == CUnit.tagOf d.canonical)
    "the record's unit tag is not the one lean-cc derives from its source path"

/-- Is `asm`, the frozen unit's recompiled assembly, the assembly the
record `j` names (`checkFrozen`; `replayFrozen`, which returns this
verdict together with the compiled object, so that the caller reports
the compilation however the check ends)? -/
def frozenAsm (j : Json) (asm : String) : Except String Unit := do
  ensure ((← strField j ["object", "asmSha256"]) == Sha256.hashString asm)
    "the record's unit compiles to other assembly than the record names"

/-- The informational code-generation settings of the record `j`, present:
`functionSections` and `dataSections` of their type (their values are
not otherwise checked: they change no compiled code). `visibility` is
a theorem input (`hiddenOf`: default or hidden; a frozen record's must
be default, `checkFrozen`), and `optLevel` is checked by the producer's
replay (`checkSource`, `checkFrozen`: the level the unit is recompiled
at). Checked after the replay (`checkParsed`; `CheckImage.replaySidecar`). -/
def codegenPresent (j : Json) : Except String Unit := do
  let cg ← field j ["config", "codegen"]
  let isBool (k : String) := match cg.get? k with | some (.bool _) => true | _ => false
  ensure (isBool "functionSections" && isBool "dataSections")
    "the record's code-generation settings are not all present, of their types"

/-- The replay of a frozen unit's record `j` (`producer.input`
`"frozen-ast"`, docs/LVCC-COMPILE.md, *Frozen units*): its intake from
the recorded manifest `m` and pinned record `r` (`frozenInputs`;
`FrozenIntake.pruned`, whose result must be the record's unit, checked
by the common stage; never from source), its tag from the recorded
namespace, root and path (`Frozen.tagOf`), its compile, and the object's
frozen unit record (`UnitRecord.FrozenNote`). The other arguments are
`checkSource`'s, but for `notes`: without an object (`none`, the image
check's replay of a sidecar, `CheckImage`), the note the object must
carry is not compared but returned, with the compiled object, the
profile and the printed assembly. With `asm` false (`replayFrozen`
only), the assembly is not compared with the record's (`frozenAsm`):
the caller compares it. -/
def checkFrozen (j : Json) (m : Pinned.Manifest) (r : Pinned.Record) (p q : Ast.Program) (doc : String)
    (notes : Option (List String)) (asm : Bool := true) :
    Except String (UnitRecord.FrozenNote × Backend.X64.Obj × C.Profile × String) := do
  let digest := m.digest
  -- The intake, replayed from the AST and the intake inputs. A pruned
  -- program that is the record's unit passed the unit's checks
  -- (`WellTyped`, the intake's decision) in the common stage, so they are
  -- not repeated; one that is not is checked first (its intake's
  -- diagnostic before the comparison's).
  let u ← FrozenIntake.pruned "the record's AST" m r p
  -- The checks of the definitions the pruning removed, which compare the
  -- AST with its pruned unit (`FrozenIntake.prunedRefs`), whether or
  -- not the pruned program is the record's unit.
  FrozenIntake.prunedRefs "the record's AST" p u
  let same := (Ast.JsonCodec.encodeChecked u).toOption == some doc
  unless same do FrozenIntake.checkPruned "the record's AST" u
  ensure same
    "the record's unit is not the intake of its AST (by its manifest and pinned record)"
  -- The tag, from the namespace and the logical primary file.
  let tag ← strField j ["config", "unitTag", "tag"]
  let ns ← strField j ["config", "unitTag", "namespace"]
  let root ← strField j ["config", "unitTag", "root"]
  let path ← strField j ["config", "unitTag", "path"]
  let (root', path') ← Frozen.rootAndPath m r.main
  ensure (root == root' && path == path') "the record's unit tag names another root or path than its primary file"
  let pkg := (ns.dropEnd (digest.length + 1)).toString
  ensure (ns == Frozen.namespaceOf pkg digest && Frozen.packageOk pkg)
    "the record's unit tag's namespace is not a package name with its manifest's digest"
  ensure (tag == Frozen.tagOf ns root path)
    "the record's unit tag is not the one lean-cc derives from its namespace, root and path"
  let some prof := profileOf? (← field j ["config", "profile"])
    | throw "the record's profile is not one this lean-cc compiles under"
  -- The profile's edition is the one the manifest's dialect selects.
  ensure ((Frozen.editionOf m).toOption == some prof.std)
    "the record's profile names another edition of C than its manifest's dialect selects"
  -- The trailing-array level is the manifest's, which has no such field
  -- yet (a frontend change, docs/design/SUBOBJECT-PTR.md, section 3.8):
  -- its documented default, 0, which `Frozen.compile` compiles at.
  ensure (prof.flexArrays == 0)
    s!"the record's profile names trailing-array level {prof.flexArrays.val} (-fstrict-flex-arrays), but a frozen unit is compiled at level 0: its manifest has no trailing-array field yet, and an absent one means 0"
  let (pie, pic) ← levelsOf j
  -- A frozen compile has no PIC setting: its code model is the PIE
  -- level's (`Frozen.compile`).
  ensure (pic == 0) "the record's PIC level is not 0, the only one a frozen unit is compiled at"
  ensure ((← strField j ["config", "codegen", "visibility"]) == visibilityName .default)
    "the record's visibility is not the default, the only one a frozen unit is compiled with"
  -- The level the identity names (`identity`), which the unit is
  -- recompiled at and which the object's note must also record.
  let some lvl := optLevelOfName? (← strField j ["config", "codegen", "optLevel"])
    | throw "the record's optimisation level is not one this lean-cc compiles at"
  -- The dynamic-allocation gate, under the recorded setting.
  let sc ← stackClashOf j
  CUnit.dynAllocGate "the record's unit" sc q
  -- A frozen compile has no debug setting (`Frozen.compile`).
  ensure ((← debugOf j) == (0, 0)) "the record's debug level is not 0, the only one a frozen unit is compiled at"
  ensure ((← mapsOf j).isEmpty) "the record has debug prefix maps, which a frozen unit is never compiled with"
  let ob ← CUnit.compileProgram "the record's unit" tag prof (CUnit.codeModelOf pie 0) false lvl false [] q
  let text := ob.asm.print
  if asm then frozenAsm j text
  let note : UnitRecord.FrozenNote :=
    { tag, hash := UnitRecord.hex16 (UnitRecord.fnv1a64 text), pie, level := lvl, stackClash := sc, ns, root, path }
  if let some notes := notes then
    let [n] := notes | throw s!"the object carries {notes.length} lean-cc unit records, not one"
    let d ← UnitRecord.decodeFrozen n
    ensure (d == note)
      "the object's unit record names another tag, assembly, PIE level, optimisation level, stack-clash setting, namespace, root or path than the record's unit compiles to"
  return (note, ob, prof, text)

/-- Are the record `j`'s members its producer's: no top-level `top` and no
intake input of `foreign` (the other producer's members, `them`), and
intake inputs exactly `ks` (`us`, this producer's)? The diagnostic names
the first member present of the other producer's, else the first of `ks`
missing, else the first unexpected one. -/
def intakeKeys (j : Json) (ks : List String) (top : String) (foreign : List String)
    (us them : String) : Except String Unit := do
  if (j.get? top).isSome then
    throw s!"the record has members of the other producer's ({them} record's `{top}`)"
  let .obj fs ← field j ["intakeInputs"] | throw "the record's intake inputs are not an object"
  let has (k : String) := fs.any (·.1 == k)
  if let some k := foreign.find? has then
    throw s!"the record has members of the other producer's ({them} record's intake input `{k}`)"
  if let some k := ks.find? (!has ·) then
    throw s!"the record's intake inputs lack `{k}` ({us} record's are {", ".intercalate (ks.map (s!"`{·}`"))})"
  if let some (k, _) := fs.find? (!ks.contains ·.1) then
    throw s!"the record's intake inputs have the unexpected member `{k}` ({us} record's are {", ".intercalate (ks.map (s!"`{·}`"))})"

/-- The intake inputs of a C source's record `j`: its system files (check
4's part, before the AST is read). -/
def sourceInputs (j : Json) : Except String (List String) := do
  ensure ((← strField j ["intakeInputs", "kind"]) == systemFilesKind) "the record's intake inputs are of an unknown kind"
  intakeKeys j ["kind", "systemFiles"] "frozen" ["manifest", "record"] "a C source's" "a frozen unit's"
  strings "system files" (← field j ["intakeInputs", "systemFiles"])

/-- The intake inputs of a frozen unit's record `j`: its manifest and
pinned record, each in its canonical text, the pinned record naming the
manifest's digest, and the `frozen` member naming the note format, that
digest and the primary file (check 4's part, before the AST is read). -/
def frozenInputs (j : Json) : Except String (Pinned.Manifest × Pinned.Record) := do
  ensure ((← strField j ["intakeInputs", "kind"]) == pinnedRecordKind) "the record's intake inputs are of an unknown kind"
  intakeKeys j ["kind", "manifest", "record"] "source" ["systemFiles"] "a frozen unit's" "a C source's"
  let mtext ← strField j ["intakeInputs", "manifest"]
  let m ← (Pinned.Manifest.parse mtext).mapError (s!"the record's manifest is not one: {·}")
  ensure (FrozenIntake.manifestText m == mtext) "the record's manifest is not in its canonical form"
  let rtext ← strField j ["intakeInputs", "record"]
  let r ← (Pinned.Record.parse rtext).mapError (s!"the record's pinned record is not one: {·}")
  ensure (r.render == rtext) "the record's pinned record is not in its canonical form"
  let digest := m.digest
  ensure (r.manifest == digest) "the record's pinned record names another manifest than the record's"
  ensure ((← strField j ["frozen", "noteFormat"]) == UnitRecord.frozenVersion &&
      (← strField j ["frozen", "manifest"]) == digest && (← strField j ["frozen", "main"]) == r.main)
    "the record's frozen member names another note format, manifest or primary file than its intake inputs"
  return (m, r)

/-- Is `s` a SHA-256 digest as the records write them (64 lowercase
hexadecimal digits)? -/
def isDigest (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The record `rec` (its text) parsed, and its producer's input
(`c-source` or `frozen-ast`): the record's JSON, its repeated member
names, `format` and `version` (check 1), and `producer.tool` and
`producer.input` (the first part of check 2; its version and digest
comparison comes after), which `checkWith` makes first and which decide,
once `main` has read the input files and before it hashes anything,
whether the check needs this executable's digest. -/
def producerOf (rec : String) : Except String (Json × String) := do
  let j ← (Json.parse rec).mapError (s!"the record is not JSON: {·}")
  ensure (noRepeats j) "the record repeats a member name (an object with two members of one name)"
  let f ← strField j ["format"]
  ensure (f == formatName) s!"the file is not an AST record (format '{f}', not '{formatName}')"
  ensure (isNat j ["version"] formatVersion)
    s!"an AST record of another version than this lean-cc's ({formatVersion})"
  -- Producer metadata matching this lean-cc's, for the replay (what it
  -- compiles from a unit could differ); not evidence of who wrote the file.
  let tool ← strField j ["producer", "tool"]
  let input ← strField j ["producer", "input"]
  ensure (tool == "lean-cc" && (input == "c-source" || input == "frozen-ast"))
    "an AST record of another producer than lean-cc's -c or --compile-frozen"
  return (j, input)

/-- What a record's replay gives (`checkParsed`): its unit (the
post-intake program, its canonical encoding and that encoding's digest)
and, for a frozen record, the note its object carries, the object its
unit compiles to and the profile it is compiled under. -/
structure Replayed where
  unitSha : String
  unitDoc : String
  unit : Ast.Program
  frozen : Option (UnitRecord.FrozenNote × Backend.X64.Obj × C.Profile × String)

/-- Check the record `rec` (its text) against the object `obj`, if given
(its bytes: the digest and the unit record note are read from the same
bytes, of a relocatable ELF object; without it, for a frozen record only,
check 3 is skipped and the note the object must carry is returned, not
compared: `CheckImage.sidecarOf`) and this `lean-cc` (its version `version`, and,
for a `c-source` record, its executable's digest `exe`; a `frozen-ast`
record's `executableSha256` is provenance, checked only to be a digest's
spelling, and `exe` is not read), and, given `ast` (the text of an AST in
the frontend's encoding), against that AST too: the members both
producers' records share here, then the producer's replay
(`checkSource`, `checkFrozen`). The result is the replay (`Replayed`);
`checkWith`'s, the digest of the unit.
`checkWith` takes the record's text and the object; `checkParsed` the record `j` and its
producer's input `input` that `producerOf` gave (so that `main` parses
the record once). With `defer` (`replayFrozen` only: a frozen record's
replay without its object or an AST), the checks after the compilation,
the assembly's (`frozenAsm`) and the code-generation settings'
(`codegenPresent`), are left to the caller, so that it has the compiled
object however they end; any other use of `defer` is refused. -/
def checkParsed (j : Json) (input : String) (obj : Option ByteArray) (exe version : String)
    (ast : Option String) (defer : Bool := false) : Except String Replayed := do
  if defer && !(input == "frozen-ast" && obj.isNone && ast.isNone) then
    throw "internal: a deferred check is only a frozen record's, without its object or an AST"
  -- A frozen record's executable digest is provenance (IMAGE-CHECK.md
  -- section 5): a checker built independently from the same sources and
  -- pins replays it. A C source record's must be this lean-cc's.
  let rexe ← strField j ["producer", "executableSha256"]
  ensure ((← strField j ["producer", "version"]) == version &&
      (if input == "frozen-ast" then isDigest rexe else rexe == exe))
    (if input == "frozen-ast" then "the record's producer values (lean-cc version, an executable SHA-256) are not this lean-cc's version and a digest; recompile the unit with this one"
     else "the record's producer values (lean-cc version, executable SHA-256) are not this lean-cc's; recompile the unit with this one")
  ensure (sameMembers (← field j ["toolchain"]) (Json.obj #[("pinned", .str Pins.toolchain),
      ("leanVersion", .str Lean.versionString), ("leanGithash", .str Lean.githash)]) &&
    sameMembers (← field j ["pins"]) (Json.obj (Pins.packages.toArray.map fun (k, v) => (k, .str v))))
    "the record names another toolchain or other pins than this lean-cc's"
  -- The object, when there is one: a frozen record's replay in an image
  -- check has the note the image carries instead (`CheckImage`).
  if obj.isNone && input != "frozen-ast" then throw "a C source's record is checked against its object"
  let notes ← obj.mapM fun obj => do
    ensure ((← strField j ["object", "sha256"]) == Sha256.hashBytes obj &&
        isNat j ["object", "size"] obj.size)
      "the object is not the one the record names (its SHA-256 or size differs)"
    ensure (isRelocatable obj && UnitRecord.elfForTarget obj) "the object is not an ELF64 x86-64 relocatable object"
    (UnitRecord.notesOfElf obj).mapError (s!"the object's unit records cannot be read: {·}")
  -- The unit: its digest, its canonical encoding, the checks the driver
  -- makes of it, and its compilation.
  let doc ← strField j ["unit", "document"]
  ensure ((← strField j ["unit", "sha256"]) == Sha256.hashString doc)
    "the record's unit document does not have the record's unit SHA-256"
  let q ← (Ast.JsonCodec.decodeString doc).mapError fun e => s!"the record's unit document does not decode: {e.msg}"
  ensure ((Ast.JsonCodec.encodeChecked q).toOption == some doc) "the record's unit document is not the canonical encoding of its AST"
  if let .error e := Check.checkWellTyped Target.x86_64_linux q then
    throw s!"the record's unit is not well typed ({e.msg})"
  if let .error _ := Compile.sourceCheck q then throw "the record's unit is outside the intake"
  -- The intake inputs, before the AST (check 4).
  let inputs ← if input == "c-source" then Sum.inl <$> sourceInputs j else Sum.inr <$> frozenInputs j
  -- The pre-intake AST, which both replays start from (a frozen check
  -- never falls back to source: without it, the record is refused).
  ensure ((← strField j ["ast", "encoding"]) == Ast.JsonCodec.formatName &&
      isNat j ["ast", "encodingVersion"] Ast.JsonCodec.formatVersion)
    "the record's AST is in another encoding than this lean-cc's frontend reads"
  let adoc ← strField j ["ast", "document"]
  ensure ((← strField j ["ast", "sha256"]) == Sha256.hashString adoc)
    "the record's AST document does not have the record's AST SHA-256"
  let p ← (Ast.JsonCodec.decodeString adoc).mapError fun e => s!"the record's AST document does not decode: {e.msg}"
  ensure ((Ast.JsonCodec.encodeChecked p).toOption == some adoc) "the record's AST document is not the canonical encoding of its AST"
  -- The frontend's checker of the elaborated program, as the driver runs
  -- it before the pruning (`frontendSliceFull`); for a frozen record, the
  -- frozen intake runs it (after its target check, `FrozenIntake.pruned`).
  let frozen ← match inputs with
    | .inl sys =>
      if let .error e := Check.checkWellTyped Target.x86_64_linux p then
        throw s!"the record's AST is not well typed ({e.msg})"
      checkSource j sys p q doc (notes.getD [])
      pure none
    | .inr (m, r) => some <$> checkFrozen j m r p q doc notes (!defer)
  unless defer do codegenPresent j
  -- The AST given: exactly the record's elaborated AST.
  if let some a := ast then
    let p ← (Ast.JsonCodec.decodeString a).mapError fun e => s!"the AST given does not decode: {e.msg}"
    let pe ← (Ast.JsonCodec.encodeChecked p).mapError (s!"the AST given cannot be encoded: {·}")
    ensure (pe == adoc) "the AST given is not the one the record names"
  return { unitSha := Sha256.hashString doc, unitDoc := doc, unit := q, frozen }

/-- The frozen replay of the record `j` (its producer's input `input`)
without its object (`checkParsed`, deferred): with the result, the
unit's note and recompiled object whenever the replay compiled the unit,
accepted or not. The checks after the compilation, the assembly's
(`frozenAsm`) and the code-generation settings' (`codegenPresent`), are
made here, in `checkParsed`'s order (`CheckImage.replaySidecar`). -/
def replayFrozen (j : Json) (input version : String) :
    Option (UnitRecord.FrozenNote × Backend.X64.Obj) × Except String Replayed :=
  match checkParsed j input none "" version none (defer := true) with
  | .error e => (none, .error e)
  | .ok r => match r.frozen with
    | some (note, ob, _, text) => (some (note, ob), do frozenAsm j text; codegenPresent j; pure r)
    | none => (none, .error "no frozen replay")

/-- `checkParsed` of the record text `rec`, parsed by `producerOf`, and
the digest of its unit. -/
def checkWith (rec : String) (obj : ByteArray) (exe version : String)
    (ast : Option String) : Except String String := do
  let (j, input) ← producerOf rec
  return (← checkParsed j input (some obj) exe version ast).unitSha

/-- `lean-cc --check-ast-record=REC OBJ [--ast=AST.json]`: check the
record `REC` against the object `OBJ` (and the AST), print what it
names, and exit 0; or say why not, and exit 1. -/
def main (version : String) (args : List String) : IO UInt32 := do
  let usage := "usage: lean-cc --check-ast-record=REC OBJ [--ast=AST.json]"
  let parsed : Option (String × String × Option String) := match args with
    | [a, o] => (a.dropPrefix? "--check-ast-record=").map fun r => (r.toString, o, none)
    | [a, o, x] => do
      let r ← a.dropPrefix? "--check-ast-record="
      let f ← x.dropPrefix? "--ast="
      pure (r.toString, o, some f.toString)
    | _ => none
  let some (rec, obj, ast) := parsed | IO.eprintln usage; return 1
  try
    let r ← IO.FS.readFile rec
    let ob ← IO.FS.readBinFile obj
    let a ← ast.mapM IO.FS.readFile
    -- This executable's digest only for a record whose check compares it
    -- (a C source's, past `producerOf`'s checks: JSON, repeated names,
    -- format, version, producer tool and input): a frozen record's is
    -- provenance, and a record refused by those checks is refused before
    -- the digest is read, so neither needs `sha256sum`.
    let res ← match producerOf r with
      | .ok (j, input) => do
        let exe ← if input == "c-source" then executableSha256 else pure ""
        pure ((·.unitSha) <$> checkParsed j input (some ob) exe version a)
      | .error e => pure (.error e)
    match res with
    | .ok h =>
      IO.println s!"lean-cc: {rec}: the AST record matches {obj}{if ast.isSome then " and the AST given" else ""} (unit SHA-256 {h})"
      return 0
    | .error e => IO.eprintln s!"lean-cc: {rec}: {e}"; return 1
  catch e =>
    IO.eprintln s!"lean-cc: {rec}: {e}"; return 1

end Driver.AstRecord
