/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CUnit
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
record*; the frozen-AST compile API (#293) will emit the same format, with
`producer.input` `"frozen-ast"`.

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
of the replayed compilation.
-/

namespace Driver.AstRecord

open LeanCFrontend VerifiedCC

/-- The record's format word. -/
def formatName : String := "vcc-ast-record"

/-- The record's format version: 2 since the profile names its edition
(`config.profile.std`), which version 1's did not; 3 since the proof
identity names the optimisation level (`config.codegen.optLevel`,
`identity`), which version 2's left as provenance. The version is not a
compatibility discriminator otherwise (greenfield): this lean-cc's
version 3 also requires the PIC fields (`config.codegen.pic`,
`source.pic`). -/
def formatVersion : Nat := 3

/-- The kind of intake inputs a record of a C source carries: the sorted
set of presumed file names (which `#line` can change) of tokens with
`sysFile = true`, whose presumed file is a system header by its include
context (not `sysHeader`, the token's own flag, which `#pragma GCC
system_header` in a quoted header also sets), which `Slice.prune` reads. -/
def systemFilesKind : String := "system-files"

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
         ("std", .str (match p.std with | .c99 => "c99" | .c17 => "c17"))]

/-- Is `j` the object `e`, its members in any order (each once)? -/
def sameMembers (j e : Json) : Bool :=
  match j, e with
  | .obj fs, .obj gs =>
    fs.size == gs.size && gs.all (fun (k, v) => (fs.filter (·.1 == k)).map (·.2.render) == #[v.render])
  | _, _ => false

/-- The profile a record names, if it is one (`profileJson`, its members
in any order): today `C.Profile.ofStd` of an edition, the choice fields
having one value each. -/
def profileOf? (j : Json) : Option C.Profile :=
  [C.Std.c99, .c17].findSome? fun e =>
    if sameMembers j (profileJson (C.Profile.ofStd e)) then some (C.Profile.ofStd e) else none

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

/-- The `config` member: the unit tag (`{tag, namespace, root, path}`:
the tag `compileProgram` takes, and what it is derived from; a C
source's has no namespace or root, and its path is `source.canonical`:
the resolved source path, or the path as given when it has none), the profile, and the effective code-generation settings. -/
def configJson (s : Source) : Json :=
  .obj #[("unitTag", .obj #[("tag", .str s.opts.unitTag), ("namespace", .null), ("root", .null),
                             ("path", .str s.tagPath)]),
         ("profile", profileJson s.opts.profile),
         ("codegen", .obj #[("optLevel", .str (optLevelName s.opts.optLevel)), ("pie", num s.pieLevel),
                            ("pic", num s.picLevel),
                            ("visibility", .str (visibilityName s.codegen.visibility)),
                            ("functionSections", .bool s.codegen.functionSections),
                            ("dataSections", .bool s.codegen.dataSections)])]

/-- The `intakeInputs` member of a C source's record. -/
def intakeInputsJson (sys : Std.HashSet String) : Json :=
  .obj #[("kind", .str systemFilesKind),
         ("systemFiles", .arr ((sys.toArray.qsort (· < ·)).map .str))]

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
  unless s.codegen.optLevel == s.opts.optLevel do
    throw "the code-generation settings' optimisation level is not the compile's"
  -- The profile's edition is the one the note's dialect selects, as the
  -- check asks (`checkWith`).
  unless editionOf (if s.note.std.isEmpty then none else some s.note.std) == some s.opts.profile.std do
    throw "the profile's edition is not the one the unit record's dialect selects"
  let elaborated ← (Ast.JsonCodec.encodeChecked s.intake.elaborated).mapError
    (s!"the elaborated program cannot be encoded: {·}")
  let n := s.note
  pure <| .obj #[
    ("format", .str formatName), ("version", num formatVersion),
    ("producer", .obj #[("tool", .str "lean-cc"), ("version", .str s.version), ("input", .str "c-source"),
                        ("executableSha256", .str s.executableSha256)]),
    ("toolchain", .obj #[("pinned", .str Pins.toolchain), ("leanVersion", .str Lean.versionString),
                         ("leanGithash", .str Lean.githash)]),
    ("pins", .obj (Pins.packages.toArray.map fun (k, v) => (k, .str v))),
    ("ast", .obj #[("encoding", .str Ast.JsonCodec.formatName), ("encodingVersion", num Ast.JsonCodec.formatVersion),
                   ("sha256", .str (Sha256.hashString elaborated)), ("document", .str elaborated)]),
    ("intakeInputs", intakeInputsJson s.intake.systemFiles),
    ("unit", .obj #[("sha256", .str (Sha256.hashString s.unitDocument)), ("document", .str s.unitDocument)]),
    ("config", configJson s),
    ("object", .obj #[("sha256", .str (Sha256.hashBytes s.object)), ("size", num s.object.size),
                      ("asmSha256", .str (Sha256.hashString s.asm))]),
    ("source", .obj #[("noteFormat", .str UnitRecord.version), ("path", .str n.path),
                      ("canonical", .str n.canonical), ("cwd", .str n.cwd), ("std", .str n.std),
                      ("noWarnings", .bool n.noWarnings), ("pie", num n.pie), ("pic", num n.pic),
                      ("cppArgs", .arr (n.cppArgs.toArray.map .str)), ("cpath", .str n.cpath),
                      ("cIncludePath", .str n.cIncludePath)])]

/-- The record's text: its JSON, then a newline. -/
def encode (s : Source) : Except String String := return (← toJson s).render ++ "\n"

/-- SHA-256 of the running `lean-cc` executable (`/proc/self/exe`,
through the process directory `/proc/self` resolves to, so that a `/proc`
of another PID namespace names this process too; the
file the process runs even if its path was replaced meanwhile; else
`IO.appPath`), by the
host's `sha256sum` (coreutils): the executable is large (about 150 MB),
which `Sha256.hashBytes` takes seconds for. Not trusted for soundness:
the record names the compiler, and the check compares it with its own.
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

/-- The name of a code model in a record's proof identity. -/
def codeModelName : VerifiedAsm.CodeModel → String
  | .nonPic => "nonPic"
  | .pie => "pie"
  | .pic => "pic"

/-- **The proof identity** of a record (#293, section 6): the canonical
encodings of the theorems' own inputs for the unit, the post-intake unit
(`unit.document`) and its `Compile.Opts` (the tag, `config.unitTag.tag`,
the profile, `config.profile`, the code model of the PIE and PIC
levels, `CUnit.codeModelOf` of `config.codegen.pie` and `.pic`, and the
optimisation level, `config.codegen.optLevel`: version 3;
docs/design/OPT.md, *Separate links replay the level*). Provenance is left out: the
pre-intake AST and the intake inputs (which the check replays,
`checkWith`), what the tag is derived from, the levels beyond their code
model and the other code-generation settings, how the record was produced (`producer`, `toolchain`, `pins`)
and the object. Two records name the same theorem input exactly when
their identities are equal strings: the comparison is of the encodings,
not of their digests. A link's identity is the ordered list of its
units'. `unit.document` is taken as it is: a caller compares records the
check accepted (whose documents are canonical) or documents it encoded
itself (`Ast.JsonCodec.encodeChecked`); two encodings of one AST spelled
differently have different identities.

This is the encoding alone, of members a caller supplies as theorem
inputs (no format or version is read): a record is compared by
`identity`, which first requires this lean-cc's format and version. -/
def identityOfInputs (j : Json) : Except String String := do
  unless noRepeats j do throw "the record repeats a member name"
  let doc ← strField j ["unit", "document"]
  let some prof := profileOf? (← field j ["config", "profile"])
    | throw "the record's profile is not one this lean-cc knows"
  let (pie, pic) ← levelsOf j
  let some lvl := optLevelOfName? (← strField j ["config", "codegen", "optLevel"])
    | throw "the record's optimisation level is not one this lean-cc knows"
  return (Json.obj #[("unit", .str doc),
    ("opts", .obj #[("unitTag", .str (← strField j ["config", "unitTag", "tag"])),
                    ("profile", profileJson prof),
                    ("codeModel", .str (codeModelName (CUnit.codeModelOf pie pic))),
                    ("optLevel", .str (optLevelName lvl))])]).render

/-- **The proof identity of a record** (`identityOfInputs`), for a record
of this lean-cc's format and version only: the members of another
version have another meaning (version 2's `config.codegen.optLevel` was
provenance, its `-O0` unit compiled with the optional rules, so it is
not version 3's `-O0` input), and are not read as this version's. -/
def identity (j : Json) : Except String String := do
  unless noRepeats j do throw "the record repeats a member name"
  unless (match j.get? "format" with | some (.str f) => f == formatName | _ => false) do
    throw "the file is not an AST record"
  unless isNat j ["version"] formatVersion do
    throw s!"an AST record of another version than this lean-cc's ({formatVersion}) has no identity here"
  identityOfInputs j

/-- Do two records name the same unit (`identity`)? -/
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

/-- Check the record `rec` (its text) against the object `obj` (its bytes:
the digest and the unit record note are read from the same bytes, of a
relocatable ELF object) and this `lean-cc` (its executable's digest
`exe`, its version `version`), and, given `ast` (the text of an AST in
the frontend's encoding), against that AST too. The digest of the unit
is the result. -/
def checkWith (rec : String) (obj : ByteArray) (exe version : String)
    (ast : Option String) : Except String String := do
  let j ← (Json.parse rec).mapError (s!"the record is not JSON: {·}")
  ensure (noRepeats j) "the record repeats a member name (an object with two members of one name)"
  let f ← strField j ["format"]
  ensure (f == formatName) s!"the file is not an AST record (format '{f}', not '{formatName}')"
  ensure (isNat j ["version"] formatVersion)
    s!"an AST record of another version than this lean-cc's ({formatVersion})"
  -- Producer metadata matching this lean-cc's, for the replay (what it
  -- compiles from a unit could differ); not evidence of who wrote the file.
  ensure ((← strField j ["producer", "tool"]) == "lean-cc" && (← strField j ["producer", "input"]) == "c-source")
    "an AST record of another producer than lean-cc's -c"
  ensure ((← strField j ["producer", "version"]) == version && (← strField j ["producer", "executableSha256"]) == exe)
    "the record's producer values (lean-cc version, executable SHA-256) are not this lean-cc's; recompile the unit with this one"
  ensure (sameMembers (← field j ["toolchain"]) (Json.obj #[("pinned", .str Pins.toolchain),
      ("leanVersion", .str Lean.versionString), ("leanGithash", .str Lean.githash)]) &&
    sameMembers (← field j ["pins"]) (Json.obj (Pins.packages.toArray.map fun (k, v) => (k, .str v))))
    "the record names another toolchain or other pins than this lean-cc's"
  -- The object.
  ensure ((← strField j ["object", "sha256"]) == Sha256.hashBytes obj &&
      isNat j ["object", "size"] obj.size)
    "the object is not the one the record names (its SHA-256 or size differs)"
  ensure (isRelocatable obj && UnitRecord.elfForTarget obj) "the object is not an ELF64 x86-64 relocatable object"
  let notes ← (UnitRecord.notesOfElf obj).mapError (s!"the object's unit records cannot be read: {·}")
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
  ensure ((← strField j ["intakeInputs", "kind"]) == systemFilesKind) "the record's intake inputs are of an unknown kind"
  let sys ← strings "system files" (← field j ["intakeInputs", "systemFiles"])
  -- The intake, replayed: the elaborated AST the record embeds, pruned by
  -- the recorded system files, is exactly the unit.
  ensure ((← strField j ["ast", "encoding"]) == Ast.JsonCodec.formatName &&
      isNat j ["ast", "encodingVersion"] Ast.JsonCodec.formatVersion)
    "the record's AST is in another encoding than this lean-cc's frontend reads"
  let adoc ← strField j ["ast", "document"]
  ensure ((← strField j ["ast", "sha256"]) == Sha256.hashString adoc)
    "the record's AST document does not have the record's AST SHA-256"
  let p ← (Ast.JsonCodec.decodeString adoc).mapError fun e => s!"the record's AST document does not decode: {e.msg}"
  ensure ((Ast.JsonCodec.encodeChecked p).toOption == some adoc) "the record's AST document is not the canonical encoding of its AST"
  -- The frontend's checker of the elaborated program, as the driver runs
  -- it before the pruning (`frontendSliceFull`).
  if let .error e := Check.checkWellTyped Target.x86_64_linux p then
    throw s!"the record's AST is not well typed ({e.msg})"
  ensure ((Ast.JsonCodec.encodeChecked (Frontend.Slice.prune sys.contains p)).toOption == some doc)
    "the record's unit is not the intake of its AST (pruned by its system files)"
  let tag ← strField j ["config", "unitTag", "tag"]
  let some prof := profileOf? (← field j ["config", "profile"])
    | throw "the record's profile is not one this lean-cc compiles under"
  let (pie, pic) ← levelsOf j
  -- The level the identity names (`identity`), which the unit is
  -- recompiled at and which the object's note must also record.
  let some lvl := optLevelOfName? (← strField j ["config", "codegen", "optLevel"])
    | throw "the record's optimisation level is not one this lean-cc compiles at"
  let ob ← CUnit.compileProgram "the record's unit" tag prof (CUnit.codeModelOf pie pic) lvl q
  let asm := ob.asm.print
  ensure ((← strField j ["object", "asmSha256"]) == Sha256.hashString asm)
    "the record's unit compiles to other assembly than the record names"
  -- The object's own unit record: the one compilation that made it.
  let [n] := notes | throw s!"the object carries {notes.length} lean-cc unit records, not one"
  let d ← UnitRecord.decode n
  ensure (d.tag == tag && d.level == lvl && d.hash == UnitRecord.hex16 (UnitRecord.fnv1a64 asm))
    "the object's unit record names another tag, optimisation level or assembly than the record's unit compiles to"
  -- The provenance the note also records: the source, the tag's path,
  -- the dialect, the PIE and PIC levels and the preprocessing inputs. (`codegen`'s
  -- other settings change no compiled code and are informational.)
  let jn (b : Bool) : Json := .bool b
  ensure ((← strField j ["source", "noteFormat"]) == UnitRecord.version &&
      (← strField j ["source", "path"]) == d.path && (← strField j ["source", "canonical"]) == d.canonical &&
      (← strField j ["source", "cwd"]) == d.cwd && (← strField j ["config", "unitTag", "path"]) == d.canonical &&
      (← strField j ["source", "std"]) == d.std &&
      (← field j ["source", "noWarnings"]).render == (jn d.noWarnings).render &&
      isNat j ["source", "pie"] d.pie && pie == d.pie && isNat j ["source", "pic"] d.pic && pic == d.pic &&
      (← strings "preprocessor arguments" (← field j ["source", "cppArgs"])) == d.cppArgs &&
      (← strField j ["source", "cpath"]) == d.cpath && (← strField j ["source", "cIncludePath"]) == d.cIncludePath)
    "the object's unit record names another source, directory, dialect, PIE or PIC level or preprocessing than the record"
  -- The profile's edition is the one the dialect selects (`editionOf`).
  ensure (editionOf (if d.std.isEmpty then none else some d.std) == some prof.std)
    "the record's profile names another edition of C than its dialect selects"
  -- The other code-generation settings, informational: present, of their
  -- types, `visibility` among its spellings (their values are not
  -- otherwise checked: they change no compiled code). `optLevel` is
  -- checked above (the level the unit is recompiled at).
  let cg ← field j ["config", "codegen"]
  let isStr (k : String) (ok : List String) := match cg.get? k with | some (.str v) => ok.contains v | _ => false
  let isBool (k : String) := match cg.get? k with | some (.bool _) => true | _ => false
  ensure (isStr "visibility" ([Visibility.default, .hidden, .internal, .protected].map visibilityName) &&
      isBool "functionSections" && isBool "dataSections")
    "the record's code-generation settings are not all present, of their types (visibility one of its spellings)"
  -- The tag of a C source unit: derived from its resolved path, with no
  -- namespace or root (those are a frozen unit's, #293).
  ensure ((← field j ["config", "unitTag", "namespace"]) == .null && (← field j ["config", "unitTag", "root"]) == .null)
    "the record's unit tag has a namespace or root: for a C source unit, namespace and root must be null"
  ensure (tag == CUnit.tagOf d.canonical)
    "the record's unit tag is not the one lean-cc derives from its source path"
  -- The AST given: exactly the record's elaborated AST.
  if let some a := ast then
    let p ← (Ast.JsonCodec.decodeString a).mapError fun e => s!"the AST given does not decode: {e.msg}"
    let pe ← (Ast.JsonCodec.encodeChecked p).mapError (s!"the AST given cannot be encoded: {·}")
    ensure (pe == adoc) "the AST given is not the one the record names"
  return Sha256.hashString doc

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
    match checkWith r ob (← executableSha256) version a with
    | .ok h =>
      IO.println s!"lean-cc: {rec}: the AST record matches {obj}{if ast.isSome then " and the AST given" else ""} (unit SHA-256 {h})"
      return 0
    | .error e => IO.eprintln s!"lean-cc: {rec}: {e}"; return 1
  catch e =>
    IO.eprintln s!"lean-cc: {rec}: {e}"; return 1

end Driver.AstRecord
