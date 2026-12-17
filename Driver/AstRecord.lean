/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CUnit
import Driver.Pins
import Driver.Sha256
import CFrontend.Ast.Json
import CFrontend.Check.Checker

/-!
# AST records (`-fvcc-ast-record=FILE`, `--check-ast-record=`)

The sidecar record of one compiled C unit, which ties the object to the
AST it was compiled from (docs/LVCC-COMPILE.md, issue #290). It is a JSON
object, its members in a fixed order, written in one line: `encode`
renders it, and the same inputs give the same bytes. The format, its
version and every member are documented in docs/LVCC-COMPILE.md, *The
record*; the frozen-AST compile API (#293) emits the same format, with
`producer.input` `"frozen-ast"`.

The record is not trusted for soundness. `check` (`lean-cc
--check-ast-record=REC OBJ`) recomputes everything in it that the object
and the embedded post-intake unit determine: the object's digest, the
unit's digest and canonical encoding, the unit's compilation
(`CUnit.compileProgram`, the function the main theorems are about) and
the printed assembly's digest, and the object's own unit record
(`.note.vcc.unit`, `UnitRecord`), whose hash and tag must be those of the
replayed compilation.
-/

namespace Driver.AstRecord

open CFrontend VerifiedCC

/-- The record's format word. -/
def formatName : String := "vcc-ast-record"

/-- The record's format version. -/
def formatVersion : Nat := 1

/-- The kind of intake inputs a record of a C source carries: the files
the preprocessor flagged as system headers, which `Slice.prune` reads. -/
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
  /-- The resolved path the tag is derived from (`CUnit.tagOf`). -/
  tagPath : String
  /-- The driver's code-generation settings and its PIE level. -/
  codegen : Codegen
  pieLevel : Nat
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
         ("overflow", .str (match p.overflow with | .undefined => "undefined"))]

/-- The profile a record names, if it is one (`profileJson`): today only
`C.Profile.base`, the one profile there is. -/
def profileOf? (j : Json) : Option C.Profile :=
  if j.render == (profileJson C.Profile.base).render then some C.Profile.base else none

def optLevelName : OptLevel → String
  | .O0 => "O0" | .O1 => "O1" | .O2 => "O2" | .O3 => "O3" | .Os => "Os" | .Og => "Og"

def visibilityName : Visibility → String
  | .default => "default" | .hidden => "hidden" | .internal => "internal" | .protected => "protected"

/-- `n` as a JSON number. -/
def num (n : Nat) : Json := .num n

/-- The `config` member: the unit tag (`{tag, namespace, root, path}`:
the tag `compileProgram` takes, and what it is derived from; a C
source's has no namespace or root, and its path is the resolved source
path), the profile, and the effective code-generation settings. -/
def configJson (s : Source) : Json :=
  .obj #[("unitTag", .obj #[("tag", .str s.opts.unitTag), ("namespace", .null), ("root", .null),
                             ("path", .str s.tagPath)]),
         ("profile", profileJson s.opts.profile),
         ("codegen", .obj #[("optLevel", .str (optLevelName s.codegen.optLevel)), ("pie", num s.pieLevel),
                            ("visibility", .str (visibilityName s.codegen.visibility)),
                            ("functionSections", .bool s.codegen.functionSections),
                            ("dataSections", .bool s.codegen.dataSections)])]

/-- The `intakeInputs` member of a C source's record. -/
def intakeInputsJson (sys : Std.HashSet String) : Json :=
  .obj #[("kind", .str systemFilesKind),
         ("systemFiles", .arr ((sys.toArray.qsort (· < ·)).map .str))]

/-- **The record** of a unit compiled from C source, as JSON. -/
def toJson (s : Source) : Except String Json := do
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
                   ("sha256", .str (Sha256.hashString elaborated))]),
    ("intakeInputs", intakeInputsJson s.intake.systemFiles),
    ("unit", .obj #[("sha256", .str (Sha256.hashString s.unitDocument)), ("document", .str s.unitDocument)]),
    ("config", configJson s),
    ("object", .obj #[("sha256", .str (Sha256.hashBytes s.object)), ("size", num s.object.size),
                      ("asmSha256", .str (Sha256.hashString s.asm))]),
    ("source", .obj #[("noteFormat", .str UnitRecord.version), ("path", .str n.path),
                      ("canonical", .str n.canonical), ("cwd", .str n.cwd), ("std", .str n.std),
                      ("noWarnings", .bool n.noWarnings), ("pie", num n.pie),
                      ("cppArgs", .arr (n.cppArgs.toArray.map .str)), ("cpath", .str n.cpath),
                      ("cIncludePath", .str n.cIncludePath)])]

/-- The record's text: its JSON, then a newline. -/
def encode (s : Source) : Except String String := return (← toJson s).render ++ "\n"

/-- SHA-256 of the running `lean-cc` executable (`IO.appPath`), by the
host's `sha256sum` (coreutils): the executable is large (about 150 MB),
which `Sha256.hashBytes` takes seconds for. Not trusted for soundness:
the record names the compiler, and the check compares it with its own. -/
def executableSha256 : IO String := do
  let exe := (← IO.appPath).toString
  let out ← IO.Process.output { cmd := "sha256sum", args := #["--", exe], env := #[("LC_ALL", some "C")] }
  let d := (out.stdout.take 64).toString
  if out.exitCode != 0 || d.length != 64 || !d.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) then
    throw (IO.userError s!"lean-cc: sha256sum of {exe} failed: {out.stderr.trimAscii}")
  return d

/-! ## Reading and checking a record -/

/-- The member `k` of `j`, or why there is none. -/
def field (j : Json) (path : List String) : Except String Json :=
  path.foldlM (init := j) fun j k => match j.get? k with
    | some v => .ok v
    | none => .error s!"the record has no member '{".".intercalate path}'"

def strField (j : Json) (path : List String) : Except String String := do
  match ← field j path with
  | .str s => pure s
  | _ => throw s!"the record's '{".".intercalate path}' is not a string"

/-- **The proof identity** of a record (#293, section 6): the canonical
encodings of the theorems' own inputs for the unit, the post-intake unit
(`unit.document`) and its `Compile.Opts` (the tag, `config.unitTag.tag`,
and the profile, `config.profile`). Provenance is left out: the
pre-intake AST and the intake inputs (which the check replays,
`checkWith`), what the tag is derived from and the other code-generation
settings, how the record was produced (`producer`, `toolchain`, `pins`)
and the object. Two records name the same theorem input exactly when
their identities are equal strings: the comparison is of the encodings,
not of their digests. A link's identity is the ordered list of its
units'. -/
def identity (j : Json) : Except String String := do
  let doc ← strField j ["unit", "document"]
  return (Json.obj #[("unit", .str doc),
    ("opts", .obj #[("unitTag", .str (← strField j ["config", "unitTag", "tag"])),
                    ("profile", ← field j ["config", "profile"])])]).render

/-- Do two records name the same unit (`identity`)? -/
def sameIdentity (a b : Json) : Except String Bool := return (← identity a) == (← identity b)

/-- `cond`, or the error `msg`. -/
def ensure (cond : Bool) (msg : String) : Except String Unit := if cond then .ok () else .error msg

/-- Check the record `rec` (its text) against the object file `obj` (its
bytes, and the descriptors of its unit records, `UnitRecord.notesOfFile`)
and this `lean-cc` (its executable's digest `exe`, its version `version`),
and, given `ast` (the text of an AST in the frontend's encoding), against
that AST too. The digest of the unit is the result. -/
def checkWith (rec : String) (obj : ByteArray) (notes : List String) (exe version : String)
    (ast : Option String) : Except String String := do
  let j ← (Json.parse rec).mapError (s!"the record is not JSON: {·}")
  let f ← strField j ["format"]
  ensure (f == formatName) s!"the file is not an AST record (format '{f}', not '{formatName}')"
  ensure ((field j ["version"]).toOption == some (num formatVersion))
    s!"an AST record of another version than this lean-cc's ({formatVersion})"
  -- Written by this lean-cc: what it compiles from a unit could differ.
  ensure ((← strField j ["producer", "tool"]) == "lean-cc" && (← strField j ["producer", "input"]) == "c-source")
    "an AST record of another producer than lean-cc's -c"
  ensure ((← strField j ["producer", "version"]) == version && (← strField j ["producer", "executableSha256"]) == exe)
    "the record was written by another lean-cc executable than this one; recompile the unit with this one"
  ensure ((← field j ["toolchain"]).render == (Json.obj #[("pinned", .str Pins.toolchain),
      ("leanVersion", .str Lean.versionString), ("leanGithash", .str Lean.githash)]).render &&
    (← field j ["pins"]).render == (Json.obj (Pins.packages.toArray.map fun (k, v) => (k, .str v))).render)
    "the record names another toolchain or other pins than this lean-cc's"
  -- The object.
  ensure ((← strField j ["object", "sha256"]) == Sha256.hashBytes obj &&
      (field j ["object", "size"]).toOption == some (num obj.size))
    "the object is not the one the record names (its SHA-256 or size differs)"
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
  let sys ← match ← field j ["intakeInputs", "systemFiles"] with
    | .arr xs => xs.toList.mapM fun | .str s => .ok s | _ => .error "the record's system files are not strings"
    | _ => throw "the record's system files are not a list"
  let tag ← strField j ["config", "unitTag", "tag"]
  let some prof := profileOf? (← field j ["config", "profile"])
    | throw "the record's profile is not one this lean-cc compiles under"
  let ob ← CUnit.compileProgram "the record's unit" tag prof q
  let asm := ob.asm.print
  ensure ((← strField j ["object", "asmSha256"]) == Sha256.hashString asm)
    "the record's unit compiles to other assembly than the record names"
  -- The object's own unit record: the one compilation that made it.
  let [n] := notes | throw s!"the object carries {notes.length} lean-cc unit records, not one"
  let d ← UnitRecord.decode n
  ensure (d.tag == tag && d.hash == UnitRecord.hex16 (UnitRecord.fnv1a64 asm))
    "the object's unit record names another tag or assembly than the record's unit compiles to"
  ensure ((← strField j ["source", "path"]) == d.path && (← strField j ["source", "canonical"]) == d.canonical &&
      (← strField j ["source", "cwd"]) == d.cwd)
    "the object's unit record names another source than the record"
  -- The AST given: the record's, and the unit is its intake.
  if let some a := ast then
    let p ← (Ast.JsonCodec.decodeString a).mapError fun e => s!"the AST given does not decode: {e.msg}"
    let pe ← (Ast.JsonCodec.encodeChecked p).mapError (s!"the AST given cannot be encoded: {·}")
    ensure ((← strField j ["ast", "sha256"]) == Sha256.hashString pe) "the AST given is not the one the record names"
    ensure ((Ast.JsonCodec.encodeChecked (Frontend.Slice.prune sys.contains p)).toOption == some doc)
      "the record's unit is not the intake of the AST given"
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
    let (_, notes) ← UnitRecord.notesOfFile obj
    let a ← ast.mapM IO.FS.readFile
    match checkWith r ob notes (← executableSha256) version a with
    | .ok h =>
      IO.println s!"lean-cc: {rec}: the AST record matches {obj}{if ast.isSome then " and the AST given" else ""} (unit SHA-256 {h})"
      return 0
    | .error e => IO.eprintln s!"lean-cc: {rec}: {e}"; return 1
  catch e =>
    IO.eprintln s!"lean-cc: {rec}: {e}"; return 1

end Driver.AstRecord
