/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.AstRecord

/-!
# The image certificate (docs/design/IMAGE-CHECK.md section 6)

The certificate a consumer supplies to `lean-cc --check-image
--certificate=CERT` (`CheckImage`): the ordered post-intake programs of a
C proof and their profiles, in the image's ELF note order (which a linker script can make
other than the order of the link's inputs; docs/LVCC-COMPILE.md, *Checking an image of frozen units*). Its format:

```
{"format":"vcc-image-certificate","version":2,
 "units":[{"program":TEXT,"profile":PROFILE}, ...]}
```

where `TEXT` is the program in the frontend's canonical encoding
(`Ast.JsonCodec.encodeChecked`), a JSON string, and `PROFILE` the
record's profile member (`AstRecord.profileJson`). It carries no C
target: the AST names its target (`Ast.Program.target`, a name), which
must be `Target.x86_64_linux`'s, and the C-level target is the one the
handoff fixes, `Target.x86_64_linux` (IMAGE-CHECK.md section 6, *The C
target*), compared by the consumer's reader, not here.

`check` compares the image's replayed frozen units with it, in order, and
gives the unit list `LinkedFrom` takes (`List (Compile.Opts ×
Ast.Program)`), with the tags and code models of the records: the
cross-repo interface with `verified_extern` (IMAGE-CHECK.md section 6,
*Proof identity*). The programs are compared structurally (the derived
`BEq` of `Ast.Program`); a digest of the canonical text is only a lookup
key, which a mismatch refuses early and a match does not accept.
Nothing here is trusted for soundness beyond the checker run itself
(IMAGE-CHECK.md section 6, *Trust boundary*).
-/

namespace Driver.ImageCert

open LeanCFrontend VerifiedCC

/-- The certificate's `format`. -/
def formatName : String := "vcc-image-certificate"

/-- The certificate's `version`: 2 since each unit's profile names its
trailing-array level (`AstRecord.profileJson`, `C.Profile.flexArrays`;
S2a of #1037), which version 1's did not. A certificate of another
version is refused (`parse`) after its JSON is parsed and checked for
repeated members, and before its units' programs and profiles are
decoded. -/
def formatVersion : Nat := 2

/-- One unit of a certificate: its program's canonical text, the program
it decodes to, and its profile. -/
structure Entry where
  doc : String
  program : Ast.Program
  profile : C.Profile

/-- The certificate `text` read: its format and version, and each unit's
program (decoded, its text the canonical encoding of what it decodes to,
which reads back as itself, `Frozen.roundTrip`, for the target
`Target.x86_64_linux`) and profile (one this `lean-cc` compiles under,
`AstRecord.profileOf?`); or why not. -/
def parse (text : String) : Except String (List Entry) := do
  let j ← (Json.parse text).mapError (s!"the certificate is not JSON: {·}")
  AstRecord.ensure (AstRecord.noRepeats j) "the certificate repeats a member name"
  let .obj top := j | throw "the certificate is not a JSON object"
  AstRecord.ensure (top.map (·.1) == #["format", "version", "units"])
    "the certificate's members are not exactly `format`, `version` and `units`, in that order"
  let some (.str f) := j.get? "format" | throw "the certificate's `format` is not a string"
  AstRecord.ensure (f == formatName) s!"the file is not an image certificate (format '{f}', not '{formatName}')"
  AstRecord.ensure (AstRecord.isNat j ["version"] formatVersion)
    s!"an image certificate of another version than this lean-cc's ({formatVersion})"
  let .arr us ← AstRecord.field j ["units"] | throw "the certificate's `units` is not an array"
  let mut out : Array Entry := #[]
  for u in us, i in [1:us.size + 1] do
    let .obj fs := u | throw s!"the certificate's unit {i} is not an object"
    AstRecord.ensure (fs.map (·.1) == #["program", "profile"])
      s!"the certificate's unit {i} has not exactly the members `program` and `profile`, in that order"
    let some (.str doc) := u.get? "program" | throw s!"the certificate's unit {i}'s program is not a string"
    let p ← (Ast.JsonCodec.decodeString doc).mapError fun e => s!"the certificate's unit {i}'s program does not decode: {e.msg}"
    AstRecord.ensure (p.target == Target.x86_64_linux.name)
      s!"the certificate's unit {i}'s program is for the target '{p.target}', not {Target.x86_64_linux.name} (the target the compiler and its theorems fix)"
    let rt ← Frozen.roundTrip s!"the certificate's unit {i}'s program" p
    AstRecord.ensure (rt == doc) s!"the certificate's unit {i}'s program is not the canonical encoding of its AST"
    let some prof := AstRecord.profileOf? ((u.get? "profile").getD .null)
      | throw s!"the certificate's unit {i}'s profile is not one this lean-cc compiles under"
    out := out.push { doc, program := p, profile := prof }
  return out.toList

/-- One frozen unit of an image, as its replay gives it (`CheckImage`):
a name for messages (its logical root and path), its tag and code model
(from its record), and its post-intake program, that program's canonical
text and its profile. -/
structure Replay where
  name : String
  tag : String
  codeModel : VerifiedAsm.CodeModel
  doc : String
  unit : Ast.Program
  profile : C.Profile
  /-- The optimisation level its note binds and its replay compiled at
  (`FrozenNote.level`, the record's `config.codegen.optLevel`): a theorem
  input (`Compile.Opts.optLevel`), so no default. -/
  optLevel : Compile.OptLevel

/-- **The comparison** of the image's replayed frozen units `rs` (in the
image's note order, which comes from the image, not the certificate)
with the certificate `cert`, unit by unit and in order: the same number
of units, each the certificate's program (by `key` of the canonical
texts first, a lookup key whose mismatch refuses, then structurally,
`Ast.Program`'s derived `BEq`, which decides) and profile. The result is
the unit list as `LinkedFrom` takes it, each program with its record's
tag, code model and optimisation level, the default visibility of a
frozen compile (`hiddenDefault := false`, as `Frozen.compile` and
`AstRecord.checkFrozen` compile), and the profile (`Compile.Opts`): the
options the replay compiled under. `key` is a seam for
the tests (a collision injected at the lookup boundary); `lean-cc` uses
SHA-256. -/
def check (cert : List Entry) (rs : List Replay) (key : String → String := Sha256.hashString) :
    Except String (List (Compile.Opts × Ast.Program)) := do
  let names := ", ".intercalate (rs.map (·.name))
  AstRecord.ensure (cert.length == rs.length)
    s!"the image kept {rs.length} frozen units ({names}) and the certificate has {cert.length}"
  for c in cert, r in rs, i in [1:rs.length + 1] do
    AstRecord.ensure (key c.doc == key r.doc && c.program == r.unit)
      s!"the image's frozen unit {i}, {r.name}, is not the certificate's unit {i} (another post-intake program)"
    AstRecord.ensure (c.profile == r.profile)
      s!"the image's frozen unit {i}, {r.name}, is compiled under another profile than the certificate's unit {i}"
  return rs.map fun r =>
    -- `debugLines` is `false`, explicitly: a frozen unit is compiled
    -- without line rows (`Frozen.compile`), so this is what it was
    -- compiled with. A future frozen debug setting must carry the
    -- recorded value here, never a default.
    let o : Compile.Opts :=
      { unitTag := r.tag, profile := r.profile, codeModel := r.codeModel, hiddenDefault := false, optLevel := r.optLevel,
        debugLines := false, debugPrefixMap := [] }
    (o, r.unit)

end Driver.ImageCert
