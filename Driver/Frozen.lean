/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CUnit
import Driver.FrozenIntake
import Driver.Sha256

/-!
# The frozen-AST compile API (#242; docs/LVCC-COMPILE.md, *Frozen units*)

`compile` compiles a program the frontend elaborated in a pinned
environment (`include_c`'s `Embed.Included`: its `elaborated.program` and
its `record`, with the manifest the record names) without its source:
the frozen intake (`FrozenIntake.intake`), then exactly
`CUnit.compileProgram`, with a tag derived from the package's namespace
and the logical primary file (`tagOf`), not from a path on the disk, so
that the unit replays in another checkout (docs/design/IMAGE-CHECK.md,
section 5). It returns the object, its printed assembly, the unit's
record note (`UnitRecord.FrozenNote`) and the canonical encodings of the
program and the unit, which `lean-cc --compile-frozen` assembles and
records (`AstRecord.frozenToJson`).

That the program is the pinned elaboration's is the caller's account:
nothing here replays the elaboration (the manifest is checked against
the record, the program by the intake's checks alone, whatever profile
the manifest names).

Nothing here is trusted for soundness: the theorems quantify over
`compileProgram`'s output for the post-intake unit. A consumer relying
on an object and its record (`lean-cc --check-ast-record`, which replays
the record from its AST and intake inputs) relies as well on the
driver's I/O and the host assembler to relate the object file to that
output (docs/LVCC-COMPILE.md, *What a consumer trusts at `lvcc-compile`*).
-/

namespace Driver.Frozen

open LeanCFrontend VerifiedCC

/-- The namespace of a frozen unit's tag: the package name with the
digest of its manifest (`Manifest.digest`), `NAME@DIGEST`. -/
def namespaceOf (package digest : String) : String := package ++ "@" ++ digest

/-- **The tag of a frozen unit**: the file name's stem, then `_` and the
hash of the namespace, the logical root and the path in it
(NUL-separated), in hexadecimal, the whole sanitized
(`CUnit.sanitizeTag`), so that no stem gives a tag with the compiler's
reserved prefix (`__vcc` gives `u___vcc_...`). As `CUnit.tagOf` derives
a C file's from its resolved path, but from names that do not depend on
where the package is checked out. -/
def tagOf (ns root path : String) : String :=
  CUnit.sanitizeTag ((System.FilePath.mk path).fileStem.getD "unit" ++ "_" ++
    String.ofList (Nat.toDigits 16 (hash (ns ++ "\x00" ++ root ++ "\x00" ++ path)).toNat))

/-- The largest number of nodes the expanded tree of one type-table
entry of a program may have (each entry counted on its own: an inline
declaration signature's return and parameter entries separately; a
function type entry, as a pointer to a function has, with its return and
parameter trees) for the round-trip
comparison (`roundTrip`): the derived `BEq` of
`Ast.QualType` walks the tree, which a program sharing its types can make
exponentially larger than its encoding (`Ast.TypeIntern`). -/
def maxTypeTree : Nat := 4096

/-- The number of nodes of the tree of each entry of the type table of an
encoded program (`types`, whose entries name their components by their
indices, each before it), up to `maxTypeTree + 1`, or why the table is not
one. It expects the encoder's table shape (the caller passes encoder
output, and decodes it afterwards): it checks the component indices that
are present, and counts an entry missing a component (a `pointer`
without `pointee`, say) as one node. -/
def typeTreeSizes (doc : Json) : Except String (Array Nat) := do
  let some (.arr ts) := doc.get? "types" | throw "the encoding has no type table"
  let mut sizes : Array Nat := #[]
  for t in ts do
    let idx (k : String) : List Json := match t.get? k with | some j => [j] | none => []
    let kids : List Json := match t.get? "kind" with
      | some (.str "pointer") => idx "pointee"
      | some (.str "array") => idx "elem"
      | some (.str "atomic") => idx "base"
      | some (.str "function") => match t.get? "f" with
        | some f => (match f.get? "ret" with | some r => [r] | none => []) ++
          (match f.get? "params" with | some (.arr ps) => ps.toList | _ => [])
        | none => []
      | _ => []
    let mut n := 1
    for k in kids do
      let some i := (match k with | .num m 0 => if m ≥ 0 then some m.toNat else none | _ => none)
        | throw "a type table entry names a component that is not an index"
      let some s := sizes[i]? | throw "a type table entry names a later one"
      n := min (n + s) (maxTypeTree + 1)
    sizes := sizes.push n
  return sizes

/-- **The round trip**: the canonical encoding of `p`
(`Ast.JsonCodec.encodeChecked`), when it decodes to `p` itself, compared
structurally (the derived `BEq` of `Ast.Program`), not by its text; or why
not. A program the encoding cannot represent is refused: the record names a program by its encoding, and two programs
with one encoding would have one identity (`AstRecord.identity`). The
pinned codec claims to represent every program it encodes (it keeps a
`bits` width since lean-c-frontend#276, and `encodeChecked` refuses the
floating constants and the depths it cannot keep), so the comparison
checks that claim rather than a known loss (`roundTripWith` takes the
decoder, which the tests replace to reach it). A
program with an entry of its encoding's type table of more than `maxTypeTree` nodes as a tree is refused
too, before the comparison, which can take time exponential in the size of the shared type
graph (a type with no shared parts takes time linear in its tree). -/
def roundTripWith (decode : Json → Except Ast.JsonCodec.DecError Ast.Program)
    (what : String) (p : Ast.Program) : Except String String := do
  let doc ← (Ast.JsonCodec.encodeChecked p).mapError (s!"{what} cannot be encoded: {·}")
  let j ← (Json.parse doc).mapError (s!"{what}: its encoding does not parse: {·}")
  let sizes ← (typeTreeSizes j).mapError (s!"{what}: {·}")
  if sizes.any (· > maxTypeTree) then
    throw s!"{what} has a type (an entry of its encoding's type table) of more than {maxTypeTree} nodes as a tree (a chain of typedefs of function types, say), which the comparison of the program with its encoding read back cannot afford; it is not recorded"
  let q ← (decode j).mapError fun e => s!"{what}: its encoding does not decode: {e}"
  unless q == p do
    throw s!"{what} is not the program its encoding reads back as (at {(Ast.JsonCodec.firstDifference p q).getD "?"}): the frontend's encoding cannot represent it, so a record of it would not name it exactly; it is not recorded"
  return doc

/-- `roundTripWith` with the frontend's decoder: what both writers use. -/
def roundTrip (what : String) (p : Ast.Program) : Except String String :=
  roundTripWith Ast.JsonCodec.decode what p

/-- The settings a frozen unit is compiled with: exactly those the
frozen interface takes (docs/design/IMAGE-CHECK.md section 5, *Accepted
configurations*): the PIE level, required; the optimisation level, which
the unit is compiled at (`Compile.Opts.optLevel`: at `-O0` no optional
selection rule, `X64.rulesFor`) and which its record and note name, so
that the check replays it; the stack-clash setting, which changes no code
and under which the dynamic-allocation gate runs (`CUnit.dynAllocGate`),
named by the record and the note, so that every replay re-runs it; and the section flags, which the driver takes
as provenance (they select nothing in the backend, docs/DRIVER.md,
*Code-generation settings*). The
visibility is the default one, the only one a frozen unit is compiled
with (`Compile.Opts.hiddenDefault` false: a frozen compile has no
visibility setting, where `-c` has `-fvisibility=hidden`, #245);
no other driver setting applies. -/
structure Settings where
  /-- The effective PIE level (0, 1 or 2): of `-fno-pie`, `-fpie` or
  `-fPIE`, which a frozen compile takes explicitly (it has no host
  compile to follow). -/
  pie : Nat
  optLevel : OptLevel := .O0
  functionSections : Bool := false
  dataSections : Bool := false
  /-- `-f[no-]stack-clash-protection`, the last given: changes no code,
  and the dynamic-allocation gate (`CUnit.dynAllocGate`) refuses a unit
  with a dynamic allocation under it; the note names it
  (`FrozenNote.stackClash`), so that every replay re-runs the gate. -/
  stackClashProtection : Bool := false

/-- The driver's code-generation settings of `s` (the default visibility),
as a record writes them (`AstRecord.codegenJson`). -/
def Settings.codegen (s : Settings) : Codegen :=
  { optLevel := s.optLevel, pie := some s.pie, functionSections := s.functionSections,
    dataSections := s.dataSections, stackClashProtection := s.stackClashProtection }

/-- Why `compile` does not take the settings `s`, if it does not: a PIE
level other than 0, 1 or 2. -/
def settingsRefusal? (s : Settings) : Option String :=
  if s.pie > 2 then some "the PIE level is not 0, 1 or 2" else none

/-- What a frozen compile is given: the program and the pinned record of
its elaboration (`Embed.Included`'s `elaborated.program` and `record`),
the manifest the record names, and the package's name. -/
structure Input where
  program : Ast.Program
  record : Pinned.Record
  manifest : Pinned.Manifest
  package : String

/-- What a frozen compile gives: with what it was given, so that a record
of it (`AstRecord.frozenToJson`) names the inputs and settings of this
compile and no other. -/
structure Output where
  /-- The inputs and the settings of the compile. -/
  input : Input
  settings : Settings
  /-- The post-intake unit (`FrozenIntake.intake`), and the canonical
  encodings of the program and of the unit (`roundTrip`). -/
  unit : Ast.Program
  astDocument : String
  unitDocument : String
  /-- The SHA-256 of `astDocument`: the AST's hash, as its record names
  it (`ast.sha256`). -/
  astSha256 : String
  /-- The compiled unit (`CUnit.compileProgram`) and its printed
  assembly. -/
  obj : Backend.X64.Obj
  asm : String
  /-- The `Compile.Opts` it was compiled with. -/
  opts : Compile.Opts
  /-- Its record note (`UnitRecord.FrozenNote`), whose descriptor
  `UnitRecord.noteAsm` appends to `asm` for the object. -/
  note : UnitRecord.FrozenNote

/-- The logical root and the path in it of the primary file `main` of
the manifest `m` (`m.source/path`), or why it is not one: the path in the
normal form `Pinned.run` gives it (nonempty components, none `.` or `..`),
so that each logical path has one normalized spelling, and so one tag
input (two logical paths of one physical file, through a symlink, are
two inputs, whose tags are distinct but for a collision of the 64-bit
hash, which a link's refusal of duplicate tags is for, once a link
recognises frozen units: IMAGE-CHECK.md section 9, PR 6; today's
unchecked links of frozen units do not refuse them). -/
def rootAndPath (m : Pinned.Manifest) (main : String) : Except String (String × String) := do
  let some path := (main.dropPrefix? (m.source ++ "/")).map (·.toString)
    | throw s!"the record's primary file '{main}' is not in the manifest's source root '{m.source}'"
  let parts := path.splitOn "/"
  unless !path.isEmpty && parts.all (fun c => !c.isEmpty && c != "." && c != "..") do
    throw s!"the record's primary file '{main}' is not a normalized path in the source root '{m.source}' (as the pinned frontend names it)"
  if (m.source ++ path).contains '\x00' then throw "the primary file's name has a NUL byte"
  return (m.source, path)

/-- The edition of C of the manifest `m`'s dialect (`Driver.editionOf` of
its name: `c99` and `gnu99` give C99, the C11 and C17 dialects C17), the
edition of the profile a frozen unit is compiled and replayed under, or
why it has none (a C23 dialect, which lean-cc does not implement). -/
def editionOf (m : Pinned.Manifest) : Except String VerifiedCC.C.Std :=
  match Driver.editionOf (some m.dialect.name) with
  | some e => .ok e
  | none => .error s!"the manifest's dialect '{m.dialect.name}' has no edition lean-cc implements (C99 and C17: the C99, C11, C17 and C18 dialects and their GNU forms)"

/-- Is `pkg` a package name a namespace can carry: nonempty, without `@`
(the namespace's separator) or a NUL byte (the tag hash's)? The compile
and the check of its record both require it. -/
def packageOk (pkg : String) : Bool :=
  !pkg.isEmpty && !pkg.contains '\x00' && !pkg.contains '@'

/-- Does parsing the canonical texts of the manifest `m` and the record `r`
(`Manifest.toJson.render`, `Record.render`) give the same texts back, so
that the record of the compile embeds texts its check takes as canonical?
(A manifest built in memory with its profile's lists out of order does
not.) The text names the target by name only: its facts are
`FrozenIntake.intake`'s gate. -/
def canonicalInputs (m : Pinned.Manifest) (r : Pinned.Record) : Bool :=
  let mt := FrozenIntake.manifestText m
  let rt := r.render
  (Pinned.Manifest.parse mt).toOption.map FrozenIntake.manifestText == some mt &&
    (Pinned.Record.parse rt).toOption.map (·.render) == some rt

/-- **Compile a frozen unit** with the settings `s` (the module
docstring), or say why it cannot be. -/
def compile (i : Input) (s : Settings) : Except String Output := do
  if let some e := settingsRefusal? s then throw e
  let m := i.manifest
  if let .error e := m.validate then throw s!"the manifest: {e}"
  let digest := m.digest
  unless i.record.manifest == digest do
    throw s!"the pinned record names the manifest {i.record.manifest}, not this one ({digest})"
  unless canonicalInputs m i.record do
    throw "the manifest or the pinned record does not read back from its canonical text as itself (a profile list out of order, say)"
  let pkg := i.package
  unless packageOk pkg do
    throw s!"the package name '{pkg}' must be nonempty, without '@' or a NUL byte"
  let (root, path) ← rootAndPath m i.record.main
  let ns := namespaceOf pkg digest
  let what := s!"{i.record.main} (frozen)"
  let astDocument ← roundTrip s!"{what}: the program" i.program
  let unit ← FrozenIntake.intake what m i.record i.program
  let unitDocument ← roundTrip s!"{what}: the unit" unit
  let tag := tagOf ns root path
  -- The profile of the manifest's edition (as `CUnit.compileCSrc` takes
  -- the edition of `-std=`), at trailing-array level 0: the manifest has
  -- no trailing-array field yet, and an absent one means 0
  -- (docs/design/SUBOBJECT-PTR.md, section 3.8).
  let prof := VerifiedCC.C.Profile.ofStd (← editionOf m)
  -- The driver's refusal of a declared function's address in a non-PIE
  -- compile (`FnAddr.noPieRefusal`), as `-c` makes it; a frozen unit is
  -- never PIC.
  if let some e := FnAddr.addrRefusal false (CUnit.codeModelOf s.pie 0 == .nonPic) unit then throw e
  -- The dynamic-allocation gate under `-fstack-clash-protection`.
  CUnit.dynAllocGate what s.stackClashProtection unit
  -- The driver's one emission function (`CUnit.emitText`, pinned by
  -- `emitText_eq`), as `-c`'s `compileToAsm` uses.
  -- No line rows: a frozen compile has no debug setting (`--compile-frozen`
  -- refuses `-g`).
  let (obj, asm) ← CUnit.emitText what tag prof (CUnit.codeModelOf s.pie 0) false s.optLevel false [] unit
  -- A definition of a name GNU ld assigns or makes (issue #984).
  CUnit.ldAssignedGate what obj
  return { input := i, settings := s, unit, astDocument, unitDocument,
           astSha256 := Sha256.hashString astDocument, obj, asm,
           opts := { unitTag := tag, profile := prof, codeModel := CUnit.codeModelOf s.pie 0, optLevel := s.optLevel,
                     debugLines := false, debugPrefixMap := [] },
           note := { tag, hash := UnitRecord.hex16 (UnitRecord.fnv1a64 asm), pie := s.pie,
                     level := s.optLevel, stackClash := s.stackClashProtection, ns, root, path } }

end Driver.Frozen
