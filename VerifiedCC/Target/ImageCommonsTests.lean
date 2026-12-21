/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCommons
import VerifiedCC.Target.ImageTests

/-!
# Tests of the check of a link with commons (docs/design/COMMON-EVIDENCE.md, section 9)

On a hand-built image and input witness (`cFile`, `cRaw`, `cWit`): our
common-only unit `a.o` (`.comm x,4,4`), a foreign `b.o` with a weak `x`
in its `.data` (case 1, *common beats weak*), and a foreign startup
object. The fixture is accepted, and each refusal of section 8 that the
checker owns is reached by a minimal mutation of it, every earlier guard
still satisfied. The tests are evaluated when the file is elaborated
(`run_tac expectEq`).
-/

namespace VerifiedCC.Target.ImageCommonsTests

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck
open VerifiedCC.Target.CommonEvidence VerifiedCC.Target.ImageCommons VerifiedCC.Target.ImageTests
open VerifiedCC.Target.LinkTests (envRetL)

/-! ## The fixture -/

def cSecs : List Elf.Section :=
  [sec0, { textSec with size := 0x20 },
    { sec0 with index := 2, name := ".data", type := 1, flags := 3, addr := 0x403000, size := 0x10 },
    { sec0 with index := 3, name := ".bss", type := 8, flags := 3, addr := 0x404000, size := 0x10 }]

/-- The image's `x`: the common allocation, in `.bss`. -/
def xSym : Elf.Symbol := { index := 2, name := "x", value := 0x404000, size := 4, bind := 1, type := 1, shndx := 3 }

def cFile (xs : Elf.Symbol := xSym) : Elf.File :=
  { relocFile 1 with
    header := { type := 2, entry := 0x401000, phoff := 0, shoff := 0, phnum := 0, shnum := 4, shstrndx := 0 }
    sections := cSecs
    relocs := []
    symbols := [{ symAt envRetL 0x401000 with index := 1 }, xs] }

/-- The fixture's file. -/
def cF : Elf.File := cFile

def cRaw (xs : RawSym := { name := "x", value := 0x404000, size := 4, func := false, obj := true }) : RawImage :=
  { sections := [{ name := ".text", addr := 0x401000, size := 0x20, exec := true, bytes := ⟨Array.replicate 0x20 0⟩ },
      { name := ".data", addr := 0x403000, size := 0x10, write := true, bytes := ⟨Array.replicate 0x10 0⟩ },
      { name := ".bss", addr := 0x404000, size := 0x10, write := true, nobits := true }]
    symbols := [{ name := envRetL, value := 0x401000, size := 0, func := true, obj := false }, xs] }

/-- Our unit: `.comm x,4,4` only. -/
def aUnit (size : Nat := 4) : CompiledUnit :=
  { name := "a", pieces := [], defs := [{ name := "x", func := false, size, form := .common 4 }] }

def nullSec : InputSec := { name := "", type := 0, flags := 0, size := 0, align := 0 }
def iText (size : Nat := 0) : InputSec := { name := ".text", type := 1, flags := 6, size, align := 1 }
def iData (size : Nat := 4) : InputSec := { name := ".data", type := 1, flags := 3, size, align := 4 }

def aSyms : List InputSym := [{ index := 1, name := "x", bind := 1, type := 1, vis := 0, place := .common 4 4 false, size := 4 }]
def aObj : InputObj := { occ := 0, name := "a.o", notes := ["rec-a"], secs := [nullSec, iText], syms := aSyms }

def bX : InputSym := { index := 1, name := "x", bind := 2, type := 1, vis := 0, place := .section 2 0, size := 4 }
def bObj (x : InputSym := bX) : InputObj :=
  { occ := 1, name := "b.o", notes := [], secs := [nullSec, iText, iData], syms := [x] }

def sObj : InputObj :=
  { occ := 2, name := "start.o", notes := [], secs := [nullSec, iText 0x20],
    syms := [{ index := 1, name := envRetL, bind := 1, type := 2, vis := 0, place := .section 1 0, size := 0 }] }

def textStmt : Option (Nat × String) := some (10, " *(.text .stub .text.*)")

def cRows : List MapRow :=
  [{ name := ".text", owner := "start.o", out := some ".text", addr := 0x401000, size := 0x20, stmt := textStmt },
   { name := ".text", owner := "a.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt },
   { name := ".text", owner := "b.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt },
   { name := ".data", owner := "b.o", out := some ".data", addr := 0x403000, size := 4, stmt := some (20, " *(.data .data.*)") },
   { name := "COMMON", owner := "a.o", out := some ".bss", addr := 0x404000, size := 4, stmt := some (30, " *(COMMON)") }]

def cWit : InputWitness :=
  { inputs := [aObj, bObj, sObj], rows := cRows, symRows := [{ row := 4, addr := 0x404000, text := "x" }],
    assigns := [], allocs := [{ name := "x", size := 4, file := "a.o" }], assoc := [(0, 0), (1, 1)],
    loads := [], needed := [] }

def aRep : UnitObj := { note := "rec-a", secs := aObj.secs, syms := aObj.syms }

/-- The check of the parsed fixture (`checkParsed`, what `checkFileCommons`
runs after the parse), with the witness in canonical order. -/
def run (w : InputWitness := cWit) (units : List CompiledUnit := [aUnit]) (objs : List UnitObj := [aRep])
    (f : Elf.File := cFile) (R : RawImage := cRaw) (contracts : List ForeignFn := []) : List Problem :=
  if !occDistinct w then [.commonInputUnknown "two selected inputs have one occurrence identity"] else
  checkParsed f R "" units contracts envRetL none none [] (canonWitness w) objs

/-- The model of the fixture, when the stages pass. -/
def modelOf : Option Linked :=
  match commonStage cFile cRaw [aUnit] [] envRetL [] (canonWitness cWit) [aRep] with
  | .ok (_, M) => some M.L
  | .error _ => none

/-- The first problem's constructor name, for the mutations. -/
def tagOf : Problem → String
  | .commonNoMap => "commonNoMap" | .commonRegistered .. => "commonRegistered"
  | .commonMapUnreadable .. => "commonMapUnreadable" | .commonMapIncomplete .. => "commonMapIncomplete"
  | .commonInputUnknown .. => "commonInputUnknown" | .commonInputAmbiguous .. => "commonInputAmbiguous"
  | .commonOrderUnknown .. => "commonOrderUnknown" | .commonInputForm .. => "commonInputForm"
  | .commonUnitInput .. => "commonUnitInput" | .commonInputSection .. => "commonInputSection"
  | .commonAllocation .. => "commonAllocation" | .commonAssigned .. => "commonAssigned"
  | .commonProvider .. => "commonProvider" | .commonProviderUnsized .. => "commonProviderUnsized"
  | .commonProviderKind .. => "commonProviderKind" | .commonRow .. => "commonRow"
  | .commonContribution .. => "commonContribution" | .commonDiscarded .. => "commonDiscarded"
  | .commonDiscardedUnit .. => "commonDiscardedUnit" | .commonShared => "commonShared"
  | .commonDynamic .. => "commonDynamic" | .commonCopy .. => "commonCopy" | .commonEntry .. => "commonEntry"
  | .link (.badCommon _) => "badCommon" | .visibility .. => "visibility" | .arity .. => "arity"
  | .sseArity .. => "sseArity"
  | p => s!"other: {p}"

def tags (ps : List Problem) : List String := ps.map tagOf

/-- **The fixture is accepted**, and its model has the common
allocation of `x`, 4 bytes at `0x404000`, our prefix the whole of it. -/
theorem accepted : True := by
  run_tac (expectEq (tags (run)) [])
  run_tac (expectEq (ourCommonNames [aUnit]) ["x"])
  run_tac (expectEq (modelOf.map fun L => (L.resolution "x", L.commonPieces.map fun p => (p.base, p.hi, p.foreign)))
      (some (some (.commonStorage 4 4), [(0x404000, 0x404004, false)])))
  run_tac (expectEq (modelOf.map fun L => commonAligns L (modelIndex L)) (some [("x", 4)]))
  -- The driver's collection leaves the association to the check.
  run_tac (expectEq (tags (run { cWit with assoc := [] })) [])
  trivial

/-- Replace the `i`-th element. -/
def setAt {α : Type} (xs : List α) (i : Nat) (x : α) : List α := xs.set i x

/-! ## Each refusal by a minimal mutation (section 9, *Unit tests*) -/

def copyReloc : Elf.Reloc := { offset := 0x404000, type := 5, sym := 1, addend := 0 }
def copySec : Elf.RelocSection := { index := 9, name := ".rela.dyn", target := 0, relocs := [copyReloc] }

/-- The fixture with `x` in `.dynsym` and a COPY of it. -/
def dynFile : Elf.File :=
  { cF with
    dynsyms := [{ xSym with index := 1 }]
    dynRelocs := [copySec] }

/-- Section 6: a shared object, our name in `.dynsym`, a COPY naming it;
all reported. -/
theorem dynamic_refusals : True := by
  run_tac (expectEq (tags (run (f := dynFile))) ["commonDynamic", "commonCopy"])
  run_tac (expectEq (tags (run (f := { cF with header := { cF.header with type := 3 } }))) ["commonShared"])
  trivial

/-- Intake: an owner outside the inputs; a duplicate spelling; an LTO
input; a `--just-symbols` input (a row of our name, no section row). -/
theorem intake_refusals : True := by
  run_tac (expectEq (tags (run { cWit with rows := cWit.rows ++ [{ name := ".text", owner := "zz.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt }] }))
      ["commonInputUnknown"])
  run_tac (expectEq (tags (run { cWit with inputs := cWit.inputs ++ [{ bObj with occ := 3 }] })) ["commonInputAmbiguous"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, { bObj with secs := bObj.secs ++ [{ iData with name := ".gnu.lto_x" }] }, sObj] }))
      ["commonInputUnknown"])
  run_tac (expectEq (tags (run { cWit with inputs := cWit.inputs ++ [{ bObj with occ := 3, name := "js.o" }] })) ["commonInputUnknown"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj, { sObj with occ := 1 }] })) ["commonInputUnknown"])
  trivial

def sorted : List MapRow :=
  cRows.map fun r => if r.name == ".text" then { r with stmt := some (10, " *(SORT_BY_ALIGNMENT(.text))") } else r
def split : List MapRow := setAt cRows 2 { (cRows[2]!) with stmt := some (11, " *(.text.b)") }
def both : List MapRow :=
  cRows.map fun r => if r.name == ".text" then { r with stmt := some (10, " *(.text.a .text.b)") } else r
def sRef : InputSym := { index := 2, name := "x", bind := 1, type := 1, vis := 0, place := .undef, size := 0 }
def stripped : Elf.File := { cF with symbols := cF.symbols.filter (·.name != "x") }

/-- The input order: a sorted statement; two adjacent selectors that
together, but neither alone, list every relevant input; one selector
listing them is read. -/
theorem order_refusals : True := by
  run_tac (expectEq (tags (run { cWit with rows := sorted })) ["commonOrderUnknown"])
  run_tac (expectEq (tags (run { cWit with rows := split })) ["commonOrderUnknown"])
  run_tac (expectEq (tags (run { cWit with rows := both })) [])
  trivial

/-- Input forms: a TLS row, a weak common, a regular row in an
`SHF_MERGE` section, a row past its section; an undefined `STT_OBJECT`
reference is admitted, an undefined `STT_TLS` one is not; a foreign
`static int x` (`STB_LOCAL`) is filtered out. -/
theorem form_refusals : True := by
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj { bX with type := 6 }, sObj] })) ["commonInputForm"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj { bX with place := .common 4 4 false }, sObj] })) ["commonInputForm"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, { bObj with secs := [nullSec, iText, { iData with flags := 0x13 }] }, sObj] }))
      ["commonInputForm"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj { bX with size := 8 }, sObj] })) ["commonInputForm"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj, { sObj with syms := sObj.syms ++ [sRef] }] })) [])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj, { sObj with syms := sObj.syms ++ [{ sRef with type := 6 }] }] }))
      ["commonInputForm"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj, { sObj with syms := sObj.syms ++ [{ sRef with bind := 0, place := .section 1 0 }] }] }))
      [])
  trivial

/-- `UnitIdentity`: a second note; a table that differs from the
replay's; an added allocated section; no input with the record. -/
theorem unit_input_refusals : True := by
  run_tac (expectEq (tags (run { cWit with inputs := [{ aObj with notes := ["rec-a", "rec-b"] }, bObj, sObj] })) ["commonUnitInput"])
  run_tac (expectEq (tags (run (objs := [{ aRep with syms := aSyms.map fun s => { s with size := 8, place := .common 8 4 false } }])))
      ["commonUnitInput"])
  run_tac (expectEq (tags (run { cWit with inputs := [{ aObj with secs := aObj.secs ++ [{ iData with name := ".foo", flags := 2 }] }, bObj, sObj] }))
      ["commonUnitInput"])
  run_tac (expectEq (tags (run (objs := [{ aRep with note := "rec-z" }]))) ["commonUnitInput"])
  run_tac (expectEq (tags (run { cWit with assoc := [(0, 0)] })) ["commonUnitInput"])
  trivial

/-- An active assignment to our name; an inactive `[!provide]` is no
assignment (the collector leaves it out). -/
theorem assigned : True := by
  run_tac (expectEq (tags (run { cWit with assigns := [{ addr := 0x500000, target := "x" }] })) ["commonAssigned"])
  run_tac (expectEq (tags (run { cWit with assigns := [{ addr := 0x500000, target := "q" }] })) [])
  trivial

/-- The interim `STT_COMMON` guard on the image row (case 21). -/
theorem stt_common_row : True := by
  run_tac (expectEq (tags (run (f := cFile { xSym with type := 5 }))) ["commonRow"])
  trivial

/-- Request validity: a zero-size foreign request is `linkWith`'s own
`badCommon`. -/
theorem bad_request : True := by
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj { bX with place := .common 0 4 false, bind := 1 }, sObj] }))
      ["badCommon"])
  trivial

/-- Placements of a regular row's section: no map row; only a discarded
row; two rows; a resized row. -/
theorem placement_refusals : True := by
  run_tac (expectEq (tags (run { cWit with rows := cRows.filter (·.name != ".data") })) ["commonMapIncomplete"])
  run_tac (expectEq (tags (run { cWit with rows := setAt cRows 3 { (cRows[3]!) with out := none, stmt := none } })) ["commonDiscarded"])
  run_tac (expectEq (tags (run { cWit with rows := cRows ++ [{ (cRows[3]!) with addr := 0x403008 }] })) ["commonInputSection"])
  run_tac (expectEq (tags (run { cWit with rows := setAt cRows 3 { (cRows[3]!) with size := 8 } })) ["commonInputSection"])
  trivial

/-- The allocation: the common table's size; a second, conflicting
table row; the symbol row elsewhere; the next symbol row inside the
extent (`--sort-common`, case 13); a `LARGE_COMMON` row; the kept
allocation's final symbol missing; the allocation's `COMMON` row
discarded (`--gc-sections`); with the discarded list suppressed. -/
theorem allocation_refusals : True := by
  run_tac (expectEq (tags (run { cWit with allocs := [{ name := "x", size := 8, file := "a.o" }] })) ["commonAllocation"])
  run_tac (expectEq (tags (run { cWit with allocs := cWit.allocs ++ [{ name := "x", size := 16, file := "b.o" }] })) ["commonAllocation"])
  run_tac (expectEq (tags (run { cWit with symRows := [{ row := 4, addr := 0x404004, text := "x" }] })) ["commonAllocation"])
  run_tac (expectEq (tags (run { cWit with symRows := cWit.symRows ++ [{ row := 4, addr := 0x404002, text := "y" }] }))
      ["commonAllocation"])
  run_tac (expectEq (tags (run { cWit with symRows := cWit.symRows ++ [{ row := 4, addr := 0x404004, text := "y" }] })) [])
  run_tac (expectEq (tags (run { cWit with rows := setAt cRows 4 { (cRows[4]!) with name := "LARGE_COMMON" } })) ["commonAllocation"])
  run_tac (expectEq (tags (run (f := stripped))) ["commonAllocation"])
  run_tac (expectEq (tags (run { cWit with rows := setAt cRows 4 { (cRows[4]!) with out := none, stmt := none }, symRows := [] }
      (f := stripped))) ["commonDiscarded"])
  run_tac (expectEq (tags (run { cWit with rows := cRows.take 4, symRows := [] } (f := stripped))) ["commonMapIncomplete"])
  trivial

/-- `contributions`: a model with our request of 2 in place of the
replay's 4 (the unit and its replay disagree) is refused. -/
theorem contribution_refusal : True := by
  run_tac (expectEq (tags (run (units := [aUnit 2]))) ["commonContribution"])
  trivial

/-- The final row: its `st_size`, its binding. -/
theorem row_refusals : True := by
  run_tac (expectEq (tags (run (f := cFile { xSym with size := 8 }))) ["commonRow"])
  run_tac (expectEq (tags (run (f := cFile { xSym with bind := 2 }))) ["commonRow"])
  trivial

/-! ## A regular foreign winner -/

/-- `b.o` with a strong `x` in `.data`: the image's `x` is its row. -/
def strongX (size : Nat := 4) (type : Nat := 1) : InputSym := { bX with bind := 1, size, type }

def strongWit (size : Nat := 4) (type : Nat := 1) : InputWitness :=
  { cWit with inputs := [aObj, bObj (strongX size type), sObj], allocs := [], symRows := [], rows := cRows.take 4 }

def strongFile (size : Nat := 4) (type : Nat := 1) : Elf.File :=
  cFile { xSym with value := 0x403000, shndx := 2, size, type }

def strongRaw (size : Nat := 4) : RawImage :=
  cRaw { name := "x", value := 0x403000, size, func := false, obj := true }

/-- **A sized strong foreign winner is accepted** (case 2), its model
definition the witnessed row (`L.providerDef`); an unsized one is
refused with its own diagnostic (case 4); a function winning our object
common is refused (`commonProviderKind`); the image symbol away from
the placed row is refused (`commonProvider`). -/
theorem regular_winner : True := by
  run_tac (expectEq (tags (run (strongWit) (f := strongFile) (R := strongRaw))) [])
  run_tac (expectEq (tags (run (strongWit 0) (f := strongFile 0) (R := strongRaw 0))) ["commonProviderUnsized"])
  run_tac (expectEq (tags (run (strongWit 4 2) (f := strongFile 4 2) (R := strongRaw))) ["commonProviderKind"])
  run_tac (expectEq (tags (run (strongWit) (f := cFile { xSym with value := 0x403004, shndx := 2 }) (R := strongRaw)))
      ["commonProvider"])
  trivial

/-! ## Unassociated inputs (settled item 16) -/

/-- **The verdict does not depend on where the inputs sit**: the
fixture's inputs in another order, the unassociated startup object
moved first, give the same result (`checkFileCommons_unassoc_perm`
proves it for every permutation). -/
theorem unassoc_moved : True := by
  run_tac (expectEq (tags (run { cWit with inputs := [sObj, aObj, bObj] })) (tags (run)))
  run_tac (expectEq (tags (run { cWit with inputs := [bObj, sObj, aObj] })) (tags (run)))
  run_tac (expectEq (tags (run { cWit with inputs := [sObj, aObj, bObj], assigns := [{ addr := 0, target := "x" }] }))
      (tags (run { cWit with assigns := [{ addr := 0, target := "x" }] })))
  trivial

/-! ## The legacy gate (section 5.1) -/

/-- `checkFile` reports `commonEntry` for a unit with a common-form
definition, beside its other problems. -/
theorem checkFile_commonEntry {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {foreign : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {f : Elf.File} {R : RawImage} {ps : List Problem} {L : Linked}
    (hf : Elf.parse b = .ok f) (hR : f.toRawImage = .ok R)
    (hm : modelFast f R units foreign envRet = .ok (ps, L)) {p : Problem} (hp : p ∈ commonEntryProblems units) :
    p ∈ checkFile b listing units foreign envRet start iface protos := by
  simp only [checkFile, hf, hR, bind, Except.bind, Except.map, hm, List.mem_append]
  simp [hp]

/-- A labelled regular `x` of a passing unit turned into `.common 4`
gets `commonEntry`; with a conflicting `get:1` contract against `int
get(void)`, `checkFile` reports both `arity` and `commonEntry`
(`checkFile_arity`, `checkFile_commonEntry`). -/
theorem legacy_gate : True := by
  run_tac (expectEq (commonEntryProblems [aUnit]) [.commonEntry "a" "x"])
  run_tac (expectEq (commonEntryProblems [ImageUnits.aux]) [])
  run_tac (expectEq (arityProblems getProtos [{ name := "get", arity := 1 }]).length 1)
  trivial

end VerifiedCC.Target.ImageCommonsTests
