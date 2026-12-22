/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCommons
import VerifiedCC.Target.ImageTests
import VerifiedCC.Target.ElfTests

/-!
# Tests of the check of a link with commons (docs/design/COMMON-EVIDENCE.md, section 9)

On a hand-built image and input witness (`cFile`, `cRaw`, `cWit`): our
common-only unit `a.o` (`.comm x,4,4`), a foreign `b.o` with a weak `x`
in its `.data` (case 1, *common beats weak*), and a foreign startup
object. The fixture is accepted, and each refusal of section 8 that the
checker owns is reached by a minimal mutation of it, every earlier guard
still satisfied. `commonMapUnreadable` is the collector's (the map
parser, `Driver.CommonEvidence.parseLinkMap`), and is tested there
(`CommonEvidenceTests`), not here. The tests are evaluated when the file is elaborated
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
    assigns := [], allocs := [{ name := "x", size := 4, file := "a.o" }],
    loads := [], needed := [] }

def aRep : UnitObj := { note := "rec-a", secs := aObj.secs, syms := aObj.syms }

/-- The check of the parsed fixture: what `checkFileCommons` runs after
the parse (`preStage` on the witness in canonical order, then
`checkParsed` on `focusOf` it). -/
def run (w : InputWitness := cWit) (units : List CompiledUnit := [aUnit]) (objs : List UnitObj := [aRep])
    (f : Elf.File := cFile) (R : RawImage := cRaw) (contracts : List ForeignFn := [])
    (iface : Option Open.Iface := none) (protos : List ForeignFn := []) : List Problem :=
  if !occDistinct w then [.commonInputUnknown "two selected inputs have one occurrence identity"] else
  match preStage f units (canonWitness w) objs with
  | .error ps => ps
  | .ok () => checkParsed f R "" units contracts envRetL none iface protos (focusOf units objs (canonWitness w)) objs

/-- The model of the fixture, when the stages pass. -/
def modelOf : Option Linked :=
  match commonStage cFile cRaw [aUnit] [] envRetL [] (focusOf [aUnit] [aRep] (canonWitness cWit)) [aRep] with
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
  | .sseArity .. => "sseArity" | .declsFit .. => "declsFit" | .objsFit .. => "objsFit"
  | .foreignExtSyms .. => "foreignExtSyms"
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

/-- A `--just-symbols` input with a common `x` row: no map row of its own,
but a common-table row naming it (case 16, P18). -/
def jsObj : InputObj := { aObj with occ := 3, name := "js.o", notes := [] }
def jsWit : InputWitness :=
  { cWit with inputs := cWit.inputs ++ [jsObj], allocs := cWit.allocs ++ [{ name := "x", size := 4, file := "js.o" }] }

/-- Intake: an owner outside the inputs; a duplicate spelling; an LTO
input; a `--just-symbols` input (a row of our name, no section row),
also with a common row named by the common table. -/
theorem intake_refusals : True := by
  run_tac (expectEq (tags (run { cWit with rows := cWit.rows ++ [{ name := ".text", owner := "zz.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt }] }))
      ["commonInputUnknown"])
  run_tac (expectEq (tags (run { cWit with inputs := cWit.inputs ++ [{ bObj with occ := 3 }] })) ["commonInputAmbiguous"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, { bObj with secs := bObj.secs ++ [{ iData with name := ".gnu.lto_x" }] }, sObj] }))
      ["commonInputUnknown"])
  run_tac (expectEq (tags (run { cWit with inputs := cWit.inputs ++ [{ bObj with occ := 3, name := "js.o" }] })) ["commonInputUnknown"])
  run_tac (expectEq (tags (run { cWit with inputs := [aObj, bObj, { sObj with occ := 1 }] })) ["commonInputUnknown"])
  run_tac (expectEq (tags (run jsWit)) ["commonInputUnknown"])
  trivial

def sorted : List MapRow :=
  cRows.map fun r => if r.name == ".text" then { r with stmt := some (10, " *(SORT_BY_ALIGNMENT(.text))") } else r
def split : List MapRow := setAt cRows 2 { (cRows[2]!) with stmt := some (11, " *(.text.b)") }
def both : List MapRow :=
  cRows.map fun r => if r.name == ".text" then { r with stmt := some (10, " *(.text.a .text.b .text)") } else r
def sRef : InputSym := { index := 2, name := "x", bind := 1, type := 1, vis := 0, place := .undef, size := 0 }
def stripped : Elf.File := { cF with symbols := cF.symbols.filter (·.name != "x") }

/-- The fixture's rows and a second covering statement, `*(.rodata
.rodata.*)`, listing `first` then `second`. -/
def rodRows (first second : String) : List MapRow :=
  cRows ++ [{ name := ".rodata", owner := first, out := some ".text", addr := 0x401020, size := 0, stmt := some (15, " *(.rodata .rodata.*)") },
    { name := ".rodata", owner := second, out := some ".text", addr := 0x401020, size := 0, stmt := some (15, " *(.rodata .rodata.*)") }]

/-- The input order: a sorted statement; two adjacent selectors that
together, but neither alone, list every relevant input; one selector
listing them is read. Two statements that each list every relevant
input are read together: agreeing, accepted; disagreeing, refused. -/
theorem order_refusals : True := by
  run_tac (expectEq (tags (run { cWit with rows := sorted })) ["commonOrderUnknown"])
  run_tac (expectEq (tags (run { cWit with rows := split })) ["commonOrderUnknown"])
  run_tac (expectEq (tags (run { cWit with rows := both })) [])
  run_tac (expectEq (tags (run { cWit with rows := rodRows "a.o" "b.o" })) [])
  run_tac (expectEq (tags (run { cWit with rows := rodRows "b.o" "a.o" })) ["commonOrderUnknown"])
  trivial

/-! ### An orphan row under a covering statement (P24) -/

/-- `b.o` with its weak `x` in a section named `sec`; the map lists
`a.o`'s empty `.data` and then that section under `*(.data .data.*)`,
and `b.o` has no `.text` row, so that statement is the one covering both
inputs. -/
def orphanObj (sec : String) : InputObj :=
  { bObj with secs := [nullSec, iText, { iData with name := sec }] }
def orphanRows (sec : String) : List MapRow :=
  [cRows[0]!, cRows[1]!,
   { name := ".data", owner := "a.o", out := some ".data", addr := 0x403000, size := 0, stmt := some (20, " *(.data .data.*)") },
   { name := sec, owner := "b.o", out := some ".data", addr := 0x403000, size := 4, stmt := some (20, " *(.data .data.*)") },
   cRows[4]!]
def orphanWit (sec : String) : InputWitness :=
  { cWit with inputs := [aObj, orphanObj sec, sObj], rows := orphanRows sec }

/-- **An orphan is not input order** (P24, GNU ld 2.41: an input section
`.mydata` that no statement names, beside an output section `.mydata`,
is printed under that section's last statement, after its rows,
whatever the input order). `b.o`'s `.data.x`, which the statement
names, is read and accepted; its `.mydata`, printed under the same
statement as an orphan would be, is refused (`commonOrderUnknown`).
The selector reader takes `*(…)`, inside `KEEP` or not, and no other
form; the wildcards are `*` and `?`. -/
theorem orphan_rows : True := by
  run_tac (expectEq (tags (run (orphanWit ".data.x"))) [])
  run_tac (expectEq (run (orphanWit ".mydata"))
      [.commonOrderUnknown "the statement \" *(.data .data.*)\" lists b.o's section .mydata, which none of its patterns names (an orphan GNU ld appended after it)"])
  run_tac (expectEq (selectorPatterns " KEEP (*(.init_array))") (some [".init_array"]))
  run_tac (expectEq (selectorPatterns " *(.text .stub .text.*)") (some [".text", ".stub", ".text.*"]))
  run_tac (expectEq (selectorPatterns " startup.o(.text.boot)") none)
  run_tac (expectEq (selectorPatterns " *(EXCLUDE_FILE (*crtend.o) .ctors)") none)
  -- A `KEEP` inside a section pattern is part of it (the coordinator's P3 on round 7):
  -- `*(.aKEEPb)` names `.aKEEPb`, not `.ab`, so a row `.ab` under it is refused.
  run_tac (expectEq (selectorPatterns " *(.aKEEPb)") (some [".aKEEPb"]))
  run_tac (expectEq (selectorPatterns " KEEP (*(.aKEEPb))") (some [".aKEEPb"]))
  run_tac (expectEq (unnamedRow " *(.aKEEPb)" [("a.o", ".ab")]) (some ("a.o", ".ab")))
  run_tac (expectEq (unnamedRow " *(.aKEEPb)" [("a.o", ".aKEEPb")]) none)
  run_tac (expectEq (globMatch ".text.*_unlikely".toList ".text.f_unlikely".toList) true)
  run_tac (expectEq (globMatch ".text.*_unlikely".toList ".text.hot".toList) false)
  run_tac (expectEq (globMatch ".dat?".toList ".data".toList) true)
  trivial

/-! ### Two foreign contributors ordered by one statement (P1-1) -/

def dataStmt : Option (Nat × String) := some (20, " *(.data .data.*)")

/-- A second foreign weak `x`, in `d.o`'s `.data` (`dFlags`: its flags). -/
def dwObj (dFlags : Nat := 3) : InputObj :=
  { occ := 3, name := "d.o", notes := [], secs := [nullSec, iText, { iData with flags := dFlags }], syms := [bX] }

/-- `a.o b.o d.o` selected; the one statement covering the three,
`*(.data .data.*)`, lists `a.o d.o b.o`: the map's order, not the
command line's. -/
def twoRows : List MapRow :=
  [{ name := ".text", owner := "start.o", out := some ".text", addr := 0x401000, size := 0x20, stmt := textStmt },
   { name := ".text", owner := "a.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt },
   { name := ".data", owner := "a.o", out := some ".data", addr := 0x403000, size := 0, stmt := dataStmt },
   { name := ".data", owner := "d.o", out := some ".data", addr := 0x403000, size := 4, stmt := dataStmt },
   { name := ".data", owner := "b.o", out := some ".data", addr := 0x403004, size := 4, stmt := dataStmt },
   { name := "COMMON", owner := "a.o", out := some ".bss", addr := 0x404000, size := 4, stmt := some (30, " *(COMMON)") }]

def twoWit (dFlags : Nat := 3) : InputWitness :=
  { cWit with inputs := [aObj, bObj, sObj, dwObj dFlags], rows := twoRows, symRows := [{ row := 5, addr := 0x404000, text := "x" }] }

/-- The association of a witness, when the pre-model phases pass. -/
def assocOf (w : InputWitness) : Option (List (Nat × Nat)) :=
  match gather cFile [aUnit] {} (focusOf [aUnit] [aRep] (canonWitness w)) [aRep] with
  | .ok g => some g.assoc
  | .error _ => none

/-- **Two foreign contributors take the map's order** (`orderOf`): the
covering statement's `a.o d.o b.o`, so `d.o` (occurrence 3, renumbered
2 in the focus) is component 1 and `b.o` component 2, though `b.o` is
first on the command line; accepted. With `d.o`'s `.data`
`SHF_LINK_ORDER` (P22: GNU ld orders such sections by the sections they
link to), the statement is no evidence of the input order, and the link
is refused (`commonOrderUnknown`). -/
theorem two_contributors_order : True := by
  run_tac (expectEq (orderOf (focusOf [aUnit] [aRep] (canonWitness twoWit)).inputs twoRows ["a.o", "b.o", "d.o"]).toOption
      (some ["a.o", "d.o", "b.o"]))
  run_tac (expectEq (assocOf twoWit) (some [(0, 0), (1, 2), (2, 1)]))
  run_tac (expectEq (tags (run twoWit)) [])
  run_tac (expectEq (tags (run (twoWit (3 ||| SHF_LINK_ORDER)))) ["commonOrderUnknown"])
  run_tac (expectEq (tags (run { twoWit with inputs := [aObj, { bObj with secs := [nullSec, iText, { iData with flags := 0x83 }] }, sObj, dwObj] }))
      ["commonOrderUnknown"])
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
  trivial

/-- An active assignment to our name; an inactive `[!provide]` is no
assignment (the collector leaves it out). -/
theorem assigned : True := by
  run_tac (expectEq (tags (run { cWit with assigns := [{ addr := 0x500000, target := "x" }] })) ["commonAssigned"])
  run_tac (expectEq (tags (run { cWit with assigns := [{ addr := 0x500000, target := "q" }] })) [])
  trivial

/-- **A default common the image localises** (case 6): its only final
row local, as a version script's `local: x` makes it. The row is
selected, the allocation passes, and the model's `visProblems` refuses
it (`defaultLocalized`), not the allocation (`commonAllocation`). The
same row of a hidden common of ours is its admitted localisation. -/
theorem localised_default : True := by
  run_tac (expectEq (run (f := cFile { xSym with bind := 0 })) [.defaultLocalized "x"])
  run_tac (expectEq (tags (run (f := cFile { xSym with bind := 0 }) (units := [{ aUnit with hidden := ["x"] }]))) [])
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

/-- Our replayed request of 8 (`a8Rep`, and `a.o` as the input), beside
a foreign request of 16 in `b.o` that makes the allocation, its
`COMMON` row and the final row 16 bytes whatever our request is. -/
def a8Syms : List InputSym := [{ index := 1, name := "x", bind := 1, type := 1, vis := 0, place := .common 8 4 false, size := 8 }]
def a8Rep : UnitObj := { aRep with syms := a8Syms }
def b16 : InputSym := { bX with place := .common 16 4 false, bind := 1, size := 16 }
def rows16 : List MapRow := setAt cRows 4 { (cRows[4]!) with owner := "b.o", size := 16 }
def allocs16 : List CommonRow := [{ name := "x", size := 16, file := "b.o" }]
def w16 : InputWitness :=
  { cWit with inputs := [{ aObj with syms := a8Syms }, bObj b16, sObj], rows := rows16, allocs := allocs16 }
def run16 (ours : Nat) : List Problem :=
  run w16 (units := [aUnit ours]) (objs := [a8Rep]) (f := cFile { xSym with size := 16 })
    (R := cRaw { name := "x", value := 0x404000, size := 16, func := false, obj := true })

/-- `contributions` (case 18): the unit's request of 8, its replay's,
is accepted; a model with our request of 4 in place of the replay's 8
(the unit and its replay disagree), beside the foreign 16 that fixes
the final row, is refused by the contribution check alone
(`commonContribution`), the allocation, its rows and the final row
unchanged. -/
theorem contribution_refusal : True := by
  run_tac (expectEq (tags (run16 8)) [])
  run_tac (expectEq (tags (run16 4)) ["commonContribution"])
  trivial

/-- The final row: its `st_size`, its binding. -/
theorem row_refusals : True := by
  run_tac (expectEq (tags (run (f := cFile { xSym with size := 8 }))) ["commonRow"])
  run_tac (expectEq (tags (run (f := cFile { xSym with bind := 2 }))) ["commonRow"])
  trivial

/-- A foreign `g` in `.text` of ELF type `t`, beside the fixture. -/
def gFile (t : Nat) : Elf.File :=
  { cFile with symbols := cFile.symbols ++ [{ index := 3, name := "g", value := 0x401010, size := 4, bind := 1, type := t, shndx := 1 }] }

def gRaw (t : Nat) : RawImage :=
  { cRaw with symbols := cRaw.symbols ++
      [{ name := "g", value := 0x401010, size := 4, func := t == Elf.STT_FUNC, obj := Elf.objType t,
         notype := t == Elf.STT_NOTYPE }] }

/-- **A contract makes only an `STT_NOTYPE` label a function** (P2-2, as
the opaque builder, #1102): with the contract `g:0` and `g` in the
executable `.text`, an `STT_NOTYPE` or `STT_FUNC` `g` is accepted, and
one of type 13 (neither function, object nor untyped) is not made a
function (`foreignMissing`). -/
theorem contract_kind : True := by
  run_tac (expectEq (tags (run (f := gFile Elf.STT_NOTYPE) (R := gRaw Elf.STT_NOTYPE) (contracts := [{ name := "g", arity := 0 }]))) [])
  run_tac (expectEq (tags (run (f := gFile Elf.STT_FUNC) (R := gRaw Elf.STT_FUNC) (contracts := [{ name := "g", arity := 0 }]))) [])
  run_tac (expectEq (run (f := gFile 13) (R := gRaw 13) (contracts := [{ name := "g", arity := 0 }])) [.foreignMissing "g"])
  trivial

/-- A declaration-only unit `nm` of ours, and the noted `e.o` (no
sections of its own beyond an empty `.text`, no symbols) with its
replay. -/
def declUnit (nm : String) : CompiledUnit := { name := nm, pieces := [], defs := [] }
def eObj : InputObj := { occ := 3, name := "e.o", notes := ["rec-e"], secs := [nullSec, iText], syms := [] }
def eRep : UnitObj := { note := "rec-e", secs := eObj.secs, syms := eObj.syms }
def eRow : MapRow := { name := ".text", owner := "e.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt }
def eRows : List MapRow := cRows.take 3 ++ [eRow] ++ cRows.drop 3
def eWit : InputWitness :=
  { cWit with inputs := [aObj, bObj, sObj, eObj], rows := eRows, symRows := [{ row := 5, addr := 0x404000, text := "x" }] }

/-- **No selected input is associated twice** (P2-3): our common unit and
a declaration-only unit with `e.o`'s replay are accepted; two
declaration-only units given that one replay each find `e.o` once and
pass `UnitIdentity`, but are associated with one input, and refused
(`commonUnitInput`). -/
theorem assoc_injective : True := by
  run_tac (expectEq (tags (run eWit (units := [aUnit, declUnit "e"]) (objs := [aRep, eRep]))) [])
  run_tac (expectEq (run eWit (units := [aUnit, declUnit "d", declUnit "e"]) (objs := [aRep, eRep, eRep]))
      [.commonUnitInput "" "two units, or a unit and an evidence input, are associated with one selected input"])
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

/-- **A sized strong foreign winner passes the evidence** (case 2), its
model definition the witnessed row (`L.providerDef`), and is then
refused as an override of our common (`overrideProblems`, reported as
`commonProvider`, 4c-3's completeness limit); an unsized one is
refused with its own diagnostic (case 4); a function winning our object
common is refused (`commonProviderKind`); the image symbol away from
the placed row is refused (`commonProvider`) by the placement check,
before the override check, its message naming both addresses. -/
theorem regular_winner : True := by
  run_tac (expectEq (tags (run (strongWit) (f := strongFile) (R := strongRaw))) ["commonProvider"])
  run_tac (expectEq ((run (strongWit) (f := strongFile) (R := strongRaw)).map toString)
    ["common x: its regular provider: a foreign regular definition overrides a common of ours, which the check refuses (docs/COMPLETENESS.md)"])
  run_tac (expectEq (tags (run (strongWit 0) (f := strongFile 0) (R := strongRaw 0))) ["commonProviderUnsized"])
  run_tac (expectEq (tags (run (strongWit 4 2) (f := strongFile 4 2) (R := strongRaw))) ["commonProviderKind"])
  run_tac (expectEq ((run (strongWit) (f := cFile { xSym with value := 0x403004, shndx := 2 }) (R := strongRaw)).map toString)
      ["common x: its regular provider: the image symbol is at 0x403004, not at the placed 0x403000"])
  trivial

/-- **A final `STT_COMMON` row passes the evidence** (cases 18 and 21, P5;
a regular foreign winner is then refused as an override, `overrideProblems`):
`x`'s final row of type `STT_COMMON` is read as an object's, by #1102's
kind rule (`sameKind`), for the common allocation and for a regular
`STT_OBJECT` winner alike; the reader's row is the object `cRaw` gives,
as `Elf.objType` makes it. A final row of another kind, `STT_TLS` or
`STT_FUNC`, is still refused (`commonRow`). -/
theorem stt_common_row : True := by
  run_tac (expectEq (tags (run (f := cFile { xSym with type := 5 }))) [])
  run_tac (expectEq ((run (strongWit) (f := strongFile 4 5) (R := strongRaw)).map toString)
    ["common x: its regular provider: a foreign regular definition overrides a common of ours, which the check refuses (docs/COMPLETENESS.md)"])
  run_tac (expectEq (tags (run (f := cFile { xSym with type := 6 }))) ["commonRow"])
  run_tac (expectEq (tags (run (f := cFile { xSym with type := 2 }))) ["commonRow"])
  trivial

/-- **An untyped sized winner** (P2-1, probe P23): `b.o`'s strong `x`
without `.type` (`STT_NOTYPE`) in its `.data` preempts our common, and
GNU ld writes the final row `STT_OBJECT`: it passes the evidence
(`winnerOutType`), and is then refused as an override (`overrideProblems`). A
final `STT_NOTYPE` row there is not what GNU ld writes, and is refused
(`commonRow`). -/
theorem untyped_winner : True := by
  run_tac (expectEq ((run (strongWit 4 Elf.STT_NOTYPE) (f := strongFile 4 Elf.STT_OBJECT) (R := strongRaw)).map toString)
    ["common x: its regular provider: a foreign regular definition overrides a common of ours, which the check refuses (docs/COMPLETENESS.md)"])
  run_tac (expectEq (tags (run (strongWit 4 Elf.STT_NOTYPE) (f := strongFile 4 Elf.STT_NOTYPE) (R := strongRaw)))
      ["commonRow"])
  trivial

/-- **An untyped winner with a function contract** (`kindProblems`): the
untyped winner above, which passes the evidence, with a `--foreign` contract `x:0`, or a
prototype of ours `x:0`, is a function winning our object common
(`commonProviderKind`). -/
theorem untyped_function_winner : True := by
  run_tac (expectEq (tags (run (strongWit 4 Elf.STT_NOTYPE) (f := strongFile 4 Elf.STT_OBJECT) (R := strongRaw)
      (contracts := [{ name := "x", arity := 0 }]))) ["commonProviderKind"])
  run_tac (expectEq (tags (run (strongWit 4 Elf.STT_NOTYPE) (f := strongFile 4 Elf.STT_OBJECT) (R := strongRaw)
      (protos := [{ name := "x", arity := 0 }]))) ["commonProviderKind"])
  trivial

/-! ## The provider's row identity (case 2's hand-built pin) -/

/-- `b.o` with two rows of `x` at one section and offset, a weak of 4
bytes and a strong of 8, the strong first when `strongFirst` (raw
indices 1 and 2 in that order). -/
def pairObj (strongFirst : Bool) : InputObj :=
  let w : InputSym := { bX with size := 4 }
  let s : InputSym := { bX with bind := 1, size := 8 }
  { occ := 1, name := "b.o", notes := [], secs := [nullSec, iText, iData 8],
    syms := if strongFirst then [{ s with index := 1 }, { w with index := 2 }] else [{ w with index := 1 }, { s with index := 2 }] }

/-- `d.o`: a weak `x` of 4 bytes in its `.data`. -/
def pdObj : InputObj := { occ := 3, name := "d.o", notes := [], secs := [nullSec, iText, iData 4], syms := [bX] }

/-- The covering statement lists `b.o` before `d.o` (components 1 and
2), but `d.o`'s `.data` (at `dAddr`) is placed below `b.o`'s, at
`0x403008`: component order is not address order. -/
def pairRows (dAddr : Nat := 0x403000) : List MapRow :=
  cRows.take 3 ++ [{ name := ".text", owner := "d.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt },
   { name := ".data", owner := "b.o", out := some ".data", addr := 0x403008, size := 8, stmt := dataStmt },
   { name := ".data", owner := "d.o", out := some ".data", addr := dAddr, size := 4, stmt := dataStmt }]

def pairWit (strongFirst : Bool) (dAddr : Nat := 0x403000) : InputWitness :=
  { cWit with inputs := [aObj, pairObj strongFirst, sObj, pdObj], rows := pairRows dAddr, allocs := [], symRows := [] }
def pairFile : Elf.File := cFile { xSym with value := 0x403008, shndx := 2, size := 8 }
def pairRaw : RawImage := cRaw { name := "x", value := 0x403008, size := 8, func := false, obj := true }

/-- The model's winner of `x`: its `InputDefId`'s component and `nth`,
the raw index of the witness row it selects (`rowOfId`), its size; and
`Linked.owners` of the pieces at `0x403000` (`d.o`'s) and `0x403008`
(the winner's). -/
def pairView (strongFirst : Bool) : Option (Nat × Nat × Option Nat × Nat × Option (Option Nat) × Option (Option Nat)) :=
  match commonStage pairFile pairRaw [aUnit] [] envRetL [] (focusOf [aUnit] [aRep] (canonWitness (pairWit strongFirst))) [aRep] with
  | .ok (g, M) => (winningRow M.L.inputs "x").map fun (x, d) =>
    let ownerAt (a : Nat) := ((M.L.pieces.zip M.L.owners).find? (·.1.base == a)).map (·.2)
    (x.comp, x.nth, (rowOfId g.assoc g.rows x).map (·.sym.index), d.size, ownerAt 0x403000, ownerAt 0x403008)
  | .error _ => none

/-- **The winner is selected by its `InputDefId`, not its name**: in
both orders of `b.o`'s weak and strong rows the image passes the
evidence (and is then refused as an override, `overrideProblems`), and
the selected row is the strong one, its `nth` and raw index following
it, of 8 bytes, in component 1; the piece at `0x403008` is component
1's and the lower piece at `0x403000` component 2's. With `d.o`'s
section moved to overlap the winner's, the evidence extents overlap and
the refusal names both sections. -/
theorem provider_identity : True := by
  run_tac (expectEq (tags (run (pairWit false) (f := pairFile) (R := pairRaw))) ["commonProvider"])
  run_tac (expectEq (tags (run (pairWit true) (f := pairFile) (R := pairRaw))) ["commonProvider"])
  run_tac (expectEq (pairView false) (some (1, 1, some 2, 8, some (some 2), some (some 1))))
  run_tac (expectEq (pairView true) (some (1, 0, some 1, 8, some (some 2), some (some 1))))
  run_tac (expectEq (run (pairWit false 0x40300c) (f := pairFile) (R := pairRaw))
      [.commonInputSection "d.o" "x" "its section .data at 0x40300c overlaps b.o's section .data (of x) at 0x403008"])
  trivial

/-! ## Our own regular winner -/

/-- Our second unit `c`: a strong `int x = 0` in its `.data`, the label
`x` anchoring its 4-byte piece. -/
def cUnit : CompiledUnit :=
  { name := "c", pieces := [{ kind := .data, dirs := [⟨.label "x", 0⟩, ⟨.byteArray ⟨#[0, 0, 0, 0]⟩, 4⟩] }],
    defs := [{ name := "x", func := false, size := 4 }] }

def cX : InputSym := { bX with bind := 1 }
def cObj : InputObj := { occ := 1, name := "c.o", notes := ["rec-c"], secs := [nullSec, iText, iData], syms := [cX] }
def cRep : UnitObj := { note := "rec-c", secs := cObj.secs, syms := cObj.syms }

def ownRows : List MapRow := (cRows.take 4).map fun r => if r.owner == "b.o" then { r with owner := "c.o" } else r

/-- `a.o`'s request and `c.o`'s strong `x`, both ours: `c.o`'s row wins. -/
def ownWit (rows : List MapRow := ownRows) : InputWitness :=
  { cWit with inputs := [aObj, cObj, sObj], allocs := [], symRows := [], rows }

def runOwn (w : InputWitness := ownWit) (f : Elf.File := strongFile) : List Problem :=
  run w (units := [aUnit, cUnit]) (objs := [aRep, cRep]) (f := f) (R := strongRaw)

/-- **Our own regular winner** (case 10): accepted. A shifted kept map
row of its section (the ELF, the input table and the placed unit
unchanged, the row still unique and of the section's size) is refused
(`commonProvider`); a second map row of the section, and a row of
another size than `sh_size`, are refused (`commonInputSection`). The
final row's `st_size` alone changed is refused (`commonRow`). A binding
other than `STB_GLOBAL` cannot reach the final row here: `place` anchors
our strong label at an `STB_GLOBAL` row, so the image without one is
refused before the model (`anchorMissing`). -/
theorem own_winner : True := by
  run_tac (expectEq (tags runOwn) [])
  run_tac (expectEq (tags (runOwn (ownWit (setAt ownRows 3 { (ownRows[3]!) with addr := 0x403004 })))) ["commonProvider"])
  run_tac (expectEq (tags (runOwn (ownWit (ownRows ++ [{ (ownRows[3]!) with addr := 0x403008 }])))) ["commonInputSection"])
  run_tac (expectEq (tags (runOwn (ownWit (setAt ownRows 3 { (ownRows[3]!) with size := 8 })))) ["commonInputSection"])
  run_tac (expectEq (tags (runOwn (f := strongFile 8))) ["commonRow"])
  run_tac (expectEq (runOwn (f := cFile { xSym with value := 0x403000, shndx := 2, bind := 2 }))
      [.anchorMissing "c" "x"])
  trivial

/-! ## A split tail, and copies -/

def bigX : InputSym := { bX with place := .common 8 4 false, bind := 1, size := 8 }
def tailRows : List MapRow := setAt cRows 4 { (cRows[4]!) with owner := "b.o", size := 8 }
def tailWit : InputWitness :=
  { cWit with inputs := [aObj, bObj bigX, sObj], rows := tailRows, allocs := [{ name := "x", size := 8, file := "b.o" }] }
def tailFile (relocs : List Elf.Reloc := []) : Elf.File :=
  { cFile { xSym with size := 8 } with
    dynsyms := [{ index := 1, name := "y", value := 0, size := 4, bind := 1, type := 1, shndx := 0 }]
    dynRelocs := if relocs.isEmpty then [] else [{ copySec with relocs := relocs }] }
def tailRaw : RawImage := cRaw { name := "x", value := 0x404000, size := 8, func := false, obj := true }
def runTail (relocs : List Elf.Reloc := []) : List Problem := run tailWit (f := tailFile relocs) (R := tailRaw)

def tailModel : Option Linked :=
  match commonStage (tailFile) tailRaw [aUnit] [] envRetL [] (focusOf [aUnit] [aRep] (canonWitness tailWit)) [aRep] with
  | .ok (_, M) => some M.L
  | .error _ => none

/-- **A split tail** (case 11): `b.o`'s 8-byte request beside our 4-byte
one, the allocation our prefix and a foreign tail. A COPY of another
name, `y`, into the tail is refused (`commonCopy`); its control, a COPY
of `y` ending at the allocation's start, is accepted. The interval
predicate directly: a COPY starting before the allocation and extending
one byte into it is refused, so a test of `r_offset` alone fails it. -/
theorem copy_into_allocation : True := by
  run_tac (expectEq (tags runTail) [])
  run_tac (expectEq (tailModel.map fun L => (L.commonPieces.map fun p => (p.base, p.hi, p.foreign), L.commonTails))
      (some ([(0x404000, 0x404004, false), (0x404004, 0x404008, true)], [(0x404004, 0x404008)])))
  run_tac (expectEq (tags (runTail [{ copyReloc with offset := 0x404004 }])) ["commonCopy"])
  run_tac (expectEq (tags (runTail [{ copyReloc with offset := 0x403ffc }])) [])
  run_tac (expectEq (tags (runTail [{ copyReloc with offset := 0x403ffd }])) ["commonCopy"])
  trivial

/-! ## Split pieces (case 23) -/

def tableSec : InputSec := { iData with name := ".data.x" }
def b2Obj : InputObj :=
  { occ := 1, name := "b.o", notes := [], secs := [nullSec, iText, iData, tableSec],
    syms := [{ bX with place := .section 3 0 }] }
def tableRow : MapRow :=
  { name := ".data.x", owner := "b.o", out := some ".data", addr := 0x403004, size := 4, stmt := some (20, " *(.data .data.*)") }
def splitWit : InputWitness := { cWit with inputs := [aObj, b2Obj, sObj], rows := cRows ++ [tableRow] }
def tableSym : Elf.Symbol := { index := 3, name := "table", value := 0x403000, size := 8, bind := 1, type := 1, shndx := 2 }
def splitFile : Elf.File := { cF with symbols := cF.symbols ++ [tableSym] }
def splitRaw : RawImage :=
  { (cRaw) with symbols := (cRaw).symbols ++ [{ name := "table", value := 0x403000, size := 8, func := false, obj := true }] }
def tableIface (n : Nat) : Open.Iface := { extNames := [], objs := [("table", n, 1)], objAligns := [], vols := [] }

/-- **Split pieces** (case 23, section 5.2's admission limit): `b.o`'s
weak `x` in `.data.x`, after its `.data`, cuts an evidence piece out of
the foreign `.data`. A declare-only `table` of 8 bytes at `.data`'s
start then spans two foreign pieces and is refused (`declsFit`); its
recorded size of 8 with a declared extent of 4, in one piece, passes. -/
theorem split_pieces : True := by
  run_tac (expectEq (tags (run splitWit (f := splitFile) (R := splitRaw))) [])
  run_tac (expectEq (tags (run splitWit (f := splitFile) (R := splitRaw) (iface := some (tableIface 8)))) ["declsFit"])
  run_tac (expectEq (tags (run splitWit (f := splitFile) (R := splitRaw) (iface := some (tableIface 4)))) [])
  trivial

/-! ## Crossed foreign requests (case 14, structurally) -/

def bigSecs : List Elf.Section :=
  (cSecs.take 3) ++ [{ sec0 with index := 3, name := ".bss", type := 8, flags := 3, addr := 0x404000, size := 0x2000 }]
def crossFile : Elf.File := { cFile { xSym with size := 0x2000 } with sections := bigSecs }
def crossRaw0 : RawImage := cRaw { name := "x", value := 0x404000, size := 0x2000, func := false, obj := true }
def crossRaw : RawImage :=
  { crossRaw0 with
    sections := ((cRaw).sections.take 2) ++ [{ name := ".bss", addr := 0x404000, size := 0x2000, write := true, nobits := true }] }
def bWide : InputSym := { bX with place := .common 0x2000 4 false, bind := 1, size := 0x2000 }
def dObj : InputObj :=
  { occ := 3, name := "d.o", notes := [], secs := [nullSec, iText],
    syms := [{ bX with place := .common 4 0x2000 false, bind := 1, size := 4 }] }
def crossRows : List MapRow :=
  (cRows.take 3) ++ [{ name := ".text", owner := "d.o", out := some ".text", addr := 0x401020, size := 0, stmt := textStmt }] ++
    [cRows[3]!, { (cRows[4]!) with owner := "b.o", size := 0x2000 }]
def crossInputs : List InputObj := [aObj, bObj bWide, sObj, dObj]
def crossAllocs : List CommonRow := [{ name := "x", size := 0x2000, file := "b.o" }]
def crossSymRows : List SymRow := [{ row := 5, addr := 0x404000, text := "x" }]
def crossWit : InputWitness :=
  { cWit with inputs := crossInputs, rows := crossRows, allocs := crossAllocs, symRows := crossSymRows }
def crossModel : Option Linked :=
  match commonStage crossFile crossRaw [aUnit] [] envRetL [] (focusOf [aUnit] [aRep] (canonWitness crossWit)) [aRep] with
  | .ok (_, M) => some M.L
  | .error _ => none

/-- **Crossed foreign requests** (case 14, without the PIE): `(8192
bytes, alignment 4)` in `b.o` and `(4 bytes, alignment 8192)` in `d.o`,
beside ours: accepted, the allocation both maxima, and its alignment the
one obligation (a) passes to the PIE rules (`commonAligns`). The PIE
twin, refused by `biasAlign`, needs a PIE fixture; the rule itself is
`ElfTests.pie_bias_align_commons`'s. -/
theorem crossed_requests : True := by
  run_tac (expectEq (tags (run crossWit (f := crossFile) (R := crossRaw))) [])
  run_tac (expectEq (crossModel.map fun L => (L.resolution "x", commonAligns L (modelIndex L)))
      (some (some (.commonStorage 0x2000 0x2000), [("x", 0x2000)])))
  trivial

/-! ## The opaque path's `linkWith []` (section 5.1) -/

/-- A piece's placement and contents' layout: foreign, base, end, labels,
directive sizes. -/
def pieceShape (L : Linked) : List (Bool × Nat × Nat × List Label × List Nat) :=
  L.pieces.map fun p => (p.foreign, p.base, p.hi, p.labels, p.dirs.map (·.size))

/-- The opaque model of a file (`model`, `Link.link`) and the same
components linked by `linkWith []` (`modelWith … (lk := linkWith [])`):
both model stages empty, and `linkWith []`'s link with the same pieces
(`pieceShape`),
symbols and RELRO as `link`'s, and no common pieces. -/
def opaqueBoth (f : Elf.File) (R : RawImage) (units : List CompiledUnit) :
    Option (Bool × Bool × Bool × (Bool × Bool) × Bool) :=
  match model f R units [] envRetL, modelWith foreignPieces f R units [] envRetL (fun cs e => linkWith [] cs e) with
  | .ok (ps, L), .ok (ps', L') => some (ps.isEmpty && ps'.isEmpty, decide (pieceShape L' = pieceShape L),
      decide (L'.symbols = L.symbols), (decide (L'.relro = L.relro), L.relro.isEmpty), L'.commonPieces.isEmpty)
  | _, _ => none

/-- **On an accepted opaque model, `linkWith []` is `link`**
(`ImageOpaque.checkFile_nil_linkWith`, evaluated): with no `PT_GNU_RELRO`
(the two RELRO lists equal and both empty), and with a retained one (the
page `0x405000`, apart from our pieces; equal and nonempty). -/
theorem opaque_linkWith : True := by
  run_tac (expectEq (opaqueBoth (relroFile 0x405000 (hdr := false)) alignRaw [auxAligned])
      (some (true, true, true, (true, true), true)))
  run_tac (expectEq (opaqueBoth (relroFile 0x405000) alignRaw [auxAligned]) (some (true, true, true, (true, false), true)))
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

/-- An archive member for an unrelated helper, under another selector:
no unit's note, none of our names. -/
def hObj : InputObj :=
  { occ := 3, name := "libh.a(h.o)", notes := [], secs := [nullSec, iText],
    syms := [{ index := 1, name := "helper", bind := 1, type := 2, vis := 0, place := .section 1 0, size := 0 }] }

def hRow : MapRow :=
  { name := ".text", owner := "libh.a(h.o)", out := some ".text", addr := 0x401020, size := 0,
    stmt := some (12, " *(.text.unlikely .text.*_unlikely)") }

/-- The fixture with the helper last, its row last. -/
def hWit : InputWitness := { cWit with inputs := [aObj, bObj, sObj, hObj], rows := cRows ++ [hRow] }

/-- A map row's statement line moved by `d`, as a map with `d` more
lines above it prints it. -/
def shiftStmt (d : Nat) (r : MapRow) : MapRow := { r with stmt := r.stmt.map fun (n, t) => (n + d, t) }

/-- The helper first, every input renumbered (the relevant `a.o` and
`b.o` keep their relative order), the helper's row first, under a
selector printed above the others, so every other selector's line moves
down by 3 (the map rows of `hWit` keep their lines); the symbol row's
index follows the moved `COMMON` row. -/
def hWit' : InputWitness :=
  { cWit with
    inputs := [{ hObj with occ := 0 }, { sObj with occ := 1 }, { aObj with occ := 4 }, { bObj with occ := 6 }]
    rows := { hRow with stmt := some (8, " *(.text.unlikely .text.*_unlikely)") } :: cRows.map (shiftStmt 3)
    symRows := [{ row := 5, addr := 0x404000, text := "x" }] }

/-- **Settled item 16, evaluated** (`checkFileCommons_unassoc` proves it
in general): the helper moved, renumbered and interleaved, with its map
row elsewhere and every selector line after it moved, leaves the
focused witness and the verdict unchanged, accepted and refused alike.
The relevant rows' lines differ (`h3` holds only up to `renumberStmts`). -/
theorem unassoc_helper : True := by
  run_tac (expectEq (tags (run hWit)) [])
  run_tac (expectEq (tags (run hWit')) [])
  run_tac (expectEq (relevantRows [aRep] (Std.HashSet.ofList ["x"]) hWit ==
      relevantRows [aRep] (Std.HashSet.ofList ["x"]) hWit') false)
  run_tac (expectEq (focusOf [aUnit] [aRep] (canonWitness hWit) == focusOf [aUnit] [aRep] (canonWitness hWit'))
      true)
  run_tac (expectEq (tags (run { hWit' with assigns := [{ addr := 0, target := "x" }] }))
      (tags (run { hWit with assigns := [{ addr := 0, target := "x" }] })))
  run_tac (expectEq (tags (run { hWit' with assigns := [{ addr := 0, target := "x" }] })) ["commonAssigned"])
  trivial

/-! ## The entry on bytes -/

/-- `ElfTests.elf` with its `x` moved to `.bss` (`st_shndx` 3,
`st_value` `0x401208`): our common's allocation. -/
def bssElf : ByteArray :=
  ((ElfTests.elf {}).set! (0x2c8 + 6) 3 |>.set! (0x2c8 + 8) 0x08 |>.set! (0x2c8 + 9) 0x12 |>.set! (0x2c8 + 10) 0x40)

/-- The startup object of `bssElf`: `main`, its `.text`. -/
def mainObj : InputObj :=
  { occ := 2, name := "start.o", notes := [], secs := [nullSec, iText 4],
    syms := [{ index := 1, name := "main", bind := 1, type := 2, vis := 0, place := .section 1 0, size := 4 }] }

def bssRows : List MapRow :=
  [{ name := ".text", owner := "start.o", out := some ".text", addr := 0x400100, size := 4, stmt := textStmt },
   { name := ".text", owner := "a.o", out := some ".text", addr := 0x400104, size := 0, stmt := textStmt },
   { name := "COMMON", owner := "a.o", out := some ".bss", addr := 0x401208, size := 4, stmt := some (30, " *(COMMON)") }]

def bssWit (size : Nat := 4) : InputWitness :=
  { inputs := [aObj, mainObj], rows := bssRows, symRows := [{ row := 2, addr := 0x401208, text := "x" }],
    assigns := [], allocs := [{ name := "x", size, file := "a.o" }], loads := [], needed := [] }

/-- **`checkFileCommons` on bytes**: the entry itself, parse included, on
an executable with our common `x` in `.bss`, accepted, with its accepted
pair returned (`checkFileCommonsWith`); the common table's row of 8 in
place of 4 is refused (`commonAllocation`), and no pair is returned. -/
theorem entry_on_bytes : True := by
  run_tac (expectEq (tags (checkFileCommons bssElf "" [aUnit] [] "main" none none [] bssWit [aRep])) [])
  run_tac (expectEq (checkFileCommonsWith bssElf "" [aUnit] [] "main" none none [] bssWit [aRep]).2.isSome true)
  run_tac (expectEq (tags (checkFileCommons bssElf "" [aUnit] [] "main" none none [] (bssWit 8) [aRep])) ["commonAllocation"])
  run_tac (expectEq (checkFileCommonsWith bssElf "" [aUnit] [] "main" none none [] (bssWit 8) [aRep]).2.isSome false)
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

/-- A unit with `x` labelled at the start of `ElfTests.elf`'s `.data`,
a regular definition, or the same turned into `.common 4`. -/
def gateUnit (common : Bool) : CompiledUnit :=
  { name := "u", pieces := [{ kind := .data, dirs := [⟨.label "x", 0⟩, ⟨.byteArray ⟨#[1, 2, 3, 4]⟩, 4⟩] }],
    defs := [{ name := "x", func := false, size := 4, form := if common then .common 4 else .regular }] }

/-- `checkFile` on `ElfTests.elf`'s bytes, with the contract `main:k`
against our prototype `main:0`: its `arity` and `commonEntry` problems
(the others are the fixture's, the same in every run). -/
def gate (common : Bool) (k : Nat) : List String :=
  (checkFile (ElfTests.elf {}) "" [gateUnit common] [{ name := "main", arity := k }] "main" none none
    [{ name := "main", arity := 0 }]).filterMap fun p =>
    match p with | .arity .. => some "arity" | .commonEntry .. => some "commonEntry" | _ => none

/-- A labelled regular `x` of a passing unit turned into `.common 4`
gets `commonEntry`; with a conflicting `main:1` contract against our
prototype `main:0`, one `checkFile` call reports both `arity` and
`commonEntry` (`checkFile_arity`, `checkFile_commonEntry`). -/
theorem legacy_gate : True := by
  run_tac (expectEq (commonEntryProblems [aUnit]) [.commonEntry "a" "x"])
  run_tac (expectEq (commonEntryProblems [ImageUnits.aux]) [])
  run_tac (expectEq (gate false 0) [])
  run_tac (expectEq (gate false 1) ["arity"])
  run_tac (expectEq (gate true 0) ["commonEntry"])
  run_tac (expectEq (gate true 1) ["arity", "commonEntry"])
  trivial

/-! ## A foreign component's external names (`Component.extSyms`) -/

/-- `b.o` with two undefined references, `puts` (global) and `gw` (weak),
a local undefined row and a global definition beside its weak `x`. -/
def bExtObj : InputObj :=
  { bObj with syms := bObj.syms ++
    [{ index := 2, name := "puts", bind := 1, type := 0, vis := 0, place := .undef, size := 0 },
     { index := 3, name := "lu", bind := 0, type := 0, vis := 0, place := .undef, size := 0 },
     { index := 4, name := "gw", bind := 2, type := 0, vis := 0, place := .undef, size := 0 },
     { index := 5, name := "puts", bind := 1, type := 0, vis := 0, place := .undef, size := 0 },
     { index := 6, name := "gd", bind := 1, type := 1, vis := 0, place := .section 2 0, size := 0 }] }

def extWit : InputWitness := { cWit with inputs := [aObj, bExtObj, sObj] }

/-- The image of the fixture with a retained relocation of `.text` at the
foreign address `0x401001` naming the undefined global `ext`, and one
naming the local `loc`; one of `.data` at `0x403000`, `b.o`'s evidence
piece, naming `ev`; and one of an unallocated section naming `dbg`. -/
def extFile : Elf.File :=
  { cF with
    symbols := cF.symbols ++
      [{ index := 3, name := "ext", value := 0, size := 0, bind := 1, type := 0, shndx := 0 },
       { index := 4, name := "loc", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
       { index := 5, name := "ev", value := 0, size := 0, bind := 1, type := 0, shndx := 0 },
       { index := 6, name := "dbg", value := 0, size := 0, bind := 1, type := 0, shndx := 0 }]
    sections := cSecs ++ [{ sec0 with index := 4, name := ".debug_info", type := 1, size := 0x10 }]
    relocs :=
      [{ index := 5, name := ".rela.text", target := 1,
         relocs := [{ offset := 0x401001, type := 2, sym := 3, addend := -4 },
                    { offset := 0x401005, type := 2, sym := 4, addend := -4 },
                    { offset := 0x401009, type := 2, sym := 3, addend := -4 }] },
       { index := 6, name := ".rela.data", target := 2, relocs := [{ offset := 0x403000, type := 1, sym := 5, addend := 0 }] },
       { index := 7, name := ".rela.debug_info", target := 4, relocs := [{ offset := 0, type := 1, sym := 6, addend := 0 }] }] }

/-- The foreign components of the fixture's model, with their external names. -/
def extModel (w : InputWitness) (f : Elf.File := cFile) : Option (List (List Label) × List Label) :=
  match commonStage f cRaw [aUnit] [] envRetL [] (focusOf [aUnit] [aRep] (canonWitness w)) [aRep] with
  | .ok (_, M) => some (M.evs.map (·.extSyms), M.opq.extSyms)
  | .error _ => none

/-- **The external names are read from the inputs and the image**: `b.o`'s
evidence component lists its non-local undefined rows, each once (`puts`,
`gw`; not the local `lu`, not its definitions); the opaque component
lists the non-local names the retained relocations of allocated sections
name outside our pieces and the evidence pieces (`ext`, once; not the
local `loc`, not `ev`, at `b.o`'s piece, not the debug section's `dbg`).
The check still accepts. -/
theorem extSyms_read : True := by
  run_tac (expectEq (inputExtSyms bExtObj) ["puts", "gw"])
  run_tac (expectEq (tags (run extWit)) [])
  run_tac (expectEq (extModel extWit) (some ([["puts", "gw"]], [])))
  run_tac (expectEq (tags (run extWit (f := extFile))) [])
  run_tac (expectEq (extModel extWit extFile) (some ([["puts", "gw"]], ["ext"])))
  -- The legacy check's reader: our pieces' ranges and the component's own
  -- definitions are left out.
  run_tac (expectEq (imageExtSyms extFile #[] []) ["ext", "ev"])
  run_tac (expectEq (imageExtSyms extFile #[(0x401000, 0x401004)] []) ["ext", "ev"])
  run_tac (expectEq (imageExtSyms extFile #[(0x401000, 0x401010)] []) ["ev"])
  run_tac (expectEq (imageExtSyms extFile #[] ["ext"]) ["ev"])
  trivial

/-- A foreign component with no pieces, definitions or external names. -/
def extC : Component := { foreign := true, pieces := [], defs := [], relro := [] }

/-- **The external names are checked against the input**: a component of
`b.o` listing other names, fewer, or none is refused (`foreignExtSyms`),
and one listing exactly its input's is not. -/
theorem extSyms_checked : True := by
  run_tac (expectEq (extSymsProblems [(bExtObj, { extC with extSyms := ["puts", "gw"] })]) [])
  run_tac (expectEq (extSymsProblems [(bExtObj, { extC with extSyms := ["puts", "gw", "__libc"] })])
    [.foreignExtSyms "b.o" ["puts", "gw", "__libc"] ["puts", "gw"]])
  run_tac (expectEq (tags (extSymsProblems [(bExtObj, { extC with extSyms := ["puts"] }), (bExtObj, extC)]))
    ["foreignExtSyms", "foreignExtSyms"])
  run_tac (expectEq (extSymsProblems [(bObj, extC)]) [])
  trivial

end VerifiedCC.Target.ImageCommonsTests
