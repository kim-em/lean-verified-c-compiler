/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CommonEvidence
import VerifiedCC.Target.ImageCommons

/-! Unit tests for `Driver.CommonEvidence` (docs/design/COMMON-EVIDENCE.md,
sections 3.1 and 3.3), checked at build time: the input reader on
hand-built relocatable objects, the map parser on GNU ld 2.41's own maps
(tests/link-image/commons/maps, see its README) and on small hand-written
snippets, and the witness collection on hand-built inputs and archives. -/

open Driver.CommonEvidence
open VerifiedCC.Target
open VerifiedCC.Target.CommonEvidence

namespace CommonEvidenceTests

open Lean Elab Tactic in
/-- Fails the tactic block unless `a == b`, showing both. -/
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-! ## Hand-built relocatable objects -/

/-- The little-endian `n`-byte word `v`. -/
def leBytes (v n : Nat) : Array UInt8 := (Array.range n).map fun i => ((v / 256 ^ i) % 256).toUInt8

/-- A section of a hand-built object: zero bytes of `size` unless `data`
is given (none in the file for `SHT_NOBITS`). -/
structure TSec where
  name : String
  type : Nat := 1
  flags : Nat := 0
  size : Nat := 0
  align : Nat := 1
  data : Option ByteArray := none

/-- A symbol of a hand-built object (`st_info`, `st_other`, `st_shndx`). -/
structure TSym where
  name : String
  info : Nat
  other : Nat := 0
  shndx : Nat
  value : Nat := 0
  size : Nat := 0

/-- An x86-64 ELF object of type `etype` (machine `machine`) with the
sections `secs` after the null one, then `.shstrtab`, `.strtab` and
`.symtab` (the null symbol, then `syms`). -/
def relObj (secs : List TSec) (syms : List TSym) (etype : Nat := 1) (machine : Nat := 62) : ByteArray := Id.run do
  let names := secs.map (·.name) ++ [".shstrtab", ".strtab", ".symtab"]
  let mut shstr : Array UInt8 := #[0]
  let mut nameOff : Array Nat := #[]
  for n in names do
    nameOff := nameOff.push shstr.size; shstr := shstr ++ n.toUTF8.data ++ #[0]
  let mut str : Array UInt8 := #[0]
  let mut symOff : Array Nat := #[]
  for s in syms do
    symOff := symOff.push str.size; str := str ++ s.name.toUTF8.data ++ #[0]
  let mut body : Array UInt8 := Array.replicate 64 0
  let mut offs : Array Nat := #[]
  for s in secs do
    offs := offs.push body.size
    if s.type != 8 then body := body ++ (s.data.map (·.data)).getD (Array.replicate s.size 0)
  let shstrOff := body.size
  body := body ++ shstr
  let strOff := body.size
  body := body ++ str
  while body.size % 8 != 0 do body := body.push 0
  let symtabOff := body.size
  body := body ++ Array.replicate 24 0
  for (s, k) in syms.zip symOff.toList do
    body := body ++ leBytes k 4 ++ #[s.info.toUInt8, s.other.toUInt8] ++ leBytes s.shndx 2 ++ leBytes s.value 8 ++ leBytes s.size 8
  while body.size % 8 != 0 do body := body.push 0
  let shoff := body.size
  let hdr (nm ty fl off sz link info al ent : Nat) : Array UInt8 :=
    leBytes nm 4 ++ leBytes ty 4 ++ leBytes fl 8 ++ leBytes 0 8 ++ leBytes off 8 ++ leBytes sz 8 ++
      leBytes link 4 ++ leBytes info 4 ++ leBytes al 8 ++ leBytes ent 8
  body := body ++ Array.replicate 64 0
  for (s, i) in secs.zipIdx do
    body := body ++ hdr nameOff[i]! s.type s.flags offs[i]! ((s.data.map (·.size)).getD s.size) 0 0 s.align 0
  let k := secs.length
  body := body ++ hdr nameOff[k]! 3 0 shstrOff shstr.size 0 0 1 0
  body := body ++ hdr nameOff[k + 1]! 3 0 strOff str.size 0 0 1 0
  body := body ++ hdr nameOff[k + 2]! 2 0 symtabOff (24 * (syms.length + 1)) (k + 2) 1 8 24
  let ident : Array UInt8 := #[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ Array.replicate 9 0
  let eh := ident ++ leBytes etype 2 ++ leBytes machine 2 ++ leBytes 1 4 ++ leBytes 0 8 ++ leBytes 0 8 ++
    leBytes shoff 8 ++ leBytes 0 4 ++ leBytes 64 2 ++ leBytes 0 2 ++ leBytes 0 2 ++ leBytes 64 2 ++
    leBytes (k + 4) 2 ++ leBytes (k + 1) 2
  for i in [0:64] do body := body.set! i eh[i]!
  return ⟨body⟩

/-- A lean-cc unit note (`UnitRecord.noteType`, owner `VCC`) carrying `d`. -/
def noteBytes (d : String) : ByteArray :=
  let b := d.toUTF8
  let pad := (4 - b.size % 4) % 4
  ⟨leBytes 4 4 ++ leBytes b.size 4 ++ leBytes 1 4 ++ #[86, 67, 67, 0] ++ b.data ++ Array.replicate pad 0⟩

/-- An object with every kind of row `readRelObj` reads: a file and a
section row (left out), a local object, a common and a large common, an
undefined reference, a weak function, an absolute and a hidden row. -/
def sampleObj : ByteArray :=
  relObj [{ name := ".text", flags := 6, size := 8, align := 16 },
          { name := ".data", flags := 3, size := 4, align := 4 },
          { name := ".bss", type := 8, flags := 3, size := 16, align := 32 }]
    [{ name := "a.c", info := 4, shndx := 0xfff1 },
     { name := "", info := 3, shndx := 1 },
     { name := "s", info := 1, shndx := 2, size := 4 },
     { name := "x", info := 0x11, shndx := 0xfff2, value := 4, size := 4 },
     { name := "y", info := 0x11, shndx := 0xff02, value := 16, size := 64 },
     { name := "z", info := 0x10, shndx := 0 },
     { name := "f", info := 0x22, shndx := 1, value := 2, size := 3 },
     { name := "a", info := 0x10, shndx := 0xfff1, value := 0x500000 },
     { name := "h", info := 0x11, other := 2, shndx := 3, size := 8 }]

theorem readRelObj_rows : True := by
  run_tac (expectEq ((readRelObj sampleObj).toOption.map (·.1))
    (some [{ name := "", type := 0, flags := 0, size := 0, align := 0 },
           { name := ".text", type := 1, flags := 6, size := 8, align := 16 },
           { name := ".data", type := 1, flags := 3, size := 4, align := 4 },
           { name := ".bss", type := 8, flags := 3, size := 16, align := 32 },
           { name := ".shstrtab", type := 3, flags := 0, size := 44, align := 1 },
           { name := ".strtab", type := 3, flags := 0, size := 20, align := 1 },
           { name := ".symtab", type := 2, flags := 0, size := 240, align := 8 }]))
  -- Rows 1 and 2 (`STT_FILE`, `STT_SECTION`) are left out; the others
  -- keep their raw index.
  run_tac (expectEq ((readRelObj sampleObj).toOption.map (·.2))
    (some [{ index := 3, name := "s", bind := 0, type := 1, vis := 0, place := .section 2 0, size := 4 },
           { index := 4, name := "x", bind := 1, type := 1, vis := 0, place := .common 4 4 false, size := 4 },
           { index := 5, name := "y", bind := 1, type := 1, vis := 0, place := .common 64 16 true, size := 64 },
           { index := 6, name := "z", bind := 1, type := 0, vis := 0, place := .undef, size := 0 },
           { index := 7, name := "f", bind := 2, type := 2, vis := 0, place := .section 1 2, size := 3 },
           { index := 8, name := "a", bind := 1, type := 0, vis := 0, place := .other 0xfff1 0x500000, size := 0 },
           { index := 9, name := "h", bind := 1, type := 1, vis := 2, place := .section 3 0, size := 8 }]))
  trivial

/-- An object with an undefined global `z` (twice), a local undefined
row `lu`, a weak undefined `w` and a global function `f`. -/
def extObj : ByteArray :=
  relObj [{ name := ".text", flags := 6, size := 8, align := 16 }]
    [{ name := "a.c", info := 4, shndx := 0xfff1 },
     { name := "z", info := 0x10, shndx := 0 },
     { name := "lu", info := 0x00, shndx := 0 },
     { name := "f", info := 0x12, shndx := 1, size := 8 },
     { name := "w", info := 0x20, shndx := 0 },
     { name := "z", info := 0x10, shndx := 0 }]

/-- **A foreign input's external names, from its bytes**
(`ImageCommons.inputExtSyms` of `inputOf`, the collector's reader): its
non-local undefined rows, each once, in table order; not its
definitions (`f`, the commons `x` and `y`, the absolute `a`), not a
local row (`s`, `lu`). -/
theorem inputExtSyms_read : True := by
  run_tac (expectEq ((inputOf 0 "s.o" sampleObj).toOption.map ImageCommons.inputExtSyms) (some ["z"]))
  run_tac (expectEq ((inputOf 0 "e.o" extObj).toOption.map ImageCommons.inputExtSyms) (some ["z", "w"]))
  trivial

/-- The error of `readRelObj b`, or `""`. -/
def relErr (b : ByteArray) : String :=
  match readRelObj b with | .error e => e | .ok _ => ""

theorem readRelObj_refusals : True := by
  run_tac expectEq (relErr (relObj [] [] (etype := 2))) "not a relocatable object (e_type ET_REL)"
  run_tac expectEq (relErr (relObj [] [] (etype := 3))) "not a relocatable object (e_type ET_REL)"
  run_tac expectEq (relErr (relObj [] [] (machine := 3))) "not an x86-64 ELF file (ELFCLASS64, little-endian, EM_X86_64)"
  run_tac expectEq (relErr (ByteArray.mk #[0x7f, 0x45])) "not an x86-64 ELF file (ELFCLASS64, little-endian, EM_X86_64)"
  run_tac expectEq (relErr (relObj [] [{ name := "q", info := 0x11, shndx := 9 }])) "symbol 1: section index 9 names no section (of 4)"
  trivial

/-! ## GNU ld's maps -/

/-- The records of the saved map `name` (tests/link-image/commons/maps). -/
def mapOf (name : String) : IO (Except String LinkMapRecords) := do
  return parseLinkMap (← IO.FS.readFile s!"tests/link-image/commons/maps/{name}.map")

/-- P1 (common beats weak): `x` is in ours.o's `COMMON` row in `.bss`,
the common table names ours.o, and the symbol row `x` belongs to that
row; the weak's `.data` row is there too. -/
def p1Facts : IO (Option (List CommonRow × Option MapRow × Bool × Bool)) := do
  let .ok r ← mapOf "p1-o1" | return none
  let xRow := (r.symRows.find? (·.text == "x")).bind fun s => r.rows[s.row]?
  let weakData := r.rows.any fun w => w.name == ".data" && w.owner == "weak.o" && w.out == some ".data" && w.size == 4
  return some (r.allocs, xRow, weakData, r.discardList)

theorem map_p1 : True := by
  run_tac do
    expectEq (← p1Facts)
      (some ([{ name := "x", size := 4, file := "ours.o" }],
        some { name := "COMMON", owner := "ours.o", out := some ".bss", addr := 0x402004, size := 4,
               stmt := some (244, " *(COMMON)") }, true, true))
  trivial

/-- The `--cref` map of the same link parses to the same records (its
*Cross Reference Table* is not read). -/
def crefSame : IO Bool := do
  let (.ok a, .ok b) := (← mapOf "p1-o1", ← mapOf "p1-cref") | return false
  return a == b

theorem map_cref : True := by
  run_tac do expectEq (← crefSame) true
  trivial

/-- P13 (`--gc-sections`): ours.o's `COMMON` row is discarded, with no
output section and no statement, under the *Discarded input sections*
heading. -/
def g1Facts : IO (Option (Bool × Bool)) := do
  let .ok r ← mapOf "p2-g1" | return none
  return some (r.rows.contains { name := "COMMON", owner := "ours.o", out := none, addr := 0, size := 4, stmt := none },
    r.discardList)

theorem map_g1 : True := by
  run_tac do expectEq (← g1Facts) (some (true, true))
  trivial

/-- P19: the `.text` rows of s2.o, b.o and la.a(m.o), in that order,
under one statement (the default script's `*(.text .stub …)`); the
archive table's entry and the `LOAD` rows. -/
def p19Facts : IO (Option (List String × List (Option (Nat × String)) × List ArchiveEntry × List String)) := do
  let .ok r ← mapOf "p5-q" | return none
  let ts := r.rows.filter fun w => w.name == ".text" && w.out == some ".text"
  return some (ts.map (·.owner), (ts.map (·.stmt)).eraseDups, r.archive, r.loads)

theorem map_p19_order : True := by
  run_tac do
    expectEq (← p19Facts)
      (some (["s2.o", "b.o", "la.a(m.o)"], [some (114, " *(.text .stub .text.* .gnu.linkonce.t.*)")],
        [{ member := "la.a(m.o)", reason := "b.o (h)" }], ["s2.o", "la.a", "b.o", "la.a"]))
  trivial

/-- P21: the statement of the `.text` rows of a.o and b.o, unsorted
(u.map) and under `--sort-section=alignment` (v.map): whether it
mentions `SORT`, and the owners in map order. -/
def p21Facts (name : String) : IO (Option (List Bool × List String)) := do
  let .ok r ← mapOf name | return none
  let ts := r.rows.filter fun w => w.name == ".text" && w.out == some ".text"
  return some ((ts.map fun w => (w.stmt.map (·.2.contains "SORT_BY_ALIGNMENT")).getD false).eraseDups, ts.map (·.owner))

theorem map_p21_sorted : True := by
  run_tac do expectEq (← p21Facts "p6-u") (some ([false], ["a.o", "b.o"]))
  run_tac do expectEq (← p21Facts "p6-v") (some ([true], ["b.o", "a.o"]))
  trivial

/-- The archive tables of P17 (a thin member spelled as its path) and P8
(`--whole-archive`). -/
def archiveTables : IO (List (Option (List ArchiveEntry))) := do
  return [(← mapOf "p2-th").toOption.map (·.archive), (← mapOf "p3-a3").toOption.map (·.archive)]

theorem map_archive_tables : True := by
  run_tac do
    expectEq (← archiveTables)
      [some [{ member := "fx.o", reason := "sf.o (f)" }], some [{ member := "lib2.a(m2.o)", reason := "(--whole-archive)" }]]
  trivial

/-- The hosted maps (non-PIE and PIE): they parse, `libgcc_s` is under
`LOAD` (twice, as its linker script and its library), and the CRT's
`.eh_frame` rows, among which are `(size before relaxing)` lines, are
all read (four of them). -/
def hostedFacts (name : String) : IO (Option (Nat × Nat)) := do
  let .ok r ← mapOf name | return none
  return some ((r.loads.filter (·.endsWith "libgcc_s.so")).length,
    (r.rows.filter fun w => w.name == ".eh_frame" && w.out == some ".eh_frame").length)

theorem map_hosted : True := by
  run_tac do expectEq (← hostedFacts "p3-c1") (some (2, 4))
  run_tac do expectEq (← hostedFacts "p3-c2") (some (2, 4))
  trivial

/-! ## Hand-written snippets -/

/-- `s` padded with spaces to `n` bytes. -/
def padTo (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.utf8ByteSize) ' ')

/-- `s` right-aligned in `n` bytes. -/
def padLeft (s : String) (n : Nat) : String := String.ofList (List.replicate (n - s.utf8ByteSize) ' ') ++ s

/-- An address as GNU ld prints it: `0x` and 16 hexadecimal digits. -/
def addr16 (v : Nat) : String :=
  let h := String.ofList (Nat.toDigits 16 v)
  "0x" ++ String.ofList (List.replicate (16 - h.length) '0') ++ h

/-- An input-section row of the memory map. -/
def rowLine (name : String) (a s : Nat) (owner : String) : String :=
  padTo (" " ++ name) 16 ++ addr16 a ++ padLeft ("0x" ++ String.ofList (Nat.toDigits 16 s)) 11 ++ " " ++ owner

/-- A symbol or assignment line: the address column `tok` at column 16
and `text` at column 50. -/
def symLine (tok text : String) : String := padTo "" 16 ++ padTo tok 34 ++ text

/-- An output section's header with its address and size. -/
def outLine (name : String) (a s : Nat) : String :=
  padTo name 16 ++ addr16 a ++ padLeft ("0x" ++ String.ofList (Nat.toDigits 16 s)) 11

/-- A memory map of the lines `ls`. -/
def memMap (ls : List String) : String :=
  "\n".intercalate (["Linker script and memory map", "", "LOAD a.o", "LOAD b.o"] ++ ls) ++ "\n"

/-- `[!provide]` is no assignment, a bracketed final value is an active
one, the location counter has no target, and an active `PROVIDE` is an
assignment; the symbol row `_start` belongs to a.o's `.text`. -/
def assignSnippet : String := memMap
  [symLine "[!provide]" "PROVIDE (x = 0x500000)",
   symLine "[0x0000000000401000]" "x = (x + 0x0)",
   symLine (addr16 0x400000) ". = 0x400000",
   "",
   outLine ".text" 0x401000 4,
   " *(.text)",
   rowLine ".text" 0x401000 4 "a.o",
   symLine (addr16 0x401000) "_start",
   symLine (addr16 0x401004) "PROVIDE (q = .)",
   symLine (addr16 0x401004) "HIDDEN (r = .)",
   symLine (addr16 0x401004) "PROVIDE_HIDDEN (t += 0x1)"]

theorem map_assignments : True := by
  run_tac (expectEq ((parseLinkMap assignSnippet).toOption.map (·.assigns))
    (some [{ addr := 0x401000, target := "x" }, { addr := 0x401004, target := "q" },
           { addr := 0x401004, target := "r" }, { addr := 0x401004, target := "t" }]))
  run_tac (expectEq ((parseLinkMap assignSnippet).toOption.map (·.symRows))
    (some [{ row := 0, addr := 0x401000, text := "_start" }]))
  trivial

/-- Adjacent selectors are two statements, even with their rows running
on; one selector naming both sections is one. -/
def selectorStmts (sel : List String) : Option (List (Option (Nat × String))) :=
  let rs := [rowLine ".text.a" 0x401000 1 "a.o", rowLine ".text.b" 0x401001 1 "b.o"]
  let ls := match sel with
    | [s] => [outLine ".text" 0x401000 2, s] ++ rs
    | ss => [outLine ".text" 0x401000 2] ++ (ss.zip rs).flatMap fun (s, r) => [s, r]
  (parseLinkMap (memMap ls)).toOption.map (·.rows.map (·.stmt))

theorem map_adjacent_selectors : True := by
  run_tac expectEq (selectorStmts [" *(.text.a)", " *(.text.b)"]) (some [some (5, " *(.text.a)"), some (7, " *(.text.b)")])
  run_tac expectEq (selectorStmts [" *(.text.a .text.b)"]) (some [some (5, " *(.text.a .text.b)"), some (5, " *(.text.a .text.b)")])
  trivial

/-- A common table with a long name (alone on its line) and a short one. -/
def commonSnippet : String :=
  "\nAllocating common symbols\nCommon symbol       size              file\n\n" ++
  "a_very_long_common_name_x\n                    0x10              b.o\n" ++
  "y                   0x8               lib.a(m.o)\n\n"

/-- An archive table with a wrapped entry (the spelling reaches column
29) and a `--whole-archive` one. -/
def archiveSnippet : String :=
  "Archive member included to satisfy reference by file (symbol)\n\n" ++
  "libverylongarchivename.a(member.o)\n                              main.o (helper)\n" ++
  "lib.a(m.o)                    (--whole-archive)\n\n"

theorem map_tables : True := by
  run_tac (expectEq ((parseLinkMap commonSnippet).toOption.map (·.allocs))
    (some [{ name := "a_very_long_common_name_x", size := 16, file := "b.o" }, { name := "y", size := 8, file := "lib.a(m.o)" }]))
  run_tac (expectEq ((parseLinkMap archiveSnippet).toOption.map (·.archive))
    (some [{ member := "libverylongarchivename.a(member.o)", reason := "main.o (helper)" },
           { member := "lib.a(m.o)", reason := "(--whole-archive)" }]))
  trivial

/-- The error of `parseLinkMap t`, or `""`. -/
def mapErr (t : String) : String :=
  match parseLinkMap t with | .error e => e | .ok _ => ""

theorem map_refusals : True := by
  -- A line of the memory map that fits no record, named.
  run_tac (expectEq (mapErr (memMap [outLine ".text" 0x401000 4, "   weird line"]))
    "line 6 of the map, '   weird line', fits none of the memory map's records")
  -- A selector outside any output section.
  run_tac (expectEq (mapErr (memMap [" *(.text)"]))
    "line 5 of the map, ' *(.text)', is a selector outside any output section")
  -- A symbol row with no input-section row above it in its output section.
  run_tac (expectEq (mapErr (memMap [outLine ".text" 0x401000 4, symLine (addr16 0x401000) "_start"]))
    "line 6 of the map, '                0x0000000000401000                _start', is a symbol row with no input-section row above it in its output section")
  -- A bracketed value that is not an assignment.
  run_tac (expectEq (mapErr (memMap [outLine ".text" 0x401000 4, rowLine ".text" 0x401000 4 "a.o", symLine "[0x0000000000401000]" "_start"]))
    "line 7 of the map, '                [0x0000000000401000]              _start', is a bracketed value that is not an assignment")
  -- An archive-table entry without a reason, a common-table row out of its columns.
  run_tac (expectEq (mapErr "Archive member included to satisfy reference by file (symbol)\n\nlib.a(m.o)\n")
    "line 3 of the map, 'lib.a(m.o)', is no entry of the archive table (a member from column 0, the reason at column 30)")
  run_tac (expectEq (mapErr "Allocating common symbols\nx  0x4  a.o\n")
    "line 2 of the map, 'x  0x4  a.o', is no row of the common table (a name, its size at column 20 and its file at column 38)")
  -- Text before any heading.
  run_tac expectEq (mapErr "hello\n") "line 1 of the map, 'hello', comes before any of GNU ld's map headings"
  -- A discarded row out of GNU ld's columns.
  run_tac (expectEq (mapErr "Discarded input sections\n\n .text          0x0000000000000000 0x0 a.o\n")
    "line 3 of the map, ' .text          0x0000000000000000 0x0 a.o', cannot be read with confidence (an input-section row out of GNU ld's columns)")
  trivial

/-! ## The witness -/

/-- An image with no sections but the dynamic string and symbol tables
and the dynamic entries `dyn` over the string table `strs`. -/
def imageWith (strs : String) (dyn : List (Nat × Nat)) : Elf.File :=
  let b := strs.toUTF8
  { bytes := b, header := { type := 2, entry := 0, phoff := 0, shoff := 0, phnum := 0, shnum := 0, shstrndx := 0 },
    segments := [],
    sections := [{ index := 0, name := ".dynstr", type := 3, flags := 2, addr := 0, offset := 0, size := b.size,
                   link := 0, info := 0, entsize := 0 },
                 { index := 1, name := ".dynsym", type := 11, flags := 2, addr := 0, offset := 0, size := 0,
                   link := 0, info := 0, entsize := 24 }],
    symbols := [], hasSymtab := false, relocs := [], dynamic := dyn }

/-- An image with no dynamic section. -/
def staticImage : Elf.File := imageWith "" []

theorem imageNeeded_names : True := by
  run_tac (expectEq (imageNeeded (imageWith "\x00libx.so\x00libc.so.6\x00" [(1, 1), (12, 0), (1, 9)])).toOption
    (some ["libx.so", "libc.so.6"]))
  run_tac expectEq (imageNeeded staticImage).toOption (some [])
  run_tac expectEq (imageNeeded (imageWith "\x00libx.so" [(1, 1)])).toOption none
  trivial

/-- The map of a link of `loads` with the archive table `members` (each
with a reason). -/
def witnessMap (members loads : List String) (asNeeded : List String := []) : String :=
  let entry (m : String) := padTo m 30 ++ "a.o (h)"
  (if members.isEmpty then "" else
    "Archive member included to satisfy reference by file (symbol)\n\n" ++ "\n".intercalate (members.map entry) ++ "\n\n") ++
  (if asNeeded.isEmpty then "" else
    "As-needed library included to satisfy reference by file (symbol)\n\n" ++ "\n".intercalate (asNeeded.map entry) ++ "\n\n") ++
  "Linker script and memory map\n\n" ++ "\n".intercalate (loads.map ("LOAD " ++ ·)) ++ "\n"

/-- The inputs of a scratch directory: a.o (with a unit note and our
common `x`), b.o, m.o in the regular archive lib.a, t.o in the thin
archive thin.a, u.o (gone) in the thin archive thin2.a, a shared object x.so (an ELF header only), shared objects
l1/libc.so.6, l2/libc.so.6, l1/lib.a(m.o), l2/libz.so.1, l2/t.o,
libq.so, l1/libq.so, l2/libq.so, l2/b.o, l2/libw.so, l2/libp.so), l2/inner.a(m.o) and l2/u.o (likewise), an
ELF64 shared object for EM_386 libw.so (likewise), a text file libz.so.1, an object
l1/r.o, an executable e (an ELF header only), and a linker
script s.ld. -/
def writeInputs (d : String) : IO Unit := do
  let obj (n : String) := relObj [{ name := ".text", flags := 6, size := 1 }] [{ name := n, info := 0x12, shndx := 1 }]
  IO.FS.writeBinFile (d ++ "/a.o") (relObj [{ name := ".text", flags := 6, size := 1 },
      { name := ".note.vcc.unit", type := 7, data := some (noteBytes "rec-a") }]
    [{ name := "x", info := 0x11, shndx := 0xfff2, value := 4, size := 4 }])
  IO.FS.writeBinFile (d ++ "/b.o") (obj "g")
  IO.FS.writeBinFile (d ++ "/m.o") (obj "h")
  IO.FS.writeBinFile (d ++ "/t.o") (obj "k")
  let elfOfType (t : Nat) : ByteArray := (relObj [] [] (etype := t)).extract 0 64
  IO.FS.writeBinFile (d ++ "/x.so") (elfOfType 3)
  for sub in ["l1", "l2"] do
    IO.FS.createDir (d ++ "/" ++ sub)
    IO.FS.writeBinFile (d ++ "/" ++ sub ++ "/libc.so.6") (elfOfType 3)
  IO.FS.writeBinFile (d ++ "/l1/lib.a(m.o)") (elfOfType 3)
  IO.FS.writeBinFile (d ++ "/l2/libz.so.1") (elfOfType 3)
  IO.FS.writeBinFile (d ++ "/l2/t.o") (elfOfType 3)
  IO.FS.writeFile (d ++ "/libz.so.1") "not ELF\n"
  for f in ["libq.so", "l1/libq.so", "l2/libq.so", "l2/b.o", "l2/libw.so", "l2/inner.a(m.o)", "l2/libp.so)"] do
    IO.FS.writeBinFile (d ++ "/" ++ f) (elfOfType 3)
  IO.FS.writeBinFile (d ++ "/libw.so") ((relObj [] [] (etype := 3) (machine := 3)).extract 0 64)
  IO.FS.writeBinFile (d ++ "/l1/r.o") (obj "r")
  IO.FS.writeBinFile (d ++ "/e") (elfOfType 2)
  IO.FS.writeFile (d ++ "/s.ld") "INPUT(b.o)\n"
  IO.FS.writeBinFile (d ++ "/u.o") (obj "u")
  IO.FS.writeBinFile (d ++ "/l2/u.o") (elfOfType 3)
  for (args : Array String) in [#["rcS", "lib.a", "m.o"], #["rcST", "thin.a", "t.o"], #["rcST", "thin2.a", "u.o"]] do
    let r ← IO.Process.output { cmd := "ar", args, cwd := d }
    if r.exitCode != 0 then throw (IO.userError s!"ar: {r.stderr}")
  IO.FS.removeFile (d ++ "/m.o")
  IO.FS.removeFile (d ++ "/u.o")

/-- The inputs a collection selects (name, occurrence, notes, row names),
or its error, for each case over one scratch directory: the accepted
link (a member of a regular and of a thin archive, a shared object and a
script under `LOAD`, a.o twice), then a member of no loaded archive, a
thin member also given directly, an unreadable `LOAD`, an executable
under `LOAD`, and an archive member under the as-needed table; then the
as-needed table's entries: a bare SONAME that is the file name of one
`LOAD` shared object (named by four rows, relative, with `.` and `..`
components and absolute) beside a path to a shared object (accepted), a
bare SONAME whose own path is a text file, a shared object for another
machine or (with no thin archive loaded) a relocatable object, and that
is the file name of one `LOAD` shared object (accepted), a bare name whose own path is a shared object beside
two `LOAD` shared objects of that file name (accepted), a bare name
ending in `)` but not of the form `A(M)` that is the file name of one
`LOAD` shared object (accepted), a bare name
matching no `LOAD` shared object, one matching two, a readable
relocatable object matching none, one matching only a `LOAD` relocatable
object, a SONAME that is not its `LOAD` row's file name,
an unreadable path with a `/`, a bare name matching one `LOAD` shared
object that also reads as a regular archive's member, and one that
also reads as a thin archive's member, a nested member's spelling
`inner.a(m.o)` that is the file name of one `LOAD` shared object, and a
member of a loaded thin archive whose file is gone, u.o, that is the
file name of one `LOAD` shared object; and an accepted entry followed by
an archive member. -/
def collectCases : IO (List (Option (List (String × Nat × List String × List String) × List String × List String) × String)) := do
  let d := (← IO.FS.createTempDir).toString
  try
    writeInputs d
    let img := imageWith "\x00libx.so\x00" [(1, 1)]
    let run (members loads : List String) (asNeeded : List String := []) := do
      match ← collectWitness (witnessMap members loads asNeeded) (some d) img with
      | .ok w => pure (some (w.inputs.map (fun o => (o.name, o.occ, o.notes, o.syms.map (·.name))), w.loads, w.needed), "")
      | .error e => pure (none, match e with | .map m => "map: " ++ m | .input m => "input: " ++ m)
    let ok ← run ["lib.a(m.o)", "t.o"] ["a.o", "lib.a", "x.so", "s.ld", "thin.a", "b.o", "a.o"]
    let noAr ← run ["nolib.a(z.o)"] ["a.o", "lib.a"]
    let both ← run ["t.o"] ["a.o", "thin.a", "t.o"]
    let gone ← run [] ["a.o", "missing.o"]
    let exe ← run [] ["a.o", "e"]
    let asn ← run [] ["a.o", "lib.a"] (asNeeded := ["lib.a(m.o)"])
    let asnOk ← run [] ["a.o", "l1/libc.so.6", "x.so", "./l1/libc.so.6", "l2/../l1/libc.so.6", d ++ "/l1/libc.so.6"]
      (asNeeded := ["libc.so.6", "./x.so"])
    let asnOk := (asnOk.1.map fun (i, l, n) => (i, l.map (·.replace d "D"), n), asnOk.2)
    let asnText ← run [] ["a.o", "l2/libz.so.1"] (asNeeded := ["libz.so.1"])
    let asnRelOk ← run [] ["a.o", "l2/b.o"] (asNeeded := ["b.o"])
    let asnI386 ← run [] ["a.o", "l2/libw.so"] (asNeeded := ["libw.so"])
    let asnDirect ← run [] ["a.o", "l1/libq.so", "l2/libq.so"] (asNeeded := ["libq.so"])
    let asnOnlyRel ← run [] ["a.o", "l1/r.o"] (asNeeded := ["r.o"])
    let asnParen ← run [] ["a.o", "l2/libp.so)"] (asNeeded := ["libp.so)"])
    let asnSoname ← run [] ["a.o", "l1/libq.so"] (asNeeded := ["libq.so.1"])
    let asnNested ← run [] ["a.o", "thin.a", "l2/inner.a(m.o)"] (asNeeded := ["inner.a(m.o)"])
    let asnGone ← run [] ["a.o", "thin2.a", "l2/u.o"] (asNeeded := ["u.o"])
    let asnThen ← run [] ["a.o", "lib.a", "l1/libc.so.6"] (asNeeded := ["libc.so.6", "lib.a(m.o)"])
    let asnNone ← run [] ["a.o", "x.so"] (asNeeded := ["libc.so.6"])
    let asnTwo ← run [] ["a.o", "l1/libc.so.6", "l2/libc.so.6"] (asNeeded := ["libc.so.6"])
    let asnRel ← run [] ["a.o"] (asNeeded := ["b.o"])
    let asnSlash ← run [] ["a.o", "l1/libc.so.6"] (asNeeded := ["l3/libc.so.6"])
    let asnMem ← run [] ["a.o", "lib.a", "l1/lib.a(m.o)"] (asNeeded := ["lib.a(m.o)"])
    let asnThin ← run [] ["a.o", "thin.a", "l2/t.o"] (asNeeded := ["t.o"])
    return [ok, noAr, both, (gone.1, (gone.2.take 32).toString), exe, asn, asnOk, asnText, asnRelOk, asnI386, asnDirect, asnParen,
            asnNone, asnTwo, asnRel, asnOnlyRel, asnSoname, asnSlash, asnMem, asnThin, asnNested, asnGone, asnThen]
  finally IO.FS.removeDirAll d

theorem collectWitness_cases : True := by
  run_tac do
    expectEq (← collectCases)
      [(some ([("lib.a(m.o)", 0, [], ["h"]), ("t.o", 1, [], ["k"]), ("a.o", 2, ["rec-a"], ["x"]), ("b.o", 3, [], ["g"]),
             ("a.o", 4, ["rec-a"], ["x"])], ["x.so"], ["libx.so"]), ""),
       (none, "input: nolib.a(z.o): the archive table names a member of no archive the map loads"),
       (none, "input: t.o: the archive table names a member that is also a direct LOAD object of that path"),
       (none, "input: missing.o: cannot be read"),
       (none, "input: e: an ELF file that is neither a relocatable object nor a shared object"),
       (none, "input: lib.a(m.o): listed as an as-needed library, but the file of that path is not a readable x86-64 shared object, and it is spelled as an archive member (an archive member printed after that table cannot be told from one)"),
       (some ([("a.o", 0, ["rec-a"], ["x"])],
         ["l1/libc.so.6", "x.so", "./l1/libc.so.6", "l2/../l1/libc.so.6", "D/l1/libc.so.6"], ["libx.so"]), ""),
       (some ([("a.o", 0, ["rec-a"], ["x"])], ["l2/libz.so.1"], ["libx.so"]), ""),
       (some ([("a.o", 0, ["rec-a"], ["x"])], ["l2/b.o"], ["libx.so"]), ""),
       (some ([("a.o", 0, ["rec-a"], ["x"])], ["l2/libw.so"], ["libx.so"]), ""),
       (some ([("a.o", 0, ["rec-a"], ["x"])], ["l1/libq.so", "l2/libq.so"], ["libx.so"]), ""),
       (some ([("a.o", 0, ["rec-a"], ["x"])], ["l2/libp.so)"], ["libx.so"]), ""),
       (none, "input: libc.so.6: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and no LOAD row names a shared object of that file name (an archive member printed after that table cannot be told from one)"),
       (none, "input: libc.so.6: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and 2 LOAD rows of different real paths name shared objects of that file name (l1/libc.so.6, l2/libc.so.6)"),
       (none, "input: b.o: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and no LOAD row names a shared object of that file name (an archive member printed after that table cannot be told from one)"),
       (none, "input: r.o: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and no LOAD row names a shared object of that file name (an archive member printed after that table cannot be told from one)"),
       (none, "input: libq.so.1: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and no LOAD row names a shared object of that file name (an archive member printed after that table cannot be told from one)"),
       (none, "input: l3/libc.so.6: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object (an archive member printed after that table cannot be told from one)"),
       (none, "input: lib.a(m.o): listed as an as-needed library, but the file of that path is not a readable x86-64 shared object, and it is spelled as an archive member (an archive member printed after that table cannot be told from one)"),
       (none, "input: t.o: listed as an as-needed library, but the file of that path is a relocatable object, which could be a member of a thin archive the map loads (an archive member printed after that table cannot be told from one)"),
       (none, "input: inner.a(m.o): listed as an as-needed library, but the file of that path is not a readable x86-64 shared object, and it is spelled as an archive member (an archive member printed after that table cannot be told from one)"),
       (none, "input: u.o: listed as an as-needed library, and reads both as the file name of a shared object a LOAD row names and as a member of an archive the map loads (an archive member printed after that table cannot be told from one)"),
       (none, "input: lib.a(m.o): listed as an as-needed library, but the file of that path is not a readable x86-64 shared object, and it is spelled as an archive member (an archive member printed after that table cannot be told from one)")]
  trivial

end CommonEvidenceTests
