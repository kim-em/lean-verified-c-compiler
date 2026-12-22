/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.UnitRecord
import VerifiedCC.Target.CommonEvidence
import VerifiedCC.Target.Elf

/-!
# Collecting the input witness of a link with commons (docs/design/COMMON-EVIDENCE.md, sections 2 and 3)

When one of our units contributes a common symbol (`ourCommonNames`,
issue #1068), the linked-image check reads more than the image: GNU ld's
link map and the selected static inputs it names. This module collects
that evidence into an `InputWitness`, the data
`ImageCommons.checkFileCommons` checks:

* `readRelObj` reads an input's section headers and `.symtab`
  (section 3's `InputSec` and `InputSym`), x86-64 `ET_REL` only;
* `parseLinkMap` reads the map's records (section 3.3): the input-section
  rows with the statement that selected each, the symbol rows, the active
  script assignments, the common table, the archive table and the `LOAD`
  rows;
* `collectWitness` selects the static inputs (section 3.1: each `LOAD`
  row naming an x86-64 `ET_REL` object, one occurrence per row, and each
  member of the archive table), reads them, and adds the image's
  `DT_NEEDED` names.

It collects; it does not judge. What the witness must satisfy (owners
that are selected inputs, one occurrence per spelling where ownership is
read, the order, the forms of section 3.2, the association of section 4)
is the checker's. The collector refuses only what it cannot read: a map
line that fits none of section 3.3's records (`CollectError.map`, the
design's `commonMapUnreadable`), and an input that cannot be read or
parsed, is not an x86-64 `ET_REL` or `ET_DYN`, or whose spelling does not
name exactly one member (`CollectError.input`, `commonInputUnknown`).

Everything here is part of the trusted driver: the check's verdict is
about the witness it is given (TRUST.md, the standalone correspondence
premise).
-/

namespace Driver.CommonEvidence

open VerifiedCC.Target
open VerifiedCC.Target.CommonEvidence

/-! ## The inputs' ELF tables -/

/-- The section header table of the relocatable object `b` as
`VerifiedCC.Target.Elf`'s header reader gives it (`Elf.Header`, extended
numbering included: a zero `e_shnum` is section 0's `sh_size`, an
`e_shstrndx` of `SHN_XINDEX` its `sh_link`), for an x86-64 `ET_REL` only;
`none` when the file has no section headers. The executable reader's
`Elf.parseHeader` refuses `ET_REL`, so the fields are read here. -/
def relHeader (b : ByteArray) : Except String (Option Elf.Header) := do
  unless UnitRecord.elfForTarget b do throw "not an x86-64 ELF file (ELFCLASS64, little-endian, EM_X86_64)"
  unless UnitRecord.elfType b == some 1 do throw "not a relocatable object (e_type ET_REL)"
  let rd (o n : Nat) (what : String) : Except String Nat :=
    match UnitRecord.readLE b o n with
    | some v => pure v
    | none => throw s!"a truncated {what}"
  let shoff ← rd 0x28 8 "ELF header"
  let shentsize ← rd 0x3a 2 "ELF header"
  let shnum0 ← rd 0x3c 2 "ELF header"
  let shstrndx0 ← rd 0x3e 2 "ELF header"
  if shoff == 0 then return none
  unless shentsize == 64 do throw s!"e_shentsize {shentsize}, not 64"
  let shnum ← if shnum0 == 0 then rd (shoff + 32) 8 "section header 0" else pure shnum0
  let shstrndx ← if shstrndx0 == 0xffff then rd (shoff + 40) 4 "section header 0" else pure shstrndx0
  return some { type := 1, entry := 0, phoff := 0, shoff, phnum := 0, shnum, shstrndx }

/-- Where the `.symtab` row with section index `shndx` and value `value`
is defined (`InputPlace`): `SHN_UNDEF` (0) undefined; `SHN_COMMON`
(`0xfff2`) and `SHN_X86_64_LCOMMON` (`0xff02`, the psABI's large common)
a common request of `size` bytes aligned to `value`; an ordinary index
(below `SHN_LORESERVE`, `0xff00`) its section, which must exist (of
`nsecs`); any other reserved index (`SHN_ABS` among them) `other`.
`SHN_XINDEX` is resolved by the caller. -/
def placeOf (shndx value size nsecs : Nat) : Except String InputPlace :=
  if shndx == 0 then .ok .undef
  else if shndx == 0xfff2 then .ok (.common size value false)
  else if shndx == 0xff02 then .ok (.common size value true)
  else if shndx < 0xff00 then
    if shndx < nsecs then .ok (.section shndx value)
    else .error s!"section index {shndx} names no section (of {nsecs})"
  else .ok (.other shndx value)

/-- **An input's sections and symbols** (section 3, `InputSec` and
`InputSym`), from the bytes `b` of an x86-64 `ET_REL` object (any other
file is an error): every section header by index, index 0 (the null
section) included, its name read from the section-name table
(`Elf.parseSections`, which also checks each section's contents lie in
the file); and the rows of the one `SHT_SYMTAB` section (none: no rows;
two: an error), each with its raw index, name, binding, type, visibility
(`st_other & 3`), place (`placeOf`; an `SHN_XINDEX` row reads its index
from the `SHT_SYMTAB_SHNDX` section linked to the table) and `st_size`.
Row 0 (the reserved null symbol), `STT_SECTION` (3) and `STT_FILE` (4)
rows are left out. -/
def readRelObj (b : ByteArray) : Except String (List InputSec × List InputSym) := do
  let some h ← relHeader b | return ([], [])
  let secs ← (Elf.parseSections b h).mapError toString
  let out := secs.map fun s => { name := s.name, type := s.type, flags := s.flags, size := s.size, align := s.align : InputSec }
  let st ← match secs.filter (·.type == 2) with
    | [] => return (out, [])
    | [st] => pure st
    | _ => throw "more than one SHT_SYMTAB section"
  unless st.entsize == 24 do throw s!"symbol table entry size {st.entsize}, not 24"
  unless st.size % 24 == 0 do throw "symbol table size not a multiple of 24"
  let some strtab := secs[st.link]? | throw s!"the symbol table's sh_link {st.link} names no section"
  let xsec := secs.find? fun s => s.type == 18 && s.link == st.index
  let rd (o n : Nat) : Except String Nat :=
    match UnitRecord.readLE b o n with
    | some v => pure v
    | none => throw "the symbol table is outside the file"
  let mut syms : Array InputSym := #[]
  for i in List.range (st.size / 24) do
    if i == 0 then continue
    let o := st.offset + 24 * i
    let info ← rd (o + 4) 1
    let ty := info % 16
    if ty == 3 || ty == 4 then continue
    let other ← rd (o + 5) 1
    let shndx0 ← rd (o + 6) 2
    let value ← rd (o + 8) 8
    let size ← rd (o + 16) 8
    let shndx ← if shndx0 == 0xffff then
        match xsec with
        | some x =>
          match UnitRecord.readLE b (x.offset + 4 * i) 4 with
          | some v => if 4 * i + 4 ≤ x.size then pure v else throw s!"symbol {i}: its extended section index is outside SHT_SYMTAB_SHNDX"
          | none => throw s!"symbol {i}: its extended section index is outside the file"
        | none => throw s!"symbol {i}: SHN_XINDEX without an SHT_SYMTAB_SHNDX section"
      else pure shndx0
    -- An extended index is always a section's (`SHN_XINDEX` is not a
    -- place of its own).
    let place ← if shndx0 == 0xffff then
        if shndx < secs.length then pure (InputPlace.section shndx value)
        else throw s!"symbol {i}: extended section index {shndx} names no section (of {secs.length})"
      else (placeOf shndx value size secs.length).mapError fun e => s!"symbol {i}: {e}"
    let name ← (Elf.str b st.link strtab (← rd o 4)).mapError fun e => s!"symbol {i}: {e}"
    syms := syms.push { index := i, name, bind := info / 16, type := ty, vis := other % 4, place, size }
  return (out, syms.toList)

/-! ## The map's records (section 3.3) -/

/-- One entry of the map's *Archive member included to satisfy reference
by file (symbol)* table (or of its *As-needed library included…* table,
whose entries have the same shape): the member as the map spells it and
the reason (`file (symbol)`, `(symbol)` or `(--whole-archive)`). -/
structure ArchiveEntry where
  member : String
  reason : String
  deriving Repr, BEq, Inhabited

/-- **The records of GNU ld's map** that the witness reads (section 3.3):
the input-section rows (`MapRow`, kept and discarded, in map order, each
memory-map row with its statement), the symbol rows (`SymRow`, by index
into `rows`), the active assignments, the common table, the archive
table, the as-needed table, the `LOAD` rows, and whether the
*Discarded input sections* heading and the line *There are no discarded
input sections* appeared (P15: neither proves that a section was kept). -/
structure LinkMapRecords where
  rows : List MapRow := []
  symRows : List SymRow := []
  assigns : List Assign := []
  allocs : List CommonRow := []
  archive : List ArchiveEntry := []
  asNeeded : List ArchiveEntry := []
  loads : List String := []
  discardList : Bool := false
  noDiscards : Bool := false
  deriving Repr, BEq, Inhabited

/-- The parts of the map, by its headings: before any heading, the
archive table, the as-needed table, a part the parser passes over
(*Merging program properties*, *Memory Configuration*), the common table,
the discarded list, and the memory map. -/
inductive MapPart where
  | start | archive | asNeeded | skip | commons | discarded | memmap
  deriving BEq, Inhabited

/-- A lower-case hexadecimal digit, as ld prints them. -/
def hexC (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The number of spaces the bytes `cs` (`UnitRecord.mapCols`) start with. -/
def indentOf (cs : Array Char) : Nat := (cs.toList.takeWhile (· == ' ')).length

/-- The address `0x` and 16 hexadecimal digits at column `k` of `cs`, if
there is one. -/
def addrAt (cs : Array Char) (k : Nat) : Option Nat :=
  if cs.size ≥ k + 18 && cs[k]! == '0' && cs[k + 1]! == 'x' && (List.range 16).all fun j => hexC cs[k + 2 + j]! then
    some (UnitRecord.hexValue ((cs.toList.drop (k + 2)).take 16))
  else none

/-- The bytes `a` to `b` of `cs` as text, trimmed (`UnitRecord.mapRows`'
field). -/
def fieldOf (cs : Array Char) (a b : Nat) : String :=
  (UnitRecord.ofMapCols ((cs.toList.drop a).take (b - a))).trimAscii.toString

/-- The address and size of an input-section row (`UnitRecord.mapRowOwner`
has read it): the address at column 16, the size the hexadecimal number
after the spaces that follow it. -/
def rowAddrSize (cs : Array Char) : Nat × Nat :=
  let l := cs.toList
  (UnitRecord.hexValue ((l.drop 18).take 16),
   UnitRecord.hexValue (((l.drop 34).dropWhile (· == ' ')).drop 2 |>.takeWhile hexC))

/-- The address column of a symbol or assignment line (from column 16,
after 16 spaces): a printed address (`0x…`), GNU ld's bracketed final
value of an assignment whose intermediate values were discarded
(`[0x…]`), or `[!provide]`, an inactive `PROVIDE` (P11); with the column
it ends at. -/
inductive AddrCol where
  | plain (v : Nat) | bracket (v : Nat) | provide
  deriving BEq, Inhabited

/-- The address column of `cs` (`AddrCol`) and where it ends, if the line
has 16 spaces and then one. -/
def addrColOf (cs : Array Char) : Option (AddrCol × Nat) :=
  if cs.size < 34 || !(List.range 16).all (fun j => cs[j]! == ' ') then none
  else match addrAt cs 16 with
    | some v => some (.plain v, 34)
    | none =>
      if cs.size ≥ 36 && cs[16]! == '[' && cs[35]! == ']' then
        (addrAt cs 17).map fun v => (.bracket v, 36)
      else if String.ofList ((cs.toList.drop 16).take 10) == "[!provide]" then some (.provide, 26)
      else none

/-- The text at column 50 of `cs`, when the columns from `k` to 50 are
spaces and column 50 is not: a symbol's or an assignment's text. -/
def textAt50 (cs : Array Char) (k : Nat) : Option String :=
  if cs.size > 50 && k ≤ 50 && cs[50]! != ' ' && (List.range (50 - k)).all (fun j => cs[k + j]! == ' ') then
    some (UnitRecord.ofMapCols (cs.toList.drop 50))
  else none

/-- The target of an assignment's text (section 3.3): `some (some n)` for
`n = EXPR`, `PROVIDE (n = EXPR)`, `HIDDEN (n = EXPR)` and
`PROVIDE_HIDDEN (n = EXPR)` (and the compound operators GNU ld prints,
`n += EXPR` and the like), `some none` for the location counter (`. =
…`), which has no target, and `none` for a text that is no assignment (a
symbol row's). -/
def assignTarget (t : String) : Option (Option String) :=
  let unwrap (p : String) (s : String) : Option String :=
    if s.startsWith p && s.endsWith ")" then some ((s.drop p.length).dropEnd 1).toString else none
  let inner := (unwrap "PROVIDE_HIDDEN (" t <|> unwrap "PROVIDE (" t <|> unwrap "HIDDEN (" t).getD t
  let ops := ["=", "+=", "-=", "*=", "/=", "<<=", ">>=", "&=", "|="]
  match inner.splitOn " " with
  | n :: op :: _ :: _ => if !n.isEmpty && ops.contains op then some (if n == "." then none else some n) else none
  | _ => none

/-- An *inactive* `PROVIDE`'s text, as GNU ld prints it beside
`[!provide]` (P11). -/
def isProvide (t : String) : Bool :=
  (t.startsWith "PROVIDE (" || t.startsWith "PROVIDE_HIDDEN (") && (assignTarget t).isSome

/-- The `(size before relaxing)` continuation line GNU ld prints under an
input section that relaxation shrank (`.eh_frame` of the CRT objects):
spaces, `0x…`, ` (size before relaxing)`. -/
def isSizeBeforeRelaxing (l : String) : Bool :=
  let t := l.trimAsciiStart.toString
  l.startsWith "                " && t.startsWith "0x" && t.endsWith " (size before relaxing)" &&
    (((t.drop 2).toString.dropEnd 23).toString.all hexC) && t.length > 25

/-- A data statement's text after its address and size (`BYTE`,
`SHORT`, `LONG`, `QUAD`, `SQUAD` and its value), which `mapRowOwner`
would read as an owner. -/
def isDataStatement (s : String) : Bool :=
  match s.splitOn " " with
  | [k, v] => ["BYTE", "SHORT", "LONG", "QUAD", "SQUAD"].contains k && v.startsWith "0x"
  | _ => false

/-- The input-section row that starts at line `i` of the map lines `ls`
(`UnitRecord.mapRowOwner`'s columns): its name, owner, address, size and
the number of lines it takes; `none` if line `i` is not one. A row is a
line from column 1 with an owner after its size, or a long name alone on
its line (from column 1) with the address, size and owner on the next. A
line `mapRowOwner` cannot read with confidence is an error. -/
def inputRowAt (ls : Array String) (i : Nat) : Except String (Option (String × String × Nat × Nat × Nat)) := do
  let l := ls[i]!
  let cs := UnitRecord.mapCols l
  unless indentOf cs == 1 do return none
  match UnitRecord.mapRowOwner l with
  | .error _ => throw "cannot be read with confidence (an input-section row out of GNU ld's columns)"
  | .ok (some owner) =>
    let (addr, size) := rowAddrSize cs
    return some (fieldOf cs 1 16, owner, addr, size, 1)
  | .ok none =>
    if (addrAt cs 16).isSome then return none
    let some nl := ls[i + 1]? | return none
    let ncs := UnitRecord.mapCols nl
    unless indentOf ncs ≥ 16 do return none
    match UnitRecord.mapRowOwner nl with
    | .error _ => throw "is followed by a line that cannot be read with confidence"
    | .ok none => return none
    | .ok (some owner) =>
      if isDataStatement owner then throw "is followed by a data statement, which the parser does not read"
      let (addr, size) := rowAddrSize ncs
      -- A long input name is its line but for the map's one-space
      -- indent, trailing spaces included (`UnitRecord.mapRows`).
      return some ((l.drop 1).toString, owner, addr, size, 2)

/-- The map's top-level heading `l`, if it is one: the part it opens,
and whether it is the *Discarded input sections* heading or the line
*There are no discarded input sections*. *Cross Reference Table* is not
here: parsing stops at it. -/
def headingOf (l : String) : Option (MapPart × Bool × Bool) :=
  if l == "Archive member included to satisfy reference by file (symbol)" then some (.archive, false, false)
  else if l == "As-needed library included to satisfy reference by file (symbol)" then some (.asNeeded, false, false)
  else if l == "Merging program properties" then some (.skip, false, false)
  else if l == "Allocating common symbols" then some (.commons, false, false)
  else if l == "Discarded input sections" then some (.discarded, true, false)
  else if l == "There are no discarded input sections" then some (.skip, false, true)
  else if l == "Memory Configuration" then some (.skip, false, false)
  else if l == "Linker script and memory map" then some (.memmap, false, false)
  else none

/-- The size and file of a common-table row (`cs`, from column 20): `0x`
and hexadecimal digits at column 20, then spaces to column 38 (GNU ld
pads the digits to 16), then the file. -/
def commonRest (cs : Array Char) : Option (Nat × String) :=
  if cs.size < 23 || cs[20]! != '0' || cs[21]! != 'x' then none else
  let ds := (cs.toList.drop 22).takeWhile hexC
  let fileCol := 22 + max 16 ds.length
  if ds.isEmpty || cs.size ≤ fileCol || cs[fileCol]! == ' ' then none
  else if !((List.range (fileCol - 22 - ds.length)).all fun j => cs[22 + ds.length + j]! == ' ') then none
  else some (UnitRecord.hexValue ds, UnitRecord.ofMapCols (cs.toList.drop fileCol))

/-- **The map's records** (section 3.3) from the text of GNU ld's map, or
the line that fits none of them (`commonMapUnreadable`, naming it). By
part:

* the archive table (and the as-needed table, of the same shape): one
  entry per member, its spelling from column 0 and its reason at column
  30, or, when the spelling reaches column 29, the reason alone on the
  next line at column 30;
* the common table: after its column heading, one row per common, its
  name from column 0, its size at column 20 and its file at column 38,
  or a long name alone on its line with the size and file on the next;
* the discarded list: input-section rows (`inputRowAt`), with no output
  section and no statement;
* the memory map: `LOAD` rows (kept), `START GROUP`, `END GROUP`,
  `OUTPUT(…)` and `Address of section …` lines (passed over), output
  section headers (from column 0, the name alone or with its address,
  a long name's address on the next line), and, inside an output
  section, input-section rows, `*fill*` rows and `(size before
  relaxing)` lines (passed over; none ends the current row), symbol and
  assignment lines (`addrColOf`, text at column 50: an assignment by
  `assignTarget`, recorded with its target unless it is the location
  counter's; `[!provide]` only with a `PROVIDE` and recorded as nothing;
  `[0x…]` only with an assignment; any other text a symbol row of the
  nearest input-section row above it in its output section), and
  selector lines: any other line from column 1, which opens the
  statement of the rows below it (its line index and text) until the
  next selector or output section.

A memory-map row with no selector above it in its output section (GNU
ld's orphan placement and its merged `.note.gnu.property`) has no
statement (`stmt = none`; its `out` tells it from a discarded row).
Parts the parser does not read (*Merging program properties*, *Memory
Configuration*) are passed over to the next heading. Parsing stops at
*Cross Reference Table* (`--cref`). -/
def parseLinkMap (text : String) : Except String LinkMapRecords := do
  let ls := (text.splitOn "\n").toArray
  let bad (i : Nat) (why : String) : String := s!"line {i + 1} of the map, '{ls[i]!}', {why}"
  let mut r : LinkMapRecords := {}
  let mut rows : Array MapRow := #[]
  let mut symRows : Array SymRow := #[]
  let mut assigns : Array Assign := #[]
  let mut allocs : Array CommonRow := #[]
  let mut archive : Array ArchiveEntry := #[]
  let mut asNeeded : Array ArchiveEntry := #[]
  let mut loads : Array String := #[]
  let mut part := MapPart.start
  let mut out : Option String := none
  let mut stmt : Option (Nat × String) := none
  let mut last : Option Nat := none
  let mut i := 0
  while i < ls.size do
    let l := ls[i]!
    let cs := UnitRecord.mapCols l
    let ncs := UnitRecord.mapCols (ls[i + 1]?.getD "")
    if l == "Cross Reference Table" then break
    if part != .memmap then
      if let some (p, d, nd) := headingOf l then
        part := p
        if d then r := { r with discardList := true }
        if nd then r := { r with noDiscards := true }
        i := i + 1; continue
    if l.isEmpty then i := i + 1; continue
    match part with
    | .start => throw (bad i "comes before any of GNU ld's map headings")
    | .skip => i := i + 1
    | .archive | .asNeeded =>
      let (e, used) ← if cs[0]! != ' ' && cs.size ≥ 29 && indentOf ncs == 30 && ncs.size > 30 then
          pure ({ member := l, reason := UnitRecord.ofMapCols (ncs.toList.drop 30) : ArchiveEntry }, 2)
        else if cs[0]! != ' ' && cs.size > 30 && cs[29]! == ' ' && cs[30]! != ' ' then
          pure ({ member := (UnitRecord.ofMapCols (cs.toList.take 30)).trimAsciiEnd.toString,
                  reason := UnitRecord.ofMapCols (cs.toList.drop 30) }, 1)
        else throw (bad i "is no entry of the archive table (a member from column 0, the reason at column 30)")
      unless !e.member.isEmpty && e.reason.endsWith ")" && e.reason.contains '(' do
        throw (bad i "is no entry of the archive table (its reason is not a file and a symbol in parentheses)")
      if part == .archive then archive := archive.push e else asNeeded := asNeeded.push e
      i := i + used
    | .commons =>
      if l == "Common symbol       size              file" then i := i + 1; continue
      if cs[0]! == ' ' then throw (bad i "is no row of the common table")
      if cs.size ≥ 19 && indentOf ncs == 20 then
        if let some (size, file) := commonRest ncs then
          allocs := allocs.push { name := l, size, file }
          i := i + 2; continue
      match commonRest cs with
      | some (size, file) =>
        let name := (UnitRecord.ofMapCols (cs.toList.take 20)).trimAsciiEnd.toString
        unless cs[19]! == ' ' && !name.isEmpty do throw (bad i "is no row of the common table")
        allocs := allocs.push { name, size, file }
        i := i + 1
      | none => throw (bad i "is no row of the common table (a name, its size at column 20 and its file at column 38)")
    | .discarded =>
      match ← (inputRowAt ls i).mapError (bad i) with
      | some (name, owner, addr, size, used) =>
        rows := rows.push { name, owner, out := none, addr, size, stmt := none }
        i := i + used
      | none => throw (bad i "is no row of the discarded input sections")
    | .memmap =>
      if l.startsWith "LOAD " then loads := loads.push (l.drop 5).toString; i := i + 1; continue
      if l == "START GROUP" || l == "END GROUP" || l.startsWith "OUTPUT(" || l.startsWith "Address of section " then
        i := i + 1; continue
      if cs[0]! != ' ' then
        -- An output section's header: its name alone (a long name, or a
        -- section with no address), or with its address at column 16.
        if (addrAt cs 16).isSome then
          out := some (fieldOf cs 0 16); i := i + 1
        else
          out := some l
          -- A long name's address and size alone on the next line.
          let cont := indentOf ncs == 16 && (addrAt ncs 16).isSome && (textAt50 ncs 34).isNone
          i := i + (if cont then 2 else 1)
        stmt := none; last := none
        continue
      let ind := indentOf cs
      if ind == 1 then
        match ← (inputRowAt ls i).mapError (bad i) with
        | some (name, owner, addr, size, used) =>
          if out.isNone then throw (bad i "is an input-section row outside any output section")
          rows := rows.push { name, owner, out, addr, size, stmt }
          last := some (rows.size - 1)
          i := i + used
        | none =>
          if (addrAt cs 16).isSome then
            unless fieldOf cs 1 16 == "*fill*" do throw (bad i "is an input-section row without an owner")
          else
            if out.isNone then throw (bad i "is a selector outside any output section")
            stmt := some (i, l)
          i := i + 1
      else if ind ≥ 16 then
        match addrColOf cs with
        | some (col, e) =>
          let some t := textAt50 cs e | throw (bad i "has an address at column 16 but no text at column 50")
          match col with
          | .provide =>
            unless isProvide t do throw (bad i "is a [!provide] line that is not a PROVIDE")
          | .bracket v =>
            match assignTarget t with
            | some (some n) => assigns := assigns.push { addr := v, target := n }
            | some none => pure ()
            | none => throw (bad i "is a bracketed value that is not an assignment")
          | .plain v =>
            match assignTarget t with
            | some (some n) => assigns := assigns.push { addr := v, target := n }
            | some none => pure ()
            | none =>
              let some k := last | throw (bad i "is a symbol row with no input-section row above it in its output section")
              symRows := symRows.push { row := k, addr := v, text := t }
          i := i + 1
        | none =>
          unless isSizeBeforeRelaxing l do throw (bad i "fits none of the memory map's records")
          i := i + 1
      else throw (bad i "fits none of the memory map's records")
  return { r with rows := rows.toList, symRows := symRows.toList, assigns := assigns.toList,
                  allocs := allocs.toList, archive := archive.toList, asNeeded := asNeeded.toList,
                  loads := loads.toList }

/-! ## The witness (section 3.1) -/

/-- Why the witness cannot be collected: a map line that fits none of
section 3.3's records (`commonMapUnreadable`), or an input that cannot
be read or identified (`commonInputUnknown`). -/
inductive CollectError where
  | map (msg : String)
  | input (msg : String)
  deriving Repr, BEq, Inhabited

instance : ToString CollectError where
  toString
    | .map m => s!"the link's map cannot be read: {m}"
    | .input m => s!"an input of the link cannot be read or identified: {m}"

/-- The image's direct dependencies, its `DT_NEEDED` names in order
(`d_tag` 1), each read from the string table of the dynamic symbol
table, as `Elf.File.dynamicErrors` reads them (where `needed` is local):
a name that cannot be read is an error here, not dropped. -/
def imageNeeded (f : Elf.File) : Except String (List String) := do
  let ns := f.dynamic.filter (·.1 == 1)
  if ns.isEmpty then return []
  let some st := f.dynsymSection | throw "DT_NEEDED entries without a dynamic symbol table"
  let some strs := f.sections[st.link]? | throw "the dynamic symbol table has no string table"
  ns.mapM fun (_, v) => (Elf.str f.bytes strs.index strs v).mapError toString

/-- The path `p` as spelled in the map, read against `linkDir` when it is
relative (section 2: the directory the link ran in; without one, the
current directory). -/
def resolvePath (linkDir : Option String) (p : String) : String :=
  match linkDir with
  | some d => if p.startsWith "/" then p else (System.FilePath.mk d / p).toString
  | none => p

/-- A path with its `.` components and repeated separators removed, so
that `./fx.o` and `fx.o` compare equal (`..` is kept). -/
def normPath (p : String) : String :=
  let parts := (p.splitOn "/").filter fun c => c != "." && c != ""
  (if p.startsWith "/" then "/" else "") ++ "/".intercalate parts

/-- The members a spelling of the archive table resolves to (section
3.1), among the loaded archives `ars` (each by its `LOAD` spelling,
whether it is thin, and its members): for `ARCHIVE(MEMBER)`, a member
named `MEMBER` of a loaded regular archive spelled `ARCHIVE`, at each `(`
of the spelling (as `UnitRecord.ownersRecords` splits it, for
`UnitRecord.pickSplit`), each such member once; and a member of a loaded
thin archive whose file (`UnitRecord.memberFile`) is the spelling's path. -/
def memberCandidates (ars : List (String × Bool × List UnitRecord.Member)) (s : String) :
    List (String × UnitRecord.Member) := Id.run do
  let mut out : List (String × UnitRecord.Member) := []
  if s.endsWith ")" then
    let parts := s.splitOn "("
    for i in List.range parts.length do
      if i == 0 then continue
      let ar := "(".intercalate (parts.take i)
      let mem := (("(".intercalate (parts.drop i)).dropEnd 1).toString
      for (a, thin, ms) in ars do
        unless a == ar && !thin do continue
        for m in ms do
          if m.name == mem then out := out ++ [(a, m)]
  for (a, thin, ms) in ars do
    unless thin do continue
    for m in ms do
      if m.nested.isNone && ((UnitRecord.memberFile a m).map normPath) == some (normPath s) then
        out := out ++ [(a, m)]
  return out

/-- The `LOAD` rows an as-needed table entry `s` with no `/` can name
(GNU ld prints a library there by its `DT_SONAME`, `libc.so.6` for
glibc, or with no `DT_SONAME` by the file name `-l` found, `libx.so`
for `-lx`, or the path it was given): among `dyn`,
the `LOAD` rows of the x86-64 `ET_DYN` files in map order, each its
spelling and its file's real path (`IO.FS.realPath`, or the spelling
read against the link's directory and normalised by `normPath` when
there is none), those whose
spelling's last path component is `s`, one per real path (GNU ld repeats
a library it loads twice, and can spell one file two ways). -/
def asNeededFile (dyn : List (String × String)) (s : String) : List String :=
  let hits := dyn.filter fun (p, _) => ((normPath p).splitOn "/").getLast? == some s
  (hits.foldl (fun acc (p, k) => if acc.any (·.2 == k) then acc else acc ++ [(p, k)]) []).map (·.1)

/-- One selected input read from its bytes `b`: its sections and rows
(`readRelObj`) and its lean-cc unit records (`UnitRecord.notesOfElf`). -/
def inputOf (occ : Nat) (name : String) (b : ByteArray) : Except String InputObj := do
  let (secs, syms) ← (readRelObj b).mapError fun e => s!"{name}: {e}"
  let notes ← (UnitRecord.notesOfElf b).mapError fun e => s!"{name}: {e}"
  return { occ, name, notes, secs, syms }

/-- **The input witness of a link with commons** (section 3.1), from the
text of GNU ld's map, the directory the link ran in (`linkDir`, section
2; `none`: the current directory) and the image:

* the selected static inputs, one occurrence each, numbered in this
  order (archive-table members first, each part in map order): every
  member of the archive table, resolved among the archives the `LOAD`
  rows name (`memberCandidates`: exactly one member, and no direct `LOAD`
  object of the same path, else an error), then every `LOAD` row naming
  an x86-64 `ET_REL` object, one per row (an object named twice is two
  occurrences, P16);
* `LOAD` rows naming an x86-64 `ET_DYN` file are `loads` (diagnostics
  only); rows naming an archive are where members are found; rows naming
  any other file that is not ELF (a linker script, as GNU ld reads one)
  are skipped, the files it brings in having `LOAD` rows of their own;
  any other ELF file, or a file that cannot be read, is an error;
* an as-needed table entry must name a readable x86-64 `ET_DYN` file:
  the table has the archive table's shape, and an archive member printed
  under it could not be told from one (an error, not a guess). An entry
  whose path is a readable x86-64 `ET_DYN` file is accepted. Otherwise
  an entry with no `/` (GNU ld prints glibc's `DT_SONAME`, `libc.so.6`)
  is accepted when exactly one file among the `LOAD` rows' shared
  objects (each already read as `ET_DYN`, one per real path) is named
  by a row whose last path component it is (`asNeededFile`), and it can
  be no archive member: it is not of the form `A(M)` (a regular
  archive's member, nested ones included), its own path is no x86-64
  relocatable object when the map loads a thin archive (whose members
  are spelled by their paths), and it reads
  as no member of a loaded archive (`memberCandidates`); anything else
  is an error;
* the map's rows, symbol rows, assignments and common table
  (`parseLinkMap`);
* `needed`, the image's `DT_NEEDED` names (`imageNeeded`).

The association of section 4 is not collected: the checker derives it
from the witness (`ImageCommons.checkFileCommons`; settled item 21).
Ownership, occurrence and order rules are the checker's too. -/
def collectWitness (mapText : String) (linkDir : Option String) (image : Elf.File) :
    IO (Except CollectError InputWitness) := do
  let recs ← match parseLinkMap mapText with
    | .ok r => pure r
    | .error e => return .error (.map e)
  let needed ← match imageNeeded image with
    | .ok n => pure n
    | .error e => return .error (.input s!"the image's DT_NEEDED entries: {e}")
  let read (p : String) : IO (Except String ByteArray) := do
    try return .ok (← IO.FS.readBinFile (resolvePath linkDir p))
    catch e => return .error s!"{p}: cannot be read ({e})"
  let mut direct : Array (String × ByteArray) := #[]
  let mut loads : Array String := #[]
  let mut dyn : Array (String × String) := #[]
  let mut ars : Array (String × Bool × List UnitRecord.Member) := #[]
  for p in recs.loads do
    let b ← match ← read p with
      | .ok b => pure b
      | .error e => return .error (.input e)
    if UnitRecord.isElf b then
      unless UnitRecord.elfForTarget b do return .error (.input s!"{p}: not an x86-64 ELF file")
      match UnitRecord.elfType b with
      | some 1 => direct := direct.push (p, b)
      | some 3 =>
        loads := loads.push p
        let k ← try pure (← IO.FS.realPath (resolvePath linkDir p)).toString
          catch _ => pure (normPath (resolvePath linkDir p))
        dyn := dyn.push (p, k)
      | _ => return .error (.input s!"{p}: an ELF file that is neither a relocatable object nor a shared object")
    else if UnitRecord.isArchive b then
      unless ars.any (·.1 == p) do
        match UnitRecord.members b with
        | .ok ms => ars := ars.push (p, String.fromUTF8? (b.extract 0 8) == some "!<thin>\n", ms)
        | .error e => return .error (.input s!"{p}: {e}")
  for e in recs.asNeeded do
    let s := e.member
    let why := "an archive member printed after that table cannot be told from one"
    let (isDyn, isRel) ← match ← read s with
      | .ok b => pure (UnitRecord.elfForTarget b && UnitRecord.elfType b == some 3,
                       UnitRecord.elfForTarget b && UnitRecord.elfType b == some 1)
      | .error _ => pure (false, false)
    unless isDyn do
      if s.contains '/' then
        return .error (.input s!"{s}: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object ({why})")
      if s.endsWith ")" && s.contains '(' then
        return .error (.input s!"{s}: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object, and it is spelled as an archive member ({why})")
      if isRel && ars.any (·.2.1) then
        return .error (.input s!"{s}: listed as an as-needed library, but the file of that path is a relocatable object, which could be a member of a thin archive the map loads ({why})")
      match asNeededFile dyn.toList s with
      | [_] => pure ()
      | [] => return .error (.input s!"{s}: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and no LOAD row names a shared object of that file name ({why})")
      | ps => return .error (.input s!"{s}: listed as an as-needed library, but the file of that path is not a readable x86-64 shared object and {ps.length} LOAD rows of different real paths name shared objects of that file name ({", ".intercalate ps})")
      unless (memberCandidates ars.toList s).isEmpty do
        return .error (.input s!"{s}: listed as an as-needed library, and reads both as the file name of a shared object a LOAD row names and as a member of an archive the map loads ({why})")
  let mut inputs : Array InputObj := #[]
  for e in recs.archive do
    let s := e.member
    let (a, m) ← match memberCandidates ars.toList s with
      | [c] => pure c
      | [] => return .error (.input s!"{s}: the archive table names a member of no archive the map loads")
      | cs => return .error (.input s!"{s}: the archive table names a member that reads as {cs.length} members ({", ".intercalate (cs.map fun (a, m) => s!"{a}({m.name})")})")
    if direct.any (fun d => normPath d.1 == normPath s) then
      return .error (.input s!"{s}: the archive table names a member that is also a direct LOAD object of that path")
    let b ← try UnitRecord.memberData (resolvePath linkDir a) m
      catch err => return .error (.input s!"{s}: cannot be read ({err})")
    match inputOf inputs.size s b with
    | .ok o => inputs := inputs.push o
    | .error err => return .error (.input err)
  for (p, b) in direct do
    match inputOf inputs.size p b with
    | .ok o => inputs := inputs.push o
    | .error err => return .error (.input err)
  return .ok { inputs := inputs.toList, rows := recs.rows, symRows := recs.symRows, assigns := recs.assigns,
               allocs := recs.allocs, loads := loads.toList, needed }

end Driver.CommonEvidence
