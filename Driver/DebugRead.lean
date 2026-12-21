/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CUnit

/-!
# Reading back the debug sections (M11 D1b3b-ii)

The DWARF a C unit's object or a linked image carries, read from its
bytes, and the verdict on it against the unit records
(docs/design/HARDENING.md, D1b3b). The DWARF version is an assembler
option, outside the printed assembly and so outside the unit record's
hash, so the checked link (on its relocatable inputs) and `--check-image`
(on the image) read the debug sections back:

* `read` lists the compilation units of `.debug_info`: each one's header
  version, its root entry's `DW_AT_name` and `DW_AT_comp_dir`, and the
  header version of the line program its `DW_AT_stmt_list` names in
  `.debug_line`. Only the root entry is read, through its abbreviation,
  with the forms GNU `as` 2.41 writes there; any other form is an error.
  In a relocatable object the string and section offsets are relocated
  (`R_X86_64_32` and `R_X86_64_64` against a section symbol, the value
  the symbol's plus the addend), as the linker would.
* A unit is matched with a C unit by the pair (unit name, compilation
  directory) that the unit record gives (`expectOf`): the name `.file 0`
  writes under DWARF 5 (`CUnit.debugUnitName`), else the file table's
  first name, which GNU `as` names the unit after; and `Record.compDir`.
* Compressed debug sections (`SHF_COMPRESSED`, or a `.zdebug_` name) are
  refused with their own verdict: this reader does not decompress
  (docs/COMPLETENESS.md).
-/

namespace Driver.DebugRead

open Driver.UnitRecord (readLE isElf cstrAt)

/-- A section of an ELF file: its name, `sh_type`, `sh_flags`, `sh_link`,
`sh_info`, `sh_entsize` and bytes (empty for `SHT_NULL` and
`SHT_NOBITS`, and for a section this reader does not read: only the
debug sections, relocation sections and symbol tables are copied). -/
structure Section where
  /-- The name, or `""` when its bytes are not UTF-8 (`raw` keeps them). -/
  name : String
  /-- The name's bytes. -/
  raw : ByteArray := .empty
  type : Nat
  flags : Nat
  link : Nat
  info : Nat
  entsize : Nat
  data : ByteArray

/-- `SHF_COMPRESSED` (gABI). -/
def shfCompressed : Nat := 0x800

/-- The NUL-terminated string at `off` of `d`, if it ends in `d`: as a
string, or `none` if its bytes are not UTF-8 (a name another producer
wrote in another encoding, which no lean-cc unit's name equals, since
those are strings), with its length in bytes. -/
def strAt (d : ByteArray) (off : Nat) : Except String (Option String × Nat) := do
  let mut i := off
  while i < d.size && d.get! i != 0 do
    i := i + 1
  unless i < d.size do throw "a string that is not terminated in its section"
  return (String.fromUTF8? (d.extract off i), i - off)

/-- Whether the bytes `b` begin with those of `p`. -/
def bytesStartWith (b : ByteArray) (p : String) : Bool :=
  let q := p.toUTF8
  q.size ≤ b.size && (List.range q.size).all fun i => b.get! i == q.get! i

/-- The name prefixes of the section families GNU tools give DWARF:
`.debug_*`, its zlib-gnu `.zdebug_*`, GNU link-once contributions
(`.gnu.linkonce.wi.*` and the rest of `.gnu.linkonce.w*`, which ld
merges into `.debug_info` and the others at a final link) and GCC's LTO
copies (`.gnu.debuglto_*`); classified by the name's bytes. -/
def debugFamilies : List String := [".debug_", ".zdebug_", ".gnu.linkonce.w", ".gnu.debuglto_"]

/-- Whether this reader copies a section whose name has the bytes `raw`, of
type `ty`: a
section of a debug family, a relocation table (`SHT_RELA`, `SHT_REL`) or a symbol
table. -/
def kept (raw : ByteArray) (ty : Nat) : Bool :=
  debugFamilies.any (bytesStartWith raw) || ty == 4 || ty == 9 || ty == 2

/-- The sections of the ELF file `b` (64-bit, little-endian), in header
order, with extended section numbering as `UnitRecord.elfScan` reads it.
Each section's name is read within the section name table; without
`payloads` no section's bytes are copied (the headers alone). -/
def sections (b : ByteArray) (payloads : Bool := true) : Except String (Array Section) := do
  unless isElf b do throw "not an ELF file"
  unless readLE b 4 1 == some 2 && readLE b 5 1 == some 1 do throw "not a 64-bit little-endian ELF file"
  let some shoff := readLE b 0x28 8 | throw "a truncated ELF header"
  let some shentsize := readLE b 0x3a 2 | throw "a truncated ELF header"
  let some shnum0 := readLE b 0x3c 2 | throw "a truncated ELF header"
  let some shstrndx0 := readLE b 0x3e 2 | throw "a truncated ELF header"
  if shoff == 0 then return #[]
  if shentsize < 64 then throw "ELF section headers too small"
  let shnum ← if shnum0 == 0 then
      match readLE b (shoff + 32) 8 with
      | some n => pure n
      | none => throw "a truncated section header 0"
    else pure shnum0
  let shstrndx ← if shstrndx0 == 0xffff then
      match readLE b (shoff + 40) 4 with
      | some n => pure n
      | none => throw "a truncated section header 0"
    else pure shstrndx0
  if shnum == 0 then return #[]
  if shoff + shnum * shentsize > b.size then throw "the section header table is outside the file"
  if shstrndx ≥ shnum then throw "the section name table's index is out of range"
  let hdr (i : Nat) : Except String (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
    let h := shoff + i * shentsize
    let some nm := readLE b h 4 | throw "a truncated section header"
    let some ty := readLE b (h + 4) 4 | throw "a truncated section header"
    let some fl := readLE b (h + 8) 8 | throw "a truncated section header"
    let some off := readLE b (h + 24) 8 | throw "a truncated section header"
    let some sz := readLE b (h + 32) 8 | throw "a truncated section header"
    let some lk := readLE b (h + 40) 4 | throw "a truncated section header"
    let some inf := readLE b (h + 44) 4 | throw "a truncated section header"
    let some es := readLE b (h + 56) 8 | throw "a truncated section header"
    pure (nm, ty, fl, off, sz, lk, inf, es)
  let (_, _, _, stroff, strsz, _, _, _) ← hdr shstrndx
  if stroff + strsz > b.size then throw "the section name table is outside the file"
  let strtab := b.extract stroff (stroff + strsz)
  let mut out : Array Section := #[]
  for i in [0:shnum] do
    let (nm, ty, fl, off, sz, lk, inf, es) ← hdr i
    -- Section 0 is the null section (its size field is the extended
    -- section count, not a payload).
    if i == 0 then
      out := out.push { name := "", type := 0, flags := 0, link := 0, info := 0, entsize := 0, data := .empty }
      continue
    -- A name that is not UTF-8 matches no name this reader reads by
    -- name (`name` is then empty); its bytes (`raw`) still classify it.
    let (name, raw) ← match strAt strtab nm with
      | .ok (n, len) => pure (n.getD "", strtab.extract nm (nm + len))
      | .error e => throw s!"section {i}'s name: {e}"
    let data ← if !payloads || ty == 0 || ty == 8 || !kept raw ty then pure ByteArray.empty else do
      if off + sz > b.size then throw s!"the section {name} is outside the file"
      pure (b.extract off (off + sz))
    out := out.push { name, raw, type := ty, flags := fl, link := lk, info := inf, entsize := es, data }
  return out

/-- The unsigned LEB128 at `off` of `d`, at most 64 bits, and the offset
after it. -/
def uleb (d : ByteArray) (off : Nat) : Except String (Nat × Nat) := do
  let mut v := 0
  let mut shift := 0
  let mut i := off
  for _ in [0:10] do
    let some c := readLE d i 1 | throw "a truncated LEB128 number"
    if shift == 63 && c > 1 then throw "a LEB128 number longer than 64 bits"
    v := v + (c % 128) * 2 ^ shift
    i := i + 1
    if c < 128 then return (v, i)
    shift := shift + 7
  throw "a LEB128 number longer than 64 bits"

/-- The offset after the LEB128 number (signed or unsigned, at most ten
bytes) at `off` of `d`, its value unread. -/
def lebEnd (d : ByteArray) (off : Nat) : Except String Nat := do
  let mut i := off
  for _ in [0:10] do
    let some c := readLE d i 1 | throw "a truncated LEB128 number"
    i := i + 1
    if c < 128 then return i
  throw "a LEB128 number longer than ten bytes"

/-- A compilation unit of `.debug_info`: its header version, its root
entry's name and compilation directory (`none` without the attribute, or
when its bytes are not UTF-8),
and the version of its line program's header (`none` without
`DW_AT_stmt_list`). -/
structure CU where
  version : Nat
  name : Option String
  compDir : Option String
  lineVersion : Option Nat
  deriving BEq, Repr

/-- What a file's debug sections hold: whether it has `.debug_info` or
`.debug_line` at all, compressed or not (`present`), whether a debug
section is compressed (`compressed`), and its compilation units
(`units`; empty when compressed: they are not read). -/
structure Debug where
  present : Bool
  compressed : Bool
  units : List CU
  deriving Repr

/-- The header of the unit at `off` of `d` (`.debug_info` or
`.debug_line`): its `unit_length` (4 bytes, or `0xffffffff` and 8) and
2-byte version, from 2 to 5; with the length, the size of the length
field and whether it is the 64-bit format. The unit must hold at least
`minBody v w64` bytes after its length field (its fixed header fields). -/
def unitHeader (what : String) (d : ByteArray) (off : Nat) (minBody : Nat → Bool → Nat) :
    Except String (Nat × Nat × Nat × Bool) := do
  let some l32 := readLE d off 4 | throw s!"a truncated unit header in {what}"
  let (len, hdr, w64) ← if l32 == 0xffffffff then
      match readLE d (off + 4) 8 with
      | some l => pure (l, 12, true)
      | none => throw s!"a truncated unit header in {what}"
    else if l32 ≥ 0xfffffff0 then throw s!"a reserved unit length in {what}"
    else pure (l32, 4, false)
  unless len ≥ 2 do throw s!"a unit too short for its version in {what}"
  if off + hdr + len > d.size then throw s!"a unit that overruns {what}"
  let some v := readLE d (off + hdr) 2 | throw s!"a truncated unit header in {what}"
  unless 2 ≤ v && v ≤ 5 do throw s!"a unit of DWARF version {v} in {what}, not 2 to 5"
  unless len ≥ minBody v w64 do throw s!"a unit too short for its header in {what}"
  return (v, len, hdr, w64)

/-- The fixed fields of a `.debug_info` unit header after its length:
version, (DWARF 5) unit type, address size and the abbreviation offset. -/
def infoMin (v : Nat) (w64 : Bool) : Nat := 2 + (if v == 5 then 2 else 1) + (if w64 then 8 else 4)

/-- The fixed fields of a `.debug_line` header after its length up to
`header_length`: version, (DWARF 5) address and segment selector sizes,
and `header_length`. -/
def lineMin (v : Nat) (w64 : Bool) : Nat := 2 + (if v == 5 then 2 else 0) + (if w64 then 8 else 4)

/-- A relocation of a relocatable object's debug section: its type, its
symbol's index, and its addend. -/
structure Rel where
  type : Nat
  sym : Nat
  addend : Nat
  deriving Repr

/-- The relocation tables of a relocatable object for its section
`target` (its index): offset ↦ relocation, from the `SHT_RELA` sections
whose `sh_info` names it, with the symbol table they link. Empty for a
file that is not relocatable. A `SHT_REL` table for it, a table whose
size is not a multiple of its 24-byte entries, a link that is not a
symbol table, or two relocations of one offset, are errors; a
relocation is interpreted only where a field it applies to is read
(`fieldAt`). -/
def relocsFor (b : ByteArray) (secs : Array Section) (target : Nat) :
    Except String (Std.HashMap Nat Rel × ByteArray) := do
  unless UnitRecord.elfType b == some 1 do return ({}, .empty)
  let mut out : Std.HashMap Nat Rel := {}
  let mut symtab : Option ByteArray := none
  for s in secs do
    unless (s.type == 4 || s.type == 9) && s.info == target do continue
    if s.type == 9 then throw s!"a SHT_REL relocation section {s.name} for a debug section, which this reader does not read"
    unless s.entsize == 24 && s.data.size % 24 == 0 do throw s!"the relocation section {s.name} does not have whole 24-byte entries"
    let some st := secs[s.link]? | throw "a relocation section whose symbol table is out of range"
    unless st.type == 2 do throw s!"the relocation section {s.name} does not link a symbol table"
    unless st.entsize == 24 && st.data.size % 24 == 0 do throw s!"the symbol table {st.name} does not have whole 24-byte entries"
    if let some t := symtab then
      unless t == st.data do throw "two relocation sections for one debug section with different symbol tables"
    symtab := some st.data
    for k in [0:s.data.size / 24] do
      let e := k * 24
      let some off := readLE s.data e 8 | throw "a truncated relocation"
      let some inf := readLE s.data (e + 8) 8 | throw "a truncated relocation"
      let some add := readLE s.data (e + 16) 8 | throw "a truncated relocation"
      if out.contains off then throw "two relocations of one field of a debug section"
      out := out.insert off { type := inf % 2 ^ 32, sym := inf / 2 ^ 32, addend := add }
  return (out, symtab.getD .empty)

/-- The relocation context of a section: its relocations, its symbol
table, and the sections (for a symbol's section). -/
structure Relocs where
  rel : Std.HashMap Nat Rel := {}
  symtab : ByteArray := .empty
  secs : Array Section := #[]

/-- The value of the `n`-byte field (4 or 8) at `off` of a section, as
an offset into the section named `into`: with a relocation, the value
of its symbol, which must be defined in `into`, plus its nonnegative
addend, for `R_X86_64_32` (10) on a 4-byte field and `R_X86_64_64` (1)
on an 8-byte one, fitting the field; without, the field's bytes. -/
def fieldAt (d : ByteArray) (r : Relocs) (off n : Nat) (into : String) : Except String Nat := do
  match r.rel.get? off with
  | none =>
    let some v := readLE d off n | throw "a truncated attribute"
    pure v
  | some x =>
    unless (n == 4 && x.type == 10) || (n == 8 && x.type == 1) do
      throw s!"a relocation of type {x.type} on a {n}-byte field of a debug section, which this reader does not apply"
    if x.addend ≥ 2 ^ 63 then throw "a negative addend in a debug section's relocation"
    let some sv := readLE r.symtab (x.sym * 24 + 8) 8 | throw "a relocation's symbol is outside its symbol table"
    let some shndx := readLE r.symtab (x.sym * 24 + 6) 2 | throw "a relocation's symbol is outside its symbol table"
    -- A local section symbol (`STT_SECTION`, `STB_LOCAL`), as GNU `as`
    -- writes for these offsets: its value is fixed, where another
    -- symbol's could be bound elsewhere by the link.
    let some stInfo := readLE r.symtab (x.sym * 24 + 4) 1 | throw "a relocation's symbol is outside its symbol table"
    unless stInfo == 3 do throw "a relocation of a debug section's offset against a symbol that is not a local section symbol"
    -- A reserved index (`SHN_XINDEX` among them, whose index is in
    -- `SHT_SYMTAB_SHNDX`) is not read.
    if shndx ≥ 0xff00 then throw "a relocation's symbol has a reserved section index, which this reader does not read"
    unless (r.secs[shndx]?.map (·.name)) == some into do
      throw s!"a relocation of a debug section's offset into {into} against a symbol of another section"
    let v := sv + x.addend
    if v ≥ 2 ^ (8 * n) then throw "a relocated offset that does not fit its field"
    pure v

/-- DWARF attribute codes the root entry reader reads, and the tag of a
compilation unit's root. -/
def atName : Nat := 0x03
def atStmtList : Nat := 0x10
def atCompDir : Nat := 0x1b
def tagCompileUnit : Nat := 0x11

/-- The root entry of the unit at `off` of `.debug_info` `info`, through
the abbreviation table `abv`: its name, compilation directory and
statement list offset, read with the forms GNU `as` 2.41 writes for a
compilation unit (`addr`, `data1`, `data2`, `data4`, `data8`, `udata`,
`sdata`, `string`, `strp`, `line_strp`, `sec_offset`, `flag`,
`flag_present`; `DW_AT_stmt_list` as `data4`, `data8` or `sec_offset`);
any other form in it is an error, and so is a root that is not a
`DW_TAG_compile_unit`. `r` relocates the fields of a relocatable object
(`fieldAt`). -/
def rootEntry (info abv str lineStr : ByteArray) (r : Relocs) (off : Nat) :
    Except String (CU × Option Nat × Nat) := do
  let (v, len, hdr, w64) ← unitHeader ".debug_info" info off infoMin
  let osz := if w64 then 8 else 4
  -- The header after the version: DWARF 5 `unit_type`, `address_size`,
  -- `debug_abbrev_offset`; DWARF 2 to 4 `debug_abbrev_offset`,
  -- `address_size`.
  let base := off + hdr + 2
  let (abOff, asz, dieOff) ← if v == 5 then do
      let some ut := readLE info base 1 | throw "a truncated unit header in .debug_info"
      unless ut == 1 do throw s!"a unit of type {ut} in .debug_info, not a compilation unit"
      let some asz := readLE info (base + 1) 1 | throw "a truncated unit header in .debug_info"
      let ab ← fieldAt info r (base + 2) osz ".debug_abbrev"
      pure (ab, asz, base + 2 + osz)
    else do
      let ab ← fieldAt info r base osz ".debug_abbrev"
      let some asz := readLE info (base + osz) 1 | throw "a truncated unit header in .debug_info"
      pure (ab, asz, base + osz + 1)
  let next := off + hdr + len
  if dieOff ≥ next then throw "a compilation unit without a root entry in .debug_info"
  let (code, p0) ← uleb info dieOff
  if code == 0 then throw "a compilation unit without a root entry in .debug_info"
  -- The abbreviation of the root entry's code.
  let mut a := abOff
  let mut found : Option Nat := none
  while found.isNone do
    let (c, a1) ← uleb abv a
    if c == 0 then break
    let (tag, a2) ← uleb abv a1
    if c == code then
      unless tag == tagCompileUnit do throw s!"the root entry of a unit in .debug_info has tag {tag}, not DW_TAG_compile_unit"
      found := some (a2 + 1); break
    -- Skip its attribute specifications (each pair advances `q`).
    let mut q := a2 + 1
    repeat
      let (atr, q1) ← uleb abv q
      let (fm, q2) ← uleb abv q1
      q := q2
      if fm == 0x21 then q ← lebEnd abv q
      if atr == 0 && fm == 0 then break
    a := q
  let some specs := found | throw s!"the root entry's abbreviation {code} is not in .debug_abbrev"
  let mut q := specs
  let mut p := p0
  if p > next then throw "the root entry overruns its compilation unit"
  let mut name : Option String := none
  let mut dir : Option String := none
  let mut stmt : Option Nat := none
  repeat
    let (atr, q1) ← uleb abv q
    let (fm, q2) ← uleb abv q1
    q := q2
    if atr == 0 && fm == 0 then break
    -- The value's size and, for the attributes read, the value.
    let isStmt := atr == atStmtList
    let (sz, val) : Nat × Option (Except String (Sum Nat (Option String))) ← match fm with
      | 0x01 => pure (asz, none)                                   -- addr
      | 0x0b => pure (1, none) | 0x05 => pure (2, none)              -- data1, data2
      -- data4 and data8: a DWARF 2 or 3 statement list offset, of the
      -- unit's offset size (DWARF 4 and 5 give it `sec_offset`).
      | 0x06 => pure (4, if isStmt then some (if v ≤ 3 && !w64 then .inl <$> fieldAt info r p 4 ".debug_line" else .error "a data4 statement list outside 32-bit DWARF 2 or 3") else none)
      | 0x07 => pure (8, if isStmt then some (if v ≤ 3 && w64 then .inl <$> fieldAt info r p 8 ".debug_line" else .error "a data8 statement list outside 64-bit DWARF 2 or 3") else none)
      | 0x0c => pure (1, none)                                     -- flag
      | 0x19 => do                                                 -- flag_present (DWARF 4 and 5)
        unless v ≥ 4 do throw s!"a DW_FORM_flag_present attribute in a DWARF {v} unit"
        pure (0, none)
      | 0x0f | 0x0d => do                                          -- udata, sdata
        let p' ← lebEnd info p
        pure (p' - p, none)
      | 0x08 => do                                                 -- string
        let (s, n) ← strAt info p
        pure (n + 1, some (.ok (.inr s)))
      | 0x0e => pure (osz, some (do                                -- strp
          let o ← fieldAt info r p osz ".debug_str"
          return .inr (← strAt str o).1))
      | 0x1f => do                                                 -- line_strp (DWARF 5)
        unless v ≥ 5 do throw s!"a DW_FORM_line_strp attribute in a DWARF {v} unit"
        pure (osz, some (do
          let o ← fieldAt info r p osz ".debug_line_str"
          return .inr (← strAt lineStr o).1))
      | 0x17 => do                                                 -- sec_offset (DWARF 4 and 5)
        unless v ≥ 4 do throw s!"a DW_FORM_sec_offset attribute in a DWARF {v} unit"
        pure (osz, some (.inl <$> fieldAt info r p osz ".debug_line"))
      | _ => throw s!"the root entry of a compilation unit has an attribute of form {fm}, which this reader does not read"
    if p + sz > next then throw "the root entry overruns its compilation unit"
    if atr == atName || atr == atCompDir || isStmt then
      if let some x := val then
        match ← x, atr with
        | .inr s, 0x03 => name := s
        | .inr s, 0x1b => dir := s
        | .inl n, 0x10 => stmt := some n
        | _, _ => throw s!"the root entry's attribute {atr} has a form of the wrong class"
      else throw s!"the root entry's attribute {atr} has form {fm}, which this reader does not read for it"
    p := p + sz
  return ({ version := v, name, compDir := dir, lineVersion := none }, stmt, next)

/-- The sections whose contents this reader reads, by name, each of
which a file may hold once (`read`). -/
def readNames : List String :=
  [".debug_info", ".debug_abbrev", ".debug_str", ".debug_line_str", ".debug_line"]

/-- The debug sections of the ELF file `b` (`Debug`). A compressed
section of a debug family is reported (`compressed`) before anything
else is read. A file with two sections of one name this reader reads
(`ld -r --unique`) is refused: which one a unit's offsets name would not
be known. So is one with a debug contribution the reader does not read
in place of those: a GNU link-once or LTO debug section, or another
section whose name begins `.debug_info` or `.debug_line` (`.dwo` ones,
say), whose compilation units or line programs it would miss. -/
def read (b : ByteArray) : Except String Debug := do
  let secs ← sections b
  let isDebug (s : Section) := debugFamilies.any (bytesStartWith s.raw)
  let compressed := secs.any fun s => (isDebug s && s.flags &&& shfCompressed != 0) ||
    bytesStartWith s.raw ".zdebug_"
  let present := secs.any fun s => [".debug_info", ".debug_line", ".zdebug_info", ".zdebug_line"].contains s.name
  if compressed then return { present, compressed, units := [] }
  for s in secs do
    let other := bytesStartWith s.raw ".gnu.linkonce.w" || bytesStartWith s.raw ".gnu.debuglto_" ||
      ((bytesStartWith s.raw ".debug_info" || bytesStartWith s.raw ".debug_line") && !readNames.contains s.name)
    -- GNU `as` 2.41 writes the zlib-gnu envelope (`ZLIB`, the 8-byte
    -- size, a zlib stream) into link-once and LTO debug sections it does
    -- not rename. Such a section is refused here in any case; bytes that
    -- look like the envelope (plain text can) only add that it may be
    -- compressed, so that decompressing it is not taken for the remedy.
    let envelope := s.data.size ≥ 14 && bytesStartWith s.data "ZLIB" &&
      s.data[12]! &&& 0x0f == 8 && (s.data[12]!.toNat * 256 + s.data[13]!.toNat) % 31 == 0
    let maybe := if envelope then "; it may be compressed in the zlib-gnu envelope, and is refused decompressed too" else ""
    if other then
      throw s!"a debug section {repr (String.fromUTF8? s.raw |>.getD "(not UTF-8)")} that this reader does not read (it enumerates compilation units in .debug_info alone, following their statement lists into .debug_line){maybe}"
  for n in readNames do
    if (secs.filter (·.name == n)).size > 1 then
      throw s!"two sections named {n}, which this reader does not tell apart"
  let find (n : String) : Option (Nat × Section) :=
    (secs.zipIdx.find? (·.1.name == n)).map fun (s, i) => (i, s)
  let some (ii, info) := find ".debug_info" | return { present, compressed, units := [] }
  let abv := (find ".debug_abbrev").map (·.2.data) |>.getD ByteArray.empty
  let str := (find ".debug_str").map (·.2.data) |>.getD ByteArray.empty
  let lineStr := (find ".debug_line_str").map (·.2.data) |>.getD ByteArray.empty
  let line := (find ".debug_line").map (·.2.data) |>.getD ByteArray.empty
  let (rel, symtab) ← relocsFor b secs ii
  let r : Relocs := { rel, symtab, secs }
  let mut off := 0
  let mut out : Array CU := #[]
  -- Each unit advances `off` (by at least its 6-byte header).
  while off < info.data.size do
    let (cu, stmt, next) ← rootEntry info.data abv str lineStr r off
    -- Its line program's version, through `DW_AT_stmt_list`.
    let lv ← match stmt with
      | none => pure none
      | some o => do
        let (v, len, hdr, w64) ← unitHeader ".debug_line" line o lineMin
        -- Its prologue (up to the line rows, which are not read) lies in
        -- the unit: `header_length` counts from after itself.
        let hlOff := o + hdr + 2 + (if v == 5 then 2 else 0)
        let some hl := readLE line hlOff (if w64 then 8 else 4) | throw "a truncated line program header"
        if hlOff + (if w64 then 8 else 4) + hl > o + hdr + len then throw "a line program header that overruns its unit"
        pure (some v)
    out := out.push { cu with lineVersion := lv }
    off := next
  return { present, compressed, units := out.toList }

/-- What a C unit's record and compiled object say its debug sections
are: the unit, for the messages (`what`); its compilation unit's name and
directory (`name`, `dir`); whether it has one (`present`: a debug level
above 0 and code, so a file table); and its DWARF version. -/
structure Expect where
  what : String
  name : String
  dir : String
  present : Bool
  version : Nat
  deriving BEq, Repr

/-- The expectation of the unit with record `r` whose compiled object's
file table is `files` (`Expect`): GNU `as` 2.41 names the compilation
unit after `.file 0` under DWARF 5 (`CUnit.file0Asm`: the source path as
given, mapped, `CUnit.debugUnitName`), else after the table's first
name; its directory is the record's (`Record.compDir`). -/
def expectOf (r : UnitRecord.Record) (files : List String) : Expect :=
  { what := r.path,
    name := if r.dwarfVersion == 5 then CUnit.debugUnitName r.debugMaps r.path else files.headD "",
    dir := r.compDir,
    present := r.debugLevel > 0 && !files.isEmpty,
    version := r.dwarfVersion }

/-- The verdict on the debug sections `d` of `file` holding the C units
`us` (one entry per occurrence of a unit's record), or why they are
refused; `some note` when the sections are absent though a unit expected
them, in an image. `input` is set for an input of the checked link (an
object, an `ld -r` object or an archive member), whose debug sections
must be present when a unit expects them; `exclusive` for one holding
exactly one unit record, whose debug sections are then exactly its
unit's: present only if it expects them, and every compilation unit its.
In an image, or an input with several records, other compilation units
may be present.

Compressed debug sections are refused whenever there are units to
check: they are not read (docs/COMPLETENESS.md, #990). Units are grouped
by the pair (unit name, compilation directory); a group whose units
differ in whether they expect a compilation unit, or in the DWARF
version they expect, is refused as ambiguous. A group of `k` units
expecting one needs at least `k` compilation units of its pair (exactly
`k` when `exclusive`), each with the recorded version in its header and
in its line program's; a group expecting none has no compilation unit
of its pair. -/
def verdict (file : String) (d : Debug) (us : List Expect) (input exclusive : Bool) :
    Except String (Option String) := do
  if us.isEmpty then return none
  if d.compressed then
    let how := if input then "rebuild it without -gz or -Wa,--compress-debug-sections, or decompress it with objcopy --decompress-debug-sections"
      else "link it without -Wl,--compress-debug-sections, or check an uncompressed copy (objcopy --decompress-debug-sections)"
    throw s!"lean-cc: {file}: its debug sections are compressed, which the debug-section check does not read (not supported yet: {how}; a GNU link-once or LTO debug section is refused once decompressed too)"
  let want := us.filter (·.present)
  if !d.present then
    match want.head? with
    | none => return none
    | some u =>
      if input then
        throw s!"lean-cc: {file}: the unit {u.what} records DWARF {u.version} debug information, but {file} has no .debug_info or .debug_line section (they were not assembled, or were removed, as lean-cc leaves them)"
      return some s!"lean-cc: {file}: no .debug_info or .debug_line section, though the unit {u.what} records DWARF {u.version} debug information, so no DWARF version is checked"
  if exclusive && want.isEmpty then
    throw s!"lean-cc: {file}: it has a .debug_info or .debug_line section, but its one unit {", ".intercalate (us.map (·.what))} records no debug information (debug level 0, or no code)"
  for u in us do
    let grp := us.filter fun v => v.name == u.name && v.dir == u.dir
    if grp.any fun v => v.present != u.present || (u.present && v.version != u.version) then
      throw s!"lean-cc: {file}: two units, {u.what} and another, name the compilation unit {repr u.name} in {repr u.dir} with different debug settings, so its debug sections cannot be told apart"
    let ms := d.units.filter fun c => c.name == some u.name && c.compDir == some u.dir
    if u.present then
      if ms.length < grp.length || (exclusive && ms.length != grp.length) then
        let hint := if input && !exclusive then " (a partial link that removed a unit's debug information, as `ld -r --gc-sections` may, is refused: link its objects directly)" else ""
        throw s!"lean-cc: {file}: {grp.length} of its units, {u.what} among them, record DWARF {u.version} debug information, but {file} has {ms.length} compilation units named {repr u.name} in {repr u.dir}{hint}"
      for c in ms do
        unless c.version == u.version && c.lineVersion == some u.version do
          throw s!"lean-cc: {file}: the unit {u.what} records DWARF version {u.version}, but {file} has a compilation unit named {repr u.name} in {repr u.dir} of version {c.version}, {match c.lineVersion with | some l => s!"with a line table of version {l}" | none => "with no DW_AT_stmt_list (no line table)"}"
    else if !ms.isEmpty then
      throw s!"lean-cc: {file}: the unit {u.what} records no debug information (debug level 0, or no code), but {file} has a compilation unit named {repr u.name} in {repr u.dir}"
  if exclusive then
    let ours := d.units.filter fun c => want.any fun u => c.name == some u.name && c.compDir == some u.dir
    unless ours.length == d.units.length do
      throw s!"lean-cc: {file}: it has a compilation unit that is not its lean-cc unit's ({", ".intercalate (us.map (·.what))}), whose debug information an input of one unit record holds alone"
  return none

end Driver.DebugRead
