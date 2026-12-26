/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.CUnit
import VerifiedCCSpec.Target.X64.LineRows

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
* The line programs of the compilation units of a checked unit's pair
  whose sequences' address ranges meet its code (`lineRanges`) are
  decoded and must hold exactly the units' line rows
  (D2e0, `verdict`, `lineRanges`, `lineProg`, `linesProblem`;
  `VerifiedCCSpec/Target/X64/LineRows.lean`).
* Compressed debug sections (`SHF_COMPRESSED`, or a `.zdebug_` name) are
  refused with their own verdict: this reader does not decompress
  (docs/COMPLETENESS.md).
-/

namespace Driver.DebugRead

open Driver.UnitRecord (readLE isElf cstrAt)

/-- A section of an ELF file: its name, `sh_type`, `sh_flags`, `sh_link`,
`sh_info`, `sh_entsize` and bytes (empty for `SHT_NULL` and
`SHT_NOBITS`, and for a section this reader does not read: only the
debug sections, relocation sections, symbol tables and string tables
are copied). -/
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
section of a debug family, a relocation table (`SHT_RELA`, `SHT_REL`), a symbol
table, or a string table (`SHT_STRTAB`, for the symbol names). -/
def kept (raw : ByteArray) (ty : Nat) : Bool :=
  debugFamilies.any (bytesStartWith raw) || ty == 4 || ty == 9 || ty == 2 || ty == 3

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
  /-- The offset of its line program in `.debug_line` (`DW_AT_stmt_list`). -/
  stmt : Option Nat := none
  deriving BEq, Repr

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

/-- The bytes an x86-64 relocation of type `t` is taken to write, for
the relocations of a line program decoded in full (`lineProg`; a program
only scanned has its relocations judged by `scanAddr` alone): 4 for `R_X86_64_32`,
`32S` and `PC32` (10, 11, 2), 2 for `R_X86_64_16` and `PC16` (12, 13),
1 for `R_X86_64_8` and `PC8` (14, 15), and for every other type 8, this
reader's fallback for a type it does not list, not that type's width
(`R_X86_64_NONE` writes nothing, a TLS descriptor two words): such a relocation in the 7 bytes before a line program
refuses it, a completeness limit (docs/DRIVER.md, *The line rows*). -/
def relWidth (t : Nat) : Nat :=
  if t == 10 || t == 11 || t == 2 then 4
  else if t == 12 || t == 13 then 2
  else if t == 14 || t == 15 then 1
  else 8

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
table, the sections (for a symbol's section), and whether every field
read through it must be relocated (`obj`: the `.debug_info` of a
relocatable object, `fieldAt`). -/
structure Relocs where
  rel : Std.HashMap Nat Rel := {}
  symtab : ByteArray := .empty
  secs : Array Section := #[]
  obj : Bool := false

/-- The value of the `n`-byte field (4 or 8) at `off` of a section, as
an offset into the section named `into`: with a relocation, the value
of its symbol, which must be defined in `into`, plus its nonnegative
addend, for `R_X86_64_32` (10) on a 4-byte field and `R_X86_64_64` (1)
on an 8-byte one, fitting the field; without, the field's bytes, except
where `r.obj` requires a relocation. In a relocatable object, GNU `as`
relocates every offset into another debug section, and a field without
one would be read here as the input has it but left as it is by the
link, which moves the section it points into (issue #1662): such a
field is refused. -/
def fieldAt (d : ByteArray) (r : Relocs) (off n : Nat) (into : String) : Except String Nat := do
  match r.rel.get? off with
  | none =>
    if r.obj then
      throw s!"an unrelocated offset into {into} in a relocatable object's .debug_info, which a link would not adjust as it moves {into}"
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

/-! ### The line programs (D2e0)

A compilation unit's line program, read in two ways (docs/TRUST.md,
*The line rows read back*):

* `lineRanges` scans a program of the checked pair, of any producer,
  for the address ranges of its sequences: it interprets the opcodes
  that set or advance the address (`DW_LNE_set_address`, through
  `scanAddr`, the special opcodes, `advance_pc`, `const_add_pc`,
  `fixed_advance_pc`), steps over the other standard opcodes by the
  header's operand counts and the other extended ones by their length,
  and fails on a header or opcode it cannot step over (and on a header
  that does not give exactly one operation per instruction). It decides
  ownership (`verdict`): a
  sequence's range runs from the lowest of its addresses (where it emits
  a row, is set by `DW_LNE_set_address`, or ends) to past the highest
  row or explicit address, or up to its end, which is exclusive; it
  meets our code when that range overlaps it (conservatively: across a
  gap between its addresses too; an empty range, a sequence of only its
  end, meets nothing); a compilation unit none of whose
  sequences meets our code's placements is taken for another's and
  not compared, which a misplaced table of ours would be too; the
  placements of our code are each needed to have their table.
* `lineProg` decodes one that does in full, by the DWARF state machine
  (DWARF 5 section 6.2; DWARF 2 to 4 the same, with their own file
  tables). Only what GNU `as` 2.41 writes for a lean-cc unit is read:
  any other opcode, form, header value or relocation is refused rather
  than modelled. -/

/-- The signed LEB128 at `off` of `d`, within 64 bits (a tenth byte is
`0x00` or `0x7f`, the sign's extension), and the offset after it. -/
def sleb (d : ByteArray) (off : Nat) : Except String (Int × Nat) := do
  let mut v : Nat := 0
  let mut shift := 0
  let mut i := off
  for k in [0:10] do
    let some c := readLE d i 1 | throw "a truncated LEB128 number"
    if k == 9 && c != 0 && c != 0x7f then throw "a signed LEB128 number outside 64 bits"
    v := v + (c % 128) * 2 ^ shift
    i := i + 1
    shift := shift + 7
    if c < 128 then
      let x : Int := if c &&& 0x40 != 0 then (v : Int) - 2 ^ shift else v
      if x < -(2 ^ 63) || x ≥ 2 ^ 63 then throw "a signed LEB128 number outside 64 bits"
      return (x, i)
  throw "a LEB128 number longer than ten bytes"

/-- A decoded row of a line program: its address, file, line and column.
Its other registers keep their initial values, since the opcodes that
set them are refused: `is_stmt` is true (the header's default must be),
and the discriminator, ISA, `basic_block`, `prologue_end` and
`epilogue_begin` are unset. -/
structure LineRow where
  addr : Nat
  file : Nat
  line : Nat
  column : Nat
  deriving BEq, Repr

/-- A sequence of a line program: the address its one
`DW_LNE_set_address` sets (`start`), its rows, and the address of its
`DW_LNE_end_sequence` (the end of the code it covers). -/
structure LineSeq where
  start : Nat
  rows : List LineRow
  endAddr : Nat
  deriving BEq, Repr

/-- A file table entry: its directory (`none` for directory 0, the
compilation directory; `some none` for a directory whose name is not
UTF-8) and its name (`none` if not UTF-8). -/
structure FileEnt where
  dir : Option (Option String)
  name : Option String
  deriving BEq, Repr

/-- A compilation directory `cd` as GNU `as` 2.41 holds it for its
directory table: without one trailing `/` (`/w//` is `/w/`, `/` is
empty). -/
def asDirBase (cd : String) : String :=
  if cd.endsWith "/" then (cd.dropEnd 1).toString else cd

/-- The DWARF 5 directory 0 GNU `as` 2.41 writes for the compilation
directory `cd` (`.file 0`'s): `asDirBase cd`, or `cd` itself when that
is empty (`/` stays `/`, the empty name stays empty). -/
def asDir0 (cd : String) : String :=
  if (asDirBase cd).isEmpty then cd else asDirBase cd

/-- The file table entry GNU `as` 2.41 writes, in a line table of
version `v`, for the `.file` name `n` of a unit whose compilation
directory is `cd` (`FileEnt`: `none` for directory 0): `n` is split
after its last `/`, its directory part without that `/` (`sub//a.c`
gives `sub/` and `a.c`); a name with no `/`, or whose directory part is
then empty (`/a.c`), stays whole in directory 0; under DWARF 5 a
directory part that is `asDirBase cd` is directory 0 (`/w/a.c` in `/w`
or `/w/` gives `a.c` there, `./a.c` in `.` too), and every other one,
`..` and `.` among them, is a directory entry of its own. Nothing is
normalised: tests/debug/run.sh checks each shape against `as` (*the
file entries*). -/
def asFileEnt (v : Nat) (cd n : String) : FileEnt :=
  let cs := n.toList
  match (List.range cs.length).reverse.find? (fun i => cs[i]? == some '/') with
  | none => { dir := none, name := some n }
  | some i =>
    let d := String.ofList (cs.take i)
    let b := String.ofList (cs.drop (i + 1))
    if d.isEmpty then { dir := none, name := some n }
    else if v == 5 && d == asDirBase cd then { dir := none, name := some b }
    else { dir := some (some d), name := some b }

/-- A decoded line program: its version, its DWARF 5 directory 0
(`none` before DWARF 5), its file table by number (`none` for a number
with no entry; under DWARF 2 to 4 number 0 has none), and its
sequences. -/
structure LineProg where
  version : Nat
  dir0 : Option (Option String)
  files : Array (Option FileEnt)
  seqs : List LineSeq
  deriving BEq, Repr

/-- The standard opcodes' operand counts, opcodes 1 to 12 (DWARF 5
table 6.2's `standard_opcode_lengths`). -/
def stdOpcodeLengths : List Nat := [0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1]

/-- The sources of a file's line programs: `.debug_line`, the string
sections its DWARF 5 file tables name, the relocations of `.debug_line`
in a relocatable object (`r`), and whether the file is relocatable. -/
structure LineSrc where
  line : ByteArray := .empty
  str : ByteArray := .empty
  lineStr : ByteArray := .empty
  r : Relocs := {}
  rel : Bool := false

/-- The fields of a line program's header up to its opcode lengths:
its version, whether it is 64-bit, the offsets of its fields after
`header_length` and of its first opcode, the end of its unit, its
minimum instruction length, line base, line range, opcode base and
standard opcodes' operand counts, and its `default_is_stmt` byte and
maximum operations per instruction (1 before DWARF 4). -/
structure LineHdr where
  v : Nat
  w64 : Bool
  fields : Nat
  progStart : Nat
  unitEnd : Nat
  minInst : Nat
  lineBase : Int
  lineRange : Nat
  opBase : Nat
  lens : List Nat
  defStmt : Nat
  maxOps : Nat

/-- The header of the line program at `o` of `d` (`LineHdr`), without
judging its values, its fields up to the opcode lengths within the
header (`header_length`). -/
def lineHdr (d : ByteArray) (o : Nat) : Except String LineHdr := do
  let (v, len, hdr, w64) ← unitHeader ".debug_line" d o lineMin
  let osz := if w64 then 8 else 4
  let unitEnd := o + hdr + len
  let base := o + hdr + 2
  let byte (q : Nat) : Except String Nat := match readLE d q 1 with
    | some x => pure x
    | none => throw "a truncated line program header"
  let hlOff ← if v == 5 then do
      let asz ← byte base
      let seg ← byte (base + 1)
      unless asz == 8 && seg == 0 do throw s!"a line program with address size {asz} and segment selector size {seg}, not 8 and 0"
      pure (base + 2)
    else pure base
  let some hl := readLE d hlOff osz | throw "a truncated line program header"
  let p := hlOff + osz
  let progStart := p + hl
  if progStart > unitEnd then throw "a line program header that overruns its unit"
  -- The fields up to the opcode lengths lie in the header: each is read
  -- within it.
  let hbyte (q : Nat) : Except String Nat :=
    if q < progStart then byte q else throw "a line program header whose fields overrun its header_length"
  let minInst ← hbyte p
  let (maxOps, q) ← if v ≥ 4 then do pure (← hbyte (p + 1), p + 2) else pure (1, p + 1)
  let defStmt ← hbyte q
  let lb0 ← hbyte (q + 1)
  let lineRange ← hbyte (q + 2)
  let opBase ← hbyte (q + 3)
  if lineRange == 0 then throw "a line program with line range 0"
  if opBase == 0 then throw "a line program with opcode base 0"
  let lens ← (List.range (opBase - 1)).mapM fun i => hbyte (q + 4 + i)
  return { v, w64, fields := q + 4 + (opBase - 1), progStart, unitEnd, minInst,
           lineBase := if lb0 ≥ 128 then (lb0 : Int) - 256 else lb0, lineRange, opBase, lens, defStmt, maxOps }

/-- The address a `DW_LNE_set_address` operand at `q` gives, for the
scan, of any producer: in a linked file its 8 bytes, except that 0 is
`none` (unresolved) unless `zero`, a classification convention, not a
finding of provenance: GNU `ld` resolves the address of discarded code
to 0, and when no placement of ours is at 0 an explicit 0 is taken for
that, apart from the line machine's initial 0 (`lineRanges`); in a
relocatable
object the `.text` offset its relocation gives, by any `R_X86_64_64`
against any symbol defined in `.text` (its value plus the signed
addend), and `none` when that is not one (no relocation, another type,
another section's symbol, or an offset outside 64 bits): nothing of
ours. The strict rules of a lean-cc unit's own program are `lineProg`'s. -/
def scanAddr (s : LineSrc) (zero : Bool) (q : Nat) : Except String (Option Nat) := do
  if !s.rel then
    let some a := readLE s.line q 8 | throw "a truncated line program"
    return if a == 0 && !zero then none else some a
  let some x := s.r.rel.get? q | return none
  unless x.type == 1 do return none
  let some shndx := readLE s.r.symtab (x.sym * 24 + 6) 2 | throw "a relocation's symbol is outside its symbol table"
  let some sv := readLE s.r.symtab (x.sym * 24 + 8) 8 | throw "a relocation's symbol is outside its symbol table"
  if shndx ≥ 0xff00 || (s.r.secs[shndx]?.map (·.name)) != some ".text" then return none
  let add : Int := if x.addend ≥ 2 ^ 63 then (x.addend : Int) - 2 ^ 64 else (x.addend : Int)
  let v : Int := (sv : Int) + add
  return if v < 0 || v ≥ 2 ^ 64 then none else some v.toNat

/-- The scan's refusal of a sequence with both resolved and unresolved
addresses (`lineRanges`). -/
def mixedMsg : String :=
  "a line program sequence with both resolved and unresolved addresses (unresolved: in an object, an address for which the scan finds no .text offset, as an R_X86_64_64 against a symbol of .text whose value and addend give one; in a linked file, an explicit address 0)"

/-- The address ranges of the sequences of the line program at `o`, of
any producer: for each sequence, `some (lo, hi)`, the half-open range
from the lowest of its addresses to past the highest, when each of them
is known, `none` when none is. Its addresses are those at which it
emits a row or is set by `DW_LNE_set_address`, each standing for its
byte (`[a, a + 1)`), and the one at which it ends, which is exclusive
(the range reaches it, not past it). A sequence of only its end has an
empty range, which meets no code (`verdict`). The address register starts at 0, which in
an image or other linked file is the address 0 and in a relocatable
object is no section's (unknown, as is an address a
`DW_LNE_set_address` gives that is not one of our code's, `scanAddr`:
`zero` is whether an explicit 0 can be), and the opcodes that advance
it advance a known address. A sequence with
known and unknown ones is refused, and so is a program that overruns
its unit. -/
def lineRanges (s : LineSrc) (zero : Bool) (o : Nat) : Except String (List (Option (Nat × Nat))) := do
  let h ← lineHdr s.line o
  let d := s.line
  -- The address arithmetic below is of one operation per instruction.
  unless h.maxOps == 1 do
    throw s!"a line program with {h.maxOps} operations per instruction, which the scan does not read (only one, as on x86-64)"
  let start : Option Nat := if s.rel then none else some 0
  let mut q := h.progStart
  let mut out : Array (Option (Nat × Nat)) := #[]
  let mut addr := start
  let mut lo := 0
  let mut hi := 0
  let mut known := false
  let mut unknown := false
  let mut open_ := false
  while q < h.unitEnd do
    let some op := readLE d q 1 | throw "a truncated line program"
    q := q + 1
    open_ := true
    -- Whether this opcode emits a row, or ends its sequence, at `addr`
    -- (after its own advance).
    let mut emits := false
    let mut ends := false
    if op ≥ h.opBase then
      addr := addr.map (· + h.minInst * ((op - h.opBase) / h.lineRange))
      emits := true
    else if op == 0 then
      let (elen, q1) ← uleb d q
      if elen == 0 || q1 + elen > h.unitEnd then throw "an extended opcode that overruns its line program"
      let some sub := readLE d q1 1 | throw "a truncated line program"
      -- An explicit `DW_LNE_set_address` target is an address of its
      -- sequence too, whether or not a row is emitted there.
      if sub == 2 then
        unless elen == 9 do throw "a DW_LNE_set_address whose operand is not 8 bytes, which the scan does not read"
        addr ← scanAddr s zero (q1 + 1)
        emits := true
      if sub == 1 then
        emits := true
        ends := true
      q := q1 + elen
    else if op == 1 then
      emits := true
    else if op == 2 then
      let (x, q') ← uleb d q
      addr := addr.map (· + h.minInst * x); q := q'
    else if op == 8 then
      addr := addr.map (· + h.minInst * ((255 - h.opBase) / h.lineRange))
    else if op == 9 then
      let some x := readLE d q 2 | throw "a truncated line program"
      addr := addr.map (· + x); q := q + 2
    else
      for _ in [0:h.lens[op - 1]!] do q ← lebEnd d q
    -- Its operands lie in the unit.
    if q > h.unitEnd then throw "an opcode that overruns its line program"
    -- (`emits`: a row, the end, or an explicit address: a row's or an
    -- explicit address's byte, `[a, a + 1)`, or up to the end, `a`.)
    if emits then
      match addr with
      | some a =>
        let top := if ends then a else a + 1
        if known then
          lo := min lo a
          hi := max hi top
        else
          lo := a
          hi := top
        known := true
      | none => unknown := true
    if ends then
      if known && unknown then throw mixedMsg
      out := out.push (if known then some (lo, hi) else none)
      addr := start; known := false; unknown := false; open_ := false
  unless q == h.unitEnd do throw "a line program that overruns its unit"
  if open_ then
    if known && unknown then throw mixedMsg
    out := out.push (if known then some (lo, hi) else none)
  return out.toList

/-- The line program at offset `o` of `.debug_line`, decoded in full
(see the section's documentation). The header must be GNU `as` 2.41's:
minimum instruction length 1, one operation per instruction (DWARF 4
and 5), `default_is_stmt` 1, line base -5, line range 14, opcode base
10 under DWARF 2 and 13 under 3 to 5, the standard operand counts; under
DWARF 5 the directory format `DW_LNCT_path` alone and the file format
`DW_LNCT_path` then `DW_LNCT_directory_index` (a path as `string`,
`strp` or `line_strp`, an index as `udata`, `data1` or `data2`), with a
directory 0; under DWARF 2 to 4 each file's time and size 0. The
opcodes read are those `as` writes: the special opcodes,
`DW_LNS_copy`, `advance_pc`, `advance_line`, `set_file`,
`const_add_pc` and `fixed_advance_pc` (not `set_column`: lean-cc writes
column 0, the initial one, so `as` writes none), and `DW_LNE_end_sequence` and
`set_address`. Every other opcode is refused. Each sequence begins with
its one `DW_LNE_set_address` (after one `DW_LNS_set_file`, which `as`
writes first when the first row's file is not 1) and ends with
`DW_LNE_end_sequence`, and the last one ends the unit. In a relocatable object, every
`DW_LNE_set_address` must be relocated (`R_X86_64_64`) against the
section symbol of `.text`, every `strp` or `line_strp` against its
string section, and every relocation of the unit's bytes must be one of
these. -/
def lineProg (s : LineSrc) (o : Nat) : Except String LineProg := do
  let h ← lineHdr s.line o
  let d := s.line
  let v := h.v
  let osz := if h.w64 then 8 else 4
  unless h.minInst == 1 do throw s!"a line program with minimum instruction length {h.minInst}, not 1"
  unless h.maxOps == 1 do throw s!"a line program with {h.maxOps} operations per instruction, not 1"
  unless h.defStmt == 1 do throw s!"a line program whose default_is_stmt is {h.defStmt}, not 1"
  unless h.lineBase == -5 && h.lineRange == 14 do
    throw s!"a line program with line base {h.lineBase} and line range {h.lineRange}, not -5 and 14"
  let wantBase := if v == 2 then 10 else 13
  unless h.opBase == wantBase do throw s!"a line program of version {v} with opcode base {h.opBase}, not {wantBase}"
  unless h.lens == stdOpcodeLengths.take (h.opBase - 1) do
    throw "a line program with nonstandard operand counts of its standard opcodes"
  -- The relocated fields read, each of which must carry its relocation
  -- in a relocatable object.
  let mut used : Array Nat := #[]
  let byte (q : Nat) : Except String Nat := match readLE d q 1 with
    | some x => pure x
    | none => throw "a truncated line program header"
  let mut p := h.fields
  let mut files : Array (Option FileEnt) := #[]
  let mut dir0 : Option (Option String) := none
  if v == 5 then
    -- A path in the form `pf` at `q`, with the offset after it.
    let path (pf q : Nat) : Except String (Option String × Nat × Option Nat) := do
      match pf with
      | 0x08 =>
        let (x, n) ← strAt d q
        if q + n + 1 > h.progStart then throw "a line program header whose file table overruns its header_length"
        pure (x, q + n + 1, none)
      | 0x0e | 0x1f =>
        if q + osz > h.progStart then throw "a line program header whose file table overruns its header_length"
        if s.rel && !s.r.rel.contains q then throw "an unrelocated string offset in a relocatable object's file table"
        let into := if pf == 0x0e then ".debug_str" else ".debug_line_str"
        let off ← fieldAt d s.r q osz into
        pure ((← strAt (if pf == 0x0e then s.str else s.lineStr) off).1, q + osz, some q)
      | _ => throw s!"a line program file table path of form {pf}, which this reader does not read"
    -- The directory format: `DW_LNCT_path` alone.
    unless (← byte p) == 1 do throw "a line program directory format that is not DW_LNCT_path alone"
    let (c1, p1) ← uleb d (p + 1)
    let (dpf, p2) ← uleb d p1
    unless c1 == 1 do throw s!"a line program directory format of content type {c1}, which this reader does not read"
    unless [0x08, 0x0e, 0x1f].contains dpf do throw s!"a line program file table path of form {dpf}, which this reader does not read"
    let (nd, p3) ← uleb d p2
    if nd == 0 then throw "a DWARF 5 line program without directory 0"
    p := p3
    let mut dirs : Array (Option String) := #[]
    for _ in [0:nd] do
      let (x, p', u) ← path dpf p
      if let some k := u then used := used.push k
      dirs := dirs.push x; p := p'
    dir0 := some dirs[0]!
    -- The file format: `DW_LNCT_path`, then `DW_LNCT_directory_index`.
    unless (← byte p) == 2 do throw "a line program file format that is not DW_LNCT_path then DW_LNCT_directory_index"
    let (c2, q1) ← uleb d (p + 1)
    let (fpf, q2) ← uleb d q1
    let (c3, q3) ← uleb d q2
    let (dif, q4) ← uleb d q3
    unless c2 == 1 && c3 == 2 do throw s!"a line program file format of content types {c2} and {c3}, not DW_LNCT_path then DW_LNCT_directory_index"
    unless [0x08, 0x0e, 0x1f].contains fpf do throw s!"a line program file table path of form {fpf}, which this reader does not read"
    unless [0x0f, 0x0b, 0x05].contains dif do throw s!"a line program file table directory index of form {dif}, which this reader does not read"
    let (nf, q5) ← uleb d q4
    p := q5
    for _ in [0:nf] do
      let (x, p', u) ← path fpf p
      if let some k := u then used := used.push k
      p := p'
      let di ← match dif with
        | 0x0f => do let (y, p'') ← uleb d p; p := p''; pure y
        | 0x0b => do let y ← byte p; p := p + 1; pure y
        | 0x05 => do
          let some y := readLE d p 2 | throw "a truncated line program header"
          p := p + 2; pure y
        | _ => throw s!"a line program file table directory index of form {dif}, which this reader does not read"
      unless di < nd do throw "a line program file entry whose directory is out of range"
      files := files.push (some { dir := if di == 0 then none else some dirs[di]!, name := x })
  else
    let mut dirs : Array (Option String) := #[]
    repeat
      let (x, len) ← strAt d p
      p := p + len + 1
      if p > h.progStart then throw "a line program header whose file table overruns its header_length"
      if len == 0 then break
      dirs := dirs.push x
    files := #[none]
    repeat
      let (x, len) ← strAt d p
      p := p + len + 1
      if p > h.progStart then throw "a line program header whose file table overruns its header_length"
      if len == 0 then break
      let (di, q1) ← uleb d p
      let (tm, q2) ← uleb d q1
      let (sz, q3) ← uleb d q2
      p := q3
      unless tm == 0 && sz == 0 do throw "a line program file entry with a time or size, which GNU as does not write"
      let dir ← if di == 0 then pure none else match dirs[di - 1]? with
        | some y => pure (some y)
        | none => throw "a line program file entry whose directory is out of range"
      files := files.push (some { dir, name := x })
  unless p == h.progStart do throw "a line program header whose length is not that of its fields"
  -- The state machine.
  let mut seqs : Array LineSeq := #[]
  let mut rows : Array LineRow := #[]
  let mut inSeq := false
  -- Whether the sequence to come has had its one `DW_LNS_set_file`.
  let mut preFile := false
  let mut start := 0
  let mut addr := 0
  let mut file := 1
  let mut line : Int := 1
  -- `DW_LNS_set_column` is refused: lean-cc's `.loc` lines give column 0.
  let col := 0
  let mut q := h.progStart
  let row (addr file : Nat) (line : Int) (col : Nat) : Except String LineRow := do
    if line < 0 then throw "a line program row with a negative line"
    if addr ≥ 2 ^ 64 then throw "a line program row past the end of the address space"
    return { addr, file, line := line.toNat, column := col }
  while q < h.unitEnd do
    let some op := readLE d q 1 | throw "a truncated line program"
    let setAddr := op == 0 && readLE d (q + 1) 1 == some 9 && readLE d (q + 2) 1 == some 2
    -- GNU as writes a `DW_LNS_set_file` before the `DW_LNE_set_address`
    -- when the first row's file is not 1; nothing else comes before it.
    if !inSeq && !setAddr && (op != 4 || preFile) then throw "a line program sequence that does not begin with DW_LNE_set_address (after at most one DW_LNS_set_file)"
    if !inSeq && op == 4 then preFile := true
    q := q + 1
    if op ≥ h.opBase then
      let adj := op - h.opBase
      addr := addr + adj / h.lineRange
      line := line + h.lineBase + ((adj % h.lineRange : Nat) : Int)
      rows := rows.push (← row addr file line col)
    else if op == 0 then
      let (elen, q1) ← uleb d q
      if elen == 0 || q1 + elen > h.unitEnd then throw "an extended opcode that overruns its line program"
      let some sub := readLE d q1 1 | throw "a truncated line program"
      match sub with
      | 1 =>
        unless elen == 1 do throw "a DW_LNE_end_sequence with operands"
        let _ ← row addr file line col
        seqs := seqs.push { start, rows := rows.toList, endAddr := addr }
        rows := #[]; inSeq := false; addr := 0; file := 1; line := 1
      | 2 =>
        unless elen == 9 do throw "a DW_LNE_set_address whose operand is not 8 bytes"
        if inSeq then throw "a second DW_LNE_set_address in one sequence"
        if s.rel && !s.r.rel.contains (q1 + 1) then
          throw "an unrelocated DW_LNE_set_address in a relocatable object"
        if s.rel then used := used.push (q1 + 1)
        addr ← fieldAt d s.r (q1 + 1) 8 ".text"
        start := addr; inSeq := true; preFile := false
      | _ => throw s!"the extended line opcode {sub}, which this reader does not read"
      q := q1 + elen
    else
      match op with
      | 1 => rows := rows.push (← row addr file line col)
      | 2 => let (x, q') ← uleb d q; addr := addr + x; q := q'
      | 3 => let (x, q') ← sleb d q; line := line + x; q := q'
      | 4 => let (x, q') ← uleb d q; file := x; q := q'
      | 8 => addr := addr + (255 - h.opBase) / h.lineRange
      | 9 =>
        let some x := readLE d q 2 | throw "a truncated line program"
        addr := addr + x; q := q + 2
      | _ => throw s!"the standard line opcode {op}, which this reader does not read"
    -- Its operands lie in the unit.
    if q > h.unitEnd then throw "an opcode that overruns its line program"
  unless q == h.unitEnd do throw "a line program that overruns its unit"
  if inSeq || preFile then throw "a line program whose last sequence has no DW_LNE_end_sequence"
  -- Every relocation that writes any of the unit's bytes is one read
  -- here, at the field it read: one starting up to 7 bytes before the
  -- unit (8 bytes is this reader's fallback width for a type `relWidth`
  -- does not list) is refused too.
  if s.rel then
    for k in [o - 7 : h.unitEnd] do
      let some x := s.r.rel.get? k | continue
      let w := relWidth x.type
      if k + w > o && !used.contains k then
        throw s!"a relocation at offset {k} of .debug_line that applies to no field this reader relocates"
  return { version := v, dir0, files, seqs := seqs.toList }

/-- What a file's debug sections hold: whether it has `.debug_info` or
`.debug_line` at all, compressed or not (`present`), whether a debug
section is compressed (`compressed`), and its compilation units
(`units`; empty when compressed: they are not read), with what their
line programs are decoded from and the file's symbols (for the
placement of our units' code, `verdict`). -/
structure Debug where
  present : Bool
  compressed : Bool
  units : List CU
  /-- What its line programs are decoded from (`lineProg`). -/
  src : LineSrc := {}
  /-- The values of its defined symbols, by name (`symbolValues`). -/
  syms : Std.HashMap String (List Nat) := {}
  /-- How many of its sections are named `.text` (in a relocatable
  object, the section of our code's offsets). -/
  texts : Nat := 0

/-- The values of the defined symbols of the file's symbol table
(`SHT_SYMTAB`), by name: those in a section (not undefined, not of a
reserved index), and in a relocatable object only those in `.text`, so
that each is a `.text` offset. A file without a symbol table has none;
one with two is refused. -/
def symbolValues (b : ByteArray) (secs : Array Section) : Except String (Std.HashMap String (List Nat)) := do
  let tabs := secs.filter (·.type == 2)
  if tabs.size > 1 then throw "two symbol tables, which this reader does not tell apart"
  let some st := tabs[0]? | return {}
  unless st.entsize == 24 && st.data.size % 24 == 0 do throw s!"the symbol table {st.name} does not have whole 24-byte entries"
  let some strs := secs[st.link]? | throw "a symbol table whose string table is out of range"
  unless strs.type == 3 do throw "a symbol table that does not link a string table"
  let rel := UnitRecord.elfType b == some 1
  let mut out : Std.HashMap String (List Nat) := {}
  for k in [0:st.data.size / 24] do
    let e := k * 24
    let some nm := readLE st.data e 4 | throw "a truncated symbol"
    let some shndx := readLE st.data (e + 6) 2 | throw "a truncated symbol"
    let some v := readLE st.data (e + 8) 8 | throw "a truncated symbol"
    if shndx == 0 || shndx ≥ 0xff00 then continue
    if rel && (secs[shndx]?.map (·.name)) != some ".text" then continue
    let some n := (← strAt strs.data nm).1 | continue
    out := out.insert n (v :: (out.getD n []))
  return out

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
  -- In a relocatable object, every offset the root entries give into
  -- another section must be relocated (`fieldAt`).
  let r : Relocs := { rel, symtab, secs, obj := UnitRecord.elfType b == some 1 }
  -- The line programs' sources: `.debug_line` with its own relocations.
  let lr ← match secs.zipIdx.find? (·.1.name == ".debug_line") with
    | some (_, li) => do
      let (lrel, lsym) ← relocsFor b secs li
      pure ({ rel := lrel, symtab := lsym, secs } : Relocs)
    | none => pure {}
  let src : LineSrc := { line, str, lineStr, r := lr, rel := UnitRecord.elfType b == some 1 }
  let syms ← symbolValues b secs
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
        -- Its prologue (up to the line rows, which `verdict` reads for
        -- our units alone, `lineProg`) lies in the unit:
        -- `header_length` counts from after itself.
        let hlOff := o + hdr + 2 + (if v == 5 then 2 else 0)
        let some hl := readLE line hlOff (if w64 then 8 else 4) | throw "a truncated line program header"
        if hlOff + (if w64 then 8 else 4) + hl > o + hdr + len then throw "a line program header that overruns its unit"
        pure (some v)
    out := out.push { cu with lineVersion := lv, stmt }
    off := next
  return { present, compressed, units := out.toList, src, syms,
           texts := (secs.filter (·.name == ".text")).size }

/-- The line rows a compiled unit's line program must hold
(`VerifiedCCSpec/Target/X64/LineRows.lean`): the label at the start of
its `.text` section (`anchor`, whose symbol places the code), the rows
of `.text` (`LineRows.textRows`) and its size, and the program's file
table (`Program.files`, numbered from 1). -/
structure Lines where
  anchor : String
  rows : List VerifiedCC.Target.X64.LineRows.Row
  size : Nat
  files : List String
  deriving BEq, Repr

/-- What a C unit's record and compiled object say its debug sections
are: the unit, for the messages (`what`); its compilation unit's name and
directory (`name`, `dir`); whether it has one (`present`: a debug level
above 0 and code, so a file table); its DWARF version; and its line rows
(`lines`; `none` when the model gives none, which a unit that has a
compilation unit is refused for). -/
structure Expect where
  what : String
  name : String
  dir : String
  present : Bool
  version : Nat
  lines : Option Lines := none
  deriving BEq, Repr

/-- The line rows of a compiled unit (`Lines`): its `.text` section's
start label (`ObjSection.start` of its code section) and model rows. -/
def linesOf (o : VerifiedCC.Backend.X64.Object) : Option Lines := do
  let t ← o.sections.find? (·.kind == .text)
  let (rows, size) ← VerifiedCC.Target.X64.LineRows.textRows o
  return { anchor := t.start, rows, size, files := o.asm.files }

/-- The expectation of the unit with record `r` whose compiled object's
file table is `files` (`Expect`): GNU `as` 2.41 names the compilation
unit after `.file 0` under DWARF 5 (`CUnit.file0Asm`: the source path as
given, mapped, `CUnit.debugUnitName`), else after the table's first
name; its directory is the record's (`Record.compDir`). -/
def expectOf (r : UnitRecord.Record) (o : VerifiedCC.Backend.X64.Object) : Expect :=
  let files := o.asm.files
  { what := r.path,
    name := if r.dwarfVersion == 5 then CUnit.debugUnitName r.debugMaps r.path else files.headD "",
    dir := r.compDir,
    present := r.debugLevel > 0 && !files.isEmpty,
    version := r.dwarfVersion,
    lines := if r.debugLevel > 0 && !files.isEmpty then linesOf o else none }

/-- An address, in hexadecimal, for the messages. -/
def hexAddr (a : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 a)

/-- Why the decoded line program `p` of a compilation unit of the unit
`u`, compiled in `cd`, whose one sequence `q` starts at `start`, does not
hold exactly the unit's line rows `l`, if it does not: the rows must be
the model's at `start` plus their offsets (with their files, lines and
columns), the sequence must end at `start` plus the code's size, the
file table must hold, for each file number a row uses, exactly the
entry GNU `as` 2.41 writes for the model's file (`asFileEnt`: the same
directory and name strings), and under DWARF 5 its directory 0 must be
exactly the one `as` writes for `cd` (`asDir0`). -/
def linesProblem (p : LineProg) (q : LineSeq) (start : Nat) (cd : String) (l : Lines) : Option String :=
  let want := l.rows.map fun r => ({ addr := start + r.off, file := r.file, line := r.line, column := r.column } : LineRow)
  if q.rows != want then
    let bad := (q.rows.zip want).find? (fun (a, b) => a != b)
    some (match bad with
      | some (a, b) => s!"its row at {hexAddr a.addr} (file {a.file}, line {a.line}, column {a.column}) is not the model's (at {hexAddr b.addr}: file {b.file}, line {b.line}, column {b.column})"
      | none => s!"it has {q.rows.length} rows where the model has {want.length}")
  else if q.endAddr != start + l.size then
    some s!"its sequence ends at {hexAddr q.endAddr}, not at the end of the unit's code ({hexAddr (start + l.size)})"
  else if p.version == 5 && p.dir0 != some (some (asDir0 cd)) then
    some s!"its directory 0 is {repr p.dir0.join}, not {repr (asDir0 cd)}, which GNU as writes for the compilation directory {repr cd}"
  else
    (l.rows.map (·.file)).eraseDups.findSome? fun f =>
      let got := p.files[f]?.join
      let model := if f == 0 then none else (l.files[f - 1]?).map (asFileEnt p.version cd)
      if model.isSome && got == model then none
      else
        let entStr (e : Option FileEnt) : String := match e with
          | none => "no entry"
          | some e => s!"{match e.dir with | none => "directory 0" | some d => s!"directory {repr d}"}, name {repr e.name}"
        some s!"its file {f} is {entStr got}, not {entStr model}, the entry GNU as writes for the model's {repr (if f == 0 then none else l.files[f - 1]?)}"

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
of its pair.

The line rows (D2e0), once per group (at its first unit): a relocatable
object with two sections named `.text` is refused (our code's offsets
are `.text`'s); a unit expecting a compilation unit needs a model of its
line rows (`Expect.lines`), and its code's start label must have as many
symbols in the file as the unit has occurrences (in an object, at
`.text` offsets; in an image, at addresses), its placements, all
distinct. Each compilation unit of the pair has its line program
scanned, whatever its producer, for its sequences' ranges
(`lineRanges`: the half-open range of the addresses at which a sequence
emits a row or is set by `DW_LNE_set_address`, up to where it ends; by
convention an explicit address 0 in
an image is unresolved, as GNU `ld`'s for discarded code, unless a
placement is at 0). One whose sequences meet none of the group's code is taken for another producer's (a frozen
unit's, say; a misplaced table of ours would be taken so too, and its
placement then has no table): refused in an exclusive input, else not
decoded and not compared. One that meets it is decoded
in full (`lineProg`, which refuses whatever GNU `as` does not write) and
must have one sequence, starting at a placement no other compilation
unit has claimed, holding exactly that unit's rows there
(`linesProblem`). Every placement must be claimed. -/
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
  for (u, i) in us.zipIdx do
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
      -- The line rows (D2e0), over the group, once: at its first unit.
      if us.findIdx? (fun v => v.name == u.name && v.dir == u.dir) == some i then
        -- In a relocatable object our code's offsets are `.text`'s, and
        -- which of two sections of that name one is would not be known.
        if d.src.rel && d.texts > 1 then
          throw s!"lean-cc: {file}: it has {d.texts} sections named .text (`ld -r --unique`), which the line-row check does not tell apart, so the line rows of {u.what} cannot be placed; link its objects directly"
        -- Each unit of the group with its placements.
        let mut owners : Array (Nat × Expect × Lines) := #[]
        for v in grp.eraseDups do
          let some l := v.lines
            | throw s!"lean-cc: {file}: the unit {v.what} has no model of its line rows (its program has no one .text section, or a .loc not directly before an instruction), so its line table cannot be checked"
          let as := d.syms.getD l.anchor []
          let k := (us.filter (· == v)).length
          unless as.length == k do
            throw s!"lean-cc: {file}: the unit {v.what} occurs {k} times, but its code's label {l.anchor} has {as.length} symbols in {file}{if input then " at .text offsets" else ""}, so its line rows cannot be placed"
          for a in as do
            if owners.any (·.1 == a) then
              throw s!"lean-cc: {file}: two placements of lean-cc code at {hexAddr a} (the label {l.anchor}), so its line rows cannot be placed"
            owners := owners.push (a, v, l)
        let touches (r : Option (Nat × Nat)) : Bool := match r with
          | some (lo, hi) => owners.any fun (a, _, l) => lo < hi && lo < a + l.size && a < hi
          | none => false
        let mut covered : Array Nat := #[]
        for c in ms do
          let some o := c.stmt | continue
          let what := s!"the line table of the compilation unit named {repr u.name} in {repr u.dir}"
          -- Whether it touches the group's code: any producer's program
          -- is scanned for its sequences' ranges first.
          let rs ← match lineRanges d.src (owners.any (·.1 == 0)) o with
            | .ok rs => pure rs
            | .error e => throw s!"lean-cc: {file}: {what} cannot be read: {e}"
          unless rs.any touches do
            if exclusive then
              throw s!"lean-cc: {file}: {what} is not at its unit's code (no sequence of it covers the code's placement)"
            continue
          let p ← match lineProg d.src o with
            | .ok p => pure p
            | .error e => throw s!"lean-cc: {file}: {what}, at its unit's code, cannot be read: {e}"
          let [q] := p.seqs
            | throw s!"lean-cc: {file}: {what}, at its unit's code, has {p.seqs.length} sequences, not one"
          let some (a, v, l) := owners.toList.find? (·.1 == q.start)
            | throw s!"lean-cc: {file}: {what} has a sequence from {hexAddr q.start}, which overlaps its unit's code but is not at a placement of it"
          if covered.count a ≥ (owners.filter (·.1 == a)).size then
            throw s!"lean-cc: {file}: a second line table, of a compilation unit named {repr u.name} in {repr u.dir}, for the unit {v.what}'s code at {hexAddr a}"
          if let some why := linesProblem p q a u.dir l then
            throw s!"lean-cc: {file}: the line table of the unit {v.what} (its code at {hexAddr a}) does not hold its line rows: {why}"
          covered := covered.push a
        for (a, v, l) in owners do
          unless covered.contains a do
            throw s!"lean-cc: {file}: no line table of a compilation unit named {repr u.name} in {repr u.dir} holds the line rows of the unit {v.what} at its code ({l.anchor} at {hexAddr a})"
    else if !ms.isEmpty then
      throw s!"lean-cc: {file}: the unit {u.what} records no debug information (debug level 0, or no code), but {file} has a compilation unit named {repr u.name} in {repr u.dir}"
  if exclusive then
    let ours := d.units.filter fun c => want.any fun u => c.name == some u.name && c.compDir == some u.dir
    unless ours.length == d.units.length do
      throw s!"lean-cc: {file}: it has a compilation unit that is not its lean-cc unit's ({", ".intercalate (us.map (·.what))}), whose debug information an input of one unit record holds alone"
  return none

end Driver.DebugRead
