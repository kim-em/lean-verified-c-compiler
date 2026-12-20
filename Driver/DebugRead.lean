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
`sh_info` and bytes (empty for `SHT_NOBITS`). -/
structure Section where
  name : String
  type : Nat
  flags : Nat
  link : Nat
  info : Nat
  data : ByteArray

/-- `SHF_COMPRESSED` (gABI). -/
def shfCompressed : Nat := 0x800

/-- The sections of the ELF file `b` (64-bit, little-endian), in header
order, with extended section numbering as `UnitRecord.elfScan` reads it. -/
def sections (b : ByteArray) : Except String (Array Section) := do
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
  let hdr (i : Nat) : Except String (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
    let h := shoff + i * shentsize
    let some nm := readLE b h 4 | throw "a truncated section header"
    let some ty := readLE b (h + 4) 4 | throw "a truncated section header"
    let some fl := readLE b (h + 8) 8 | throw "a truncated section header"
    let some off := readLE b (h + 24) 8 | throw "a truncated section header"
    let some sz := readLE b (h + 32) 8 | throw "a truncated section header"
    let some lk := readLE b (h + 40) 4 | throw "a truncated section header"
    let some inf := readLE b (h + 44) 4 | throw "a truncated section header"
    pure (nm, ty, fl, off, sz, lk, inf)
  let (_, _, _, stroff, strsz, _, _) ← hdr shstrndx
  if stroff + strsz > b.size then throw "the section name table is outside the file"
  let mut out : Array Section := #[]
  for i in List.range shnum do
    let (nm, ty, fl, off, sz, lk, inf) ← hdr i
    let name := if nm < strsz then cstrAt b (stroff + nm) else ""
    let data ← if ty == 8 then pure ByteArray.empty else do
      if off + sz > b.size then throw s!"the section {name} is outside the file"
      pure (b.extract off (off + sz))
    out := out.push { name, type := ty, flags := fl, link := lk, info := inf, data }
  return out

/-- The unsigned LEB128 at `off` of `d` and the offset after it. -/
def uleb (d : ByteArray) (off : Nat) : Except String (Nat × Nat) := do
  let mut v := 0
  let mut shift := 0
  let mut i := off
  for _ in List.range 10 do
    let some c := readLE d i 1 | throw "a truncated LEB128 number"
    v := v + (c % 128) * 2 ^ shift
    i := i + 1
    if c < 128 then return (v, i)
    shift := shift + 7
  throw "a LEB128 number longer than 64 bits"

/-- The NUL-terminated string at `off` of `d`, if it ends in `d`. -/
def strAt (d : ByteArray) (off : Nat) : Except String String := do
  let mut i := off
  let mut out : Array UInt8 := #[]
  while i < d.size && d.get! i != 0 do
    out := out.push (d.get! i); i := i + 1
  unless i < d.size do throw "a string that is not terminated in its section"
  match String.fromUTF8? ⟨out⟩ with
  | some s => pure s
  | none => throw "a string that is not UTF-8"

/-- A compilation unit of `.debug_info`: its header version, its root
entry's name and compilation directory (`none` without the attribute),
and the version of its line program's header (`none` without
`DW_AT_stmt_list`). -/
structure CU where
  version : Nat
  name : Option String
  compDir : Option String
  lineVersion : Option Nat
  deriving BEq, Repr

/-- What a file's debug sections hold: whether it has `.debug_info` or
`.debug_line` at all (`present`), whether a debug section is compressed
(`compressed`), and its compilation units (`units`; empty when
compressed: they are not read). -/
structure Debug where
  present : Bool
  compressed : Bool
  units : List CU
  deriving Repr

/-- The version of the unit header at `off` of `d` (`.debug_info` or
`.debug_line`): its `unit_length` (4 bytes, or `0xffffffff` and 8), its
2-byte version, from 2 to 5; with the header's size and whether it is
the 64-bit format. -/
def unitHeader (what : String) (d : ByteArray) (off : Nat) : Except String (Nat × Nat × Nat × Bool) := do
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
  return (v, len, hdr, w64)

/-- The relocated value of the `n`-byte field at `off` of a section whose
relocations are `rel` (offset ↦ value, `relocsFor`), else the field's
bytes. -/
def fieldAt (d : ByteArray) (rel : Std.HashMap Nat Nat) (off n : Nat) : Except String Nat := do
  match rel.get? off with
  | some v => pure v
  | none =>
    let some v := readLE d off n | throw "a truncated attribute"
    pure v

/-- DWARF attribute codes and forms the root entry reader knows. -/
def atName : Nat := 0x03
def atStmtList : Nat := 0x10
def atCompDir : Nat := 0x1b

/-- The root entry of the unit at `off` of `.debug_info` `info`, through
the abbreviation table `abv`: its name, compilation directory and
statement list offset, read with the forms GNU `as` 2.41 writes for a
compilation unit (`addr`, `data1`, `data2`, `data4`, `data8`, `udata`,
`sdata`, `string`, `strp`, `line_strp`, `sec_offset`, `flag`,
`flag_present`); any other form in it is an error. `rel` relocates the
fields of a relocatable object (`relocsFor`). -/
def rootEntry (info abv str lineStr : ByteArray) (rel : Std.HashMap Nat Nat) (off : Nat) :
    Except String (CU × Option Nat × Nat) := do
  let (v, len, hdr, w64) ← unitHeader ".debug_info" info off
  let osz := if w64 then 8 else 4
  -- The header after the version: DWARF 5 `unit_type`, `address_size`,
  -- `debug_abbrev_offset`; DWARF 2 to 4 `debug_abbrev_offset`,
  -- `address_size`.
  let base := off + hdr + 2
  let (abOff, asz, dieOff) ← if v == 5 then do
      let some ut := readLE info base 1 | throw "a truncated unit header in .debug_info"
      unless ut == 1 do throw s!"a unit of type {ut} in .debug_info, not a compilation unit"
      let some asz := readLE info (base + 1) 1 | throw "a truncated unit header in .debug_info"
      let ab ← fieldAt info rel (base + 2) osz
      pure (ab, asz, base + 2 + osz)
    else do
      let ab ← fieldAt info rel base osz
      let some asz := readLE info (base + osz) 1 | throw "a truncated unit header in .debug_info"
      pure (ab, asz, base + osz + 1)
  let next := off + hdr + len
  let (code, p0) ← uleb info dieOff
  if code == 0 then throw "a compilation unit without a root entry in .debug_info"
  -- The abbreviation of the root entry's code.
  let mut a := abOff
  let mut found : Option Nat := none
  for _ in List.range abv.size do
    let (c, a1) ← uleb abv a
    if c == 0 then break
    let (_, a2) ← uleb abv a1
    if c == code then found := some (a2 + 1); break
    -- Skip its attribute specifications.
    let mut q := a2 + 1
    for _ in List.range abv.size do
      let (atr, q1) ← uleb abv q
      let (fm, q2) ← uleb abv q1
      q := q2
      if fm == 0x21 then q := (← uleb abv q).2
      if atr == 0 && fm == 0 then break
    a := q
  let some specs := found | throw s!"the root entry's abbreviation {code} is not in .debug_abbrev"
  let mut q := specs
  let mut p := p0
  let mut name : Option String := none
  let mut dir : Option String := none
  let mut stmt : Option Nat := none
  for _ in List.range abv.size do
    let (atr, q1) ← uleb abv q
    let (fm, q2) ← uleb abv q1
    q := q2
    if atr == 0 && fm == 0 then break
    -- The value's size and, for the attributes read, the value.
    let (sz, val) : Nat × Option (Except String (Sum Nat String)) ← match fm with
      | 0x01 => pure (asz, none)                                   -- addr
      | 0x0b => pure (1, none) | 0x05 => pure (2, none)              -- data1, data2
      | 0x06 => pure (4, some (.inl <$> fieldAt info rel p 4))       -- data4
      | 0x07 => pure (8, none)                                     -- data8
      | 0x0c => pure (1, none) | 0x19 => pure (0, none)              -- flag, flag_present
      | 0x0f | 0x0d => do                                          -- udata, sdata
        let (_, p') ← uleb info p
        pure (p' - p, none)
      | 0x08 => do                                                 -- string
        let s ← strAt info p
        pure (s.utf8ByteSize + 1, some (.ok (.inr s)))
      | 0x0e => pure (osz, some (do                                -- strp
          let o ← fieldAt info rel p osz
          return .inr (← strAt str o)))
      | 0x1f => pure (osz, some (do                                -- line_strp
          let o ← fieldAt info rel p osz
          return .inr (← strAt lineStr o)))
      | 0x17 => pure (osz, some (.inl <$> fieldAt info rel p osz))   -- sec_offset
      | _ => throw s!"the root entry of a compilation unit has an attribute of form {fm}, which this reader does not read"
    if p + sz > next then throw "the root entry overruns its compilation unit"
    if atr == atName || atr == atCompDir || atr == atStmtList then
      if let some r := val then
        match ← r, atr with
        | .inr s, 0x03 => name := some s
        | .inr s, 0x1b => dir := some s
        | .inl n, 0x10 => stmt := some n
        | _, _ => throw s!"the root entry's attribute {atr} has a form of the wrong class"
      else throw s!"the root entry's attribute {atr} has form {fm}, which this reader does not read for it"
    p := p + sz
  return ({ version := v, name, compDir := dir, lineVersion := none }, stmt, next)

/-- The relocations of a relocatable object's section `target` (its
index), from the `SHT_RELA` sections whose `sh_info` names it: offset ↦
the symbol's value plus the addend, for `R_X86_64_64` (1) and
`R_X86_64_32` (10). Empty for a file that is not relocatable. Any other
relocation type in such a section is an error. -/
def relocsFor (b : ByteArray) (secs : Array Section) (target : Nat) : Except String (Std.HashMap Nat Nat) := do
  unless UnitRecord.elfType b == some 1 do return {}
  let mut out : Std.HashMap Nat Nat := {}
  for s in secs do
    unless s.type == 4 && s.info == target do continue
    let some symtab := secs[s.link]? | throw "a relocation section whose symbol table is out of range"
    for k in List.range (s.data.size / 24) do
      let e := k * 24
      let some off := readLE s.data e 8 | throw "a truncated relocation"
      let some inf := readLE s.data (e + 8) 8 | throw "a truncated relocation"
      let some add := readLE s.data (e + 16) 8 | throw "a truncated relocation"
      let ty := inf % 2 ^ 32
      let sym := inf / 2 ^ 32
      unless ty == 1 || ty == 10 do throw s!"a relocation of type {ty} in a debug section, which this reader does not apply"
      let some sv := readLE symtab.data (sym * 24 + 8) 8 | throw "a relocation's symbol is outside its symbol table"
      -- An addend is signed; these offsets are nonnegative.
      if add ≥ 2 ^ 63 then throw "a negative addend in a debug section's relocation"
      out := out.insert off (sv + add)
  return out

/-- The debug sections of the ELF file `b` (`Debug`). -/
def read (b : ByteArray) : Except String Debug := do
  let secs ← sections b
  let isDebug (n : String) := n.startsWith ".debug_" || n.startsWith ".zdebug_"
  let compressed := secs.any fun s => (isDebug s.name && s.flags &&& shfCompressed != 0) || s.name.startsWith ".zdebug_"
  let present := secs.any fun s => s.name == ".debug_info" || s.name == ".debug_line" ||
    s.name == ".zdebug_info" || s.name == ".zdebug_line"
  if compressed then return { present, compressed, units := [] }
  let find (n : String) : Option (Nat × Section) :=
    (secs.zipIdx.find? (·.1.name == n)).map fun (s, i) => (i, s)
  let some (ii, info) := find ".debug_info" | return { present, compressed, units := [] }
  let abv := (find ".debug_abbrev").map (·.2.data) |>.getD ByteArray.empty
  let str := (find ".debug_str").map (·.2.data) |>.getD ByteArray.empty
  let lineStr := (find ".debug_line_str").map (·.2.data) |>.getD ByteArray.empty
  let line := (find ".debug_line").map (·.2.data) |>.getD ByteArray.empty
  let rel ← relocsFor b secs ii
  let mut off := 0
  let mut out : Array CU := #[]
  -- Each unit advances `off` by at least 6 bytes.
  for _ in List.range info.data.size do
    if off ≥ info.data.size then break
    let (cu, stmt, next) ← rootEntry info.data abv str lineStr rel off
    -- Its line program's version, through `DW_AT_stmt_list`.
    let lv ← match stmt with
      | none => pure none
      | some o => do
        let (v, _, _, _) ← unitHeader ".debug_line" line o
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
`us`, or why they are refused; `some note` when there are no debug
sections to give a verdict on. `object` is set for a relocatable input
of the checked link that holds exactly the units `us` (one unit record):
its debug sections are then exactly theirs, present when one expects
them and absent otherwise, and each compilation unit is one of theirs;
in an image (or an object with several records, `ld -r`) other units'
compilation units may be present, and none at all is "no debug
information", which gives no version verdict.

A unit expecting debug sections has a compilation unit of its name and
directory, and every such one has its DWARF version in its header and in
its line program's; one expecting none has no compilation unit of its
name and directory. Two units of one name and directory with different
versions are refused as ambiguous. Compressed debug sections are refused
when a unit has a debug level above 0, or for an object: they are not
read (docs/COMPLETENESS.md). -/
def verdict (file : String) (d : Debug) (us : List Expect) (object : Bool) : Except String (Option String) := do
  if us.isEmpty then return none
  if d.compressed then
    if object || us.any (·.present) then
      throw s!"lean-cc: {file}: its debug sections are compressed, which the debug-section check does not read (not supported yet: link without --compress-debug-sections or -gz)"
    return none
  if !d.present then
    match us.find? (·.present) with
    | none => return none
    | some u =>
      if object then
        throw s!"lean-cc: {file}: the unit {u.what} records DWARF {u.version} debug information, but {file} has no debug sections (it was assembled otherwise than lean-cc assembles it)"
      return some s!"lean-cc: {file}: no debug information (the unit {u.what} was compiled with it, at DWARF {u.version}; the link or a later step removed it)"
  for u in us do
    if us.any fun v => v.name == u.name && v.dir == u.dir && v.present != u.present || (v.present && u.present && v.name == u.name && v.dir == u.dir && v.version != u.version) then
      throw s!"lean-cc: {file}: two units, {u.what} and another, name the compilation unit {repr u.name} in {repr u.dir} with different debug settings, so its debug sections cannot be told apart"
    let ms := d.units.filter fun c => c.name == some u.name && c.compDir == some u.dir
    if u.present then
      if ms.isEmpty then
        throw s!"lean-cc: {file}: the unit {u.what} records DWARF {u.version} debug information, but {file} has no compilation unit named {repr u.name} in {repr u.dir}"
      for c in ms do
        unless c.version == u.version && c.lineVersion == some u.version do
          throw s!"lean-cc: {file}: the unit {u.what} records DWARF version {u.version}, but its compilation unit in {file} is version {c.version} with a line table of version {(c.lineVersion.map toString).getD "none"} (assembled otherwise than lean-cc assembles it)"
    else if !ms.isEmpty then
      throw s!"lean-cc: {file}: the unit {u.what} records no debug information (debug level 0, or no code), but {file} has a compilation unit named {repr u.name} in {repr u.dir}"
  if object then
    let ours := d.units.filter fun c => us.any fun u => u.present && c.name == some u.name && c.compDir == some u.dir
    unless ours.length == d.units.length do
      throw s!"lean-cc: {file}: it has a compilation unit that is not its lean-cc unit's ({", ".intercalate (us.map (·.what))}; assembled otherwise than lean-cc assembles it)"
  return none

end Driver.DebugRead
