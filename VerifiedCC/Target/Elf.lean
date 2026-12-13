/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkCheck

/-!
# Reading a statically linked x86-64 ELF executable

`Elf.parse` reads the bytes of an ELF file as the gABI lays it out (ELF64,
little-endian, `EM_X86_64`, `ET_EXEC`): the file header, the program
headers, the section headers with their names, the symbol table
(`SHT_SYMTAB` and its string table) and the relocation sections
(`SHT_RELA`, present when `ld` ran with `--emit-relocs`). Every read is
bounds-checked; every field the reader relies on is validated, and a file
that is not what it expects fails with an `Elf.Error` naming the place.
The reader is total: it recurses only over the file's bytes and its
header counts, which are checked against the file's size before they are
used.

`File.toRawImage` turns a parsed file into the linked-image check's
`LinkCheck.RawImage`, as the loader sees the file:

* a static non-PIC executable: no `PT_INTERP`, no `PT_DYNAMIC`, no
  `PT_TLS`, no thread-local or indirect-function (`STT_GNU_IFUNC`)
  symbols (milestone 3's scope; PIE and shared objects are milestone 6,
  TLS milestone 9);
* the loadable segments (`PT_LOAD`) do not overlap, even at page
  granularity (the loader maps whole 4 KiB pages, so two segments sharing
  a page would share its permissions);
* every allocated section with bytes lies in one loadable segment; a
  section with file contents lies in the segment's file part, at the file
  offset the segment maps to its address (so its bytes are the ones
  loaded there), and a `SHT_NOBITS` section lies in the zero-filled part;
* a section's permissions are its segment's (`PF_W`, `PF_X`: what the
  loader maps), and the segment grants what the section's flags ask for
  (`PF_R` always, `PF_W` for `SHF_WRITE`, `PF_X` for `SHF_EXECINSTR`;
  `Error.permission`): a segment more permissive than its sections makes
  them so, and the check sees it;
* the loadable segments map the file by pages: `p_offset` and `p_vaddr`
  have the same offset in a 4 KiB page, and `p_align` is a power of two
  (or 0 or 1) they are congruent modulo;
* every loadable segment ends, page-rounded, in the canonical user half
  (at most `2 ^ 47`); one that is not writable has no zero-filled tail
  (`p_memsz = p_filesz`: Linux's zero fill of a read-only tail is not
  modelled);
* a section the check reads is the only section of its name;
* the entry point `e_entry` is in an executable section (`Error.entry`;
  that it is the startup code's is `ImageCheck`'s);
* read-only notes (`SHT_NOTE`, such as `.note.gnu.property`) are loader
  metadata, like the file and program headers that the first segment also
  maps: they are not part of the program and are left out;
* the symbols are the global and weak defined symbols, each name once;
  a symbol's section index names a section, or is `SHN_ABS`;
* the program-header table is one Linux loads: one to 73 entries (at
  most 4096 bytes, the page; Linux also caps it at 64 KiB);
* a loadable segment's file contents lie in the file (when it has any:
  a segment with `p_filesz = 0` may have its offset past the end);
* the allocated sections do not overlap, checked before their bytes are
  copied;
* a retained relocation of an allocated section has its address in that
  section (`sh_info`; not checked for a section that is not allocated,
  whose `r_offset` is an address from its `sh_addr` and whose `sh_size`
  may be a compressed size);
* string-table names are read up to their terminator, without copying
  the rest of the table.

`File.definedSymbols` lists every defined symbol, local ones included (the
model's placement of our units' pieces uses them; `ImageCheck`), and
`File.relocs` the retained relocations.
-/

namespace VerifiedCC.Target.Elf

open VerifiedCC.Target.LinkCheck

/-- Why a file cannot be read, or is not a static executable the check
covers. Offsets are file offsets; indices are section, segment or symbol
indices. -/
inductive Error where
  /-- Reading `len` bytes at `off` of a file of `size` bytes, for `what`. -/
  | truncated (what : String) (off len size : Nat)
  | badMagic
  | badIdent (what : String) (value : Nat)
  | badHeader (what : String) (value : Nat)
  /-- Program header `i` is malformed. -/
  | badSegment (i : Nat) (why : String)
  /-- Section header `i` is malformed. -/
  | badSection (i : Nat) (why : String)
  /-- A string-table entry at offset `off` of section `sec`. -/
  | badString (sec off : Nat) (why : String)
  /-- Symbol `i` of the symbol table is malformed. -/
  | badSymbol (i : Nat) (why : String)
  /-- Relocation `i` of section `sec` is malformed. -/
  | badReloc (sec i : Nat) (why : String)
  /-- Something outside the reader's scope (dynamic linking, TLS, ...). -/
  | unsupported (what : String)
  /-- The loadable segments `i` and `j` share a page. -/
  | segmentsOverlap (i j : Nat)
  /-- The allocated sections `a` and `b` share an address. -/
  | sectionsOverlap (a b : String)
  /-- An allocated section lies in no loadable segment. -/
  | notLoaded (name : String)
  /-- A section's file bytes are not the bytes its segment maps at its
  address. -/
  | offsetMismatch (name : String)
  /-- A `SHT_NOBITS` section overlaps its segment's file part (the loader
  maps file bytes there, not zeros). -/
  | nobitsInFile (name : String)
  /-- A section needs a permission (`PF_R`; `PF_W` for `SHF_WRITE`;
  `PF_X` for `SHF_EXECINSTR`) its segment does not grant. -/
  | permission (name : String) (why : String)
  /-- The entry point `e_entry` is not in an executable section. -/
  | entry (addr : Nat)
  /-- A section the check reads shares its name with another section. -/
  | duplicateSection (name : String)
  /-- The file has no symbol table (linked with `-s`?). -/
  | noSymtab
  /-- Two global or weak symbols of the same name. -/
  | duplicateSymbol (name : String)
  deriving DecidableEq, Repr

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

instance : ToString Error where
  toString
    | .truncated w off len size => s!"truncated: {w} needs {len} bytes at offset {hex off}, but the file has {size}"
    | .badMagic => "not an ELF file (bad magic)"
    | .badIdent w v => s!"unsupported ELF identification: {w} = {v}"
    | .badHeader w v => s!"bad ELF header: {w} = {v}"
    | .badSegment i w => s!"program header {i}: {w}"
    | .badSection i w => s!"section header {i}: {w}"
    | .badString s off w => s!"string at offset {off} of section {s}: {w}"
    | .badSymbol i w => s!"symbol {i}: {w}"
    | .badReloc s i w => s!"relocation {i} of section {s}: {w}"
    | .unsupported w => s!"unsupported: {w}"
    | .segmentsOverlap i j => s!"loadable segments {i} and {j} overlap (at page granularity)"
    | .sectionsOverlap a b => s!"allocated sections {a} and {b} overlap"
    | .notLoaded n => s!"allocated section {n} is in no loadable segment"
    | .offsetMismatch n => s!"section {n}: its file bytes are not the bytes its segment loads at its address"
    | .nobitsInFile n => s!"section {n} is SHT_NOBITS but overlaps its segment's file contents"
    | .permission n w => s!"section {n}: {w}"
    | .entry a => s!"the entry point {hex a} is not in an executable section"
    | .duplicateSection n => s!"two sections named {n}"
    | .noSymtab => "no symbol table (was the image stripped?)"
    | .duplicateSymbol n => s!"two global or weak symbols named {n}"

abbrev R := Except Error

/-! ## Bytes -/

/-- The little-endian number in the `n` bytes at `off` (zero beyond the
end; callers check the bounds first). -/
def le (b : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => (b[off + i]?.getD 0).toNat + 256 * acc) 0

/-- `len` bytes at `off` are in the file. -/
def need (b : ByteArray) (what : String) (off len : Nat) : R Unit :=
  if off + len ≤ b.size then .ok () else .error (.truncated what off len b.size)

/-- A field: the little-endian number of `n` bytes at `off`, bounds-checked. -/
def field (b : ByteArray) (what : String) (off n : Nat) : R Nat := do
  need b what off n
  pure (le b off n)

/-- A signed 64-bit field. -/
def sfield64 (b : ByteArray) (what : String) (off : Nat) : R Int := do
  let v ← field b what off 8
  pure (if v < 2 ^ 63 then (v : Int) else (v : Int) - 2 ^ 64)

/-! ## Structures -/

def ET_EXEC := 2
def EM_X86_64 := 62
def PT_LOAD := 1
def PT_DYNAMIC := 2
def PT_INTERP := 3
def PT_TLS := 7
def PF_X := 1
def PF_W := 2
def PF_R := 4
def SHT_SYMTAB := 2
def SHT_STRTAB := 3
def SHT_RELA := 4
def SHT_DYNAMIC := 6
def SHT_NOTE := 7
def SHT_NOBITS := 8
def SHT_REL := 9
def SHT_DYNSYM := 11
def SHF_WRITE := 1
def SHF_ALLOC := 2
def SHF_EXECINSTR := 4
def SHF_TLS := 0x400
def SHF_COMPRESSED := 0x800
def SHN_UNDEF := 0
def SHN_LORESERVE := 0xff00
def SHN_ABS := 0xfff1
def SHN_XINDEX := 0xffff
def STB_LOCAL := 0
def STB_GLOBAL := 1
def STB_WEAK := 2
def STT_NOTYPE := 0
def STT_OBJECT := 1
def STT_FUNC := 2
def STT_SECTION := 3
def STT_FILE := 4
def STT_TLS := 6
def STT_GNU_IFUNC := 10

/-- The file header fields the reader uses. -/
structure Header where
  type : Nat
  entry : Nat
  phoff : Nat
  shoff : Nat
  phnum : Nat
  shnum : Nat
  shstrndx : Nat
  /-- `e_phnum` is `PN_XNUM` (`0xffff`): the count is in section 0's
  `sh_info` (gABI extended numbering), which Linux's loader does not read. -/
  phXnum : Bool := false
  deriving Repr

/-- A program header. -/
structure Segment where
  index : Nat
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat
  deriving Repr

namespace Segment
def read (s : Segment) : Bool := s.flags &&& PF_R != 0
def write (s : Segment) : Bool := s.flags &&& PF_W != 0
def exec (s : Segment) : Bool := s.flags &&& PF_X != 0
/-- The pages the loader maps for the segment, `[lo, hi)`, 4 KiB aligned. -/
def pages (s : Segment) : Nat × Nat :=
  (s.vaddr / 4096 * 4096, (s.vaddr + s.memsz + 4095) / 4096 * 4096)
end Segment

/-- A section header, with its name. -/
structure Section where
  index : Nat
  name : String
  type : Nat
  flags : Nat
  addr : Nat
  offset : Nat
  size : Nat
  link : Nat
  info : Nat
  entsize : Nat
  deriving Repr

namespace Section
def alloc (s : Section) : Bool := s.flags &&& SHF_ALLOC != 0
def write (s : Section) : Bool := s.flags &&& SHF_WRITE != 0
def exec (s : Section) : Bool := s.flags &&& SHF_EXECINSTR != 0
def nobits (s : Section) : Bool := s.type == SHT_NOBITS
end Section

/-- A symbol-table entry. -/
structure Symbol where
  index : Nat
  name : String
  value : Nat
  size : Nat
  bind : Nat
  type : Nat
  shndx : Nat
  deriving Repr

namespace Symbol
def defined (s : Symbol) : Bool := s.shndx != SHN_UNDEF
def isGlobal (s : Symbol) : Bool := s.bind == STB_GLOBAL || s.bind == STB_WEAK
end Symbol

/-- A retained relocation (`Elf64_Rela`). -/
structure Reloc where
  /-- The address of the field (in an executable, `r_offset` is a virtual
  address). -/
  offset : Nat
  type : Nat
  sym : Nat
  addend : Int
  deriving Repr

/-- A relocation section and the section its relocations apply to. -/
structure RelocSection where
  index : Nat
  name : String
  target : Nat
  relocs : List Reloc
  deriving Repr

/-- A parsed file. -/
structure File where
  bytes : ByteArray
  header : Header
  segments : List Segment
  sections : List Section
  /-- The symbol table (`SHT_SYMTAB`), entry 0 included; empty without one. -/
  symbols : List Symbol
  hasSymtab : Bool
  relocs : List RelocSection

/-! ## Parsing -/

/-- The NUL-terminated string at offset `off` of the string table `sec`
(`index`), as UTF-8. -/
def str (b : ByteArray) (index : Nat) (sec : Section) (off : Nat) : R String := do
  if sec.type != SHT_STRTAB then throw (.badString index off "the table is not SHT_STRTAB")
  if off ≥ sec.size then throw (.badString index off s!"outside the table ({sec.size} bytes)")
  -- Scan the file's bytes for the terminator, and copy only the name (not
  -- the rest of the table: PR 18's second review).
  let start := sec.offset + off
  match b.findIdx? (· == 0) start with
  | some e =>
    if e < sec.offset + sec.size then
      match String.fromUTF8? (b.extract start e) with
      | some s => pure s
      | none => throw (.badString index off "not UTF-8")
    else throw (.badString index off "not NUL-terminated")
  | none => throw (.badString index off "not NUL-terminated")

def parseHeader (b : ByteArray) : R Header := do
  need b "the ELF identification" 0 16
  unless le b 0 4 == 0x464c457f do throw .badMagic
  let cls := le b 4 1
  unless cls == 2 do throw (.badIdent "EI_CLASS (ELFCLASS64 = 2)" cls)
  let dat := le b 5 1
  unless dat == 1 do throw (.badIdent "EI_DATA (ELFDATA2LSB = 1)" dat)
  let ver := le b 6 1
  unless ver == 1 do throw (.badIdent "EI_VERSION" ver)
  need b "the ELF header" 0 64
  let type := le b 16 2
  unless type == ET_EXEC do throw (.badHeader "e_type (ET_EXEC = 2)" type)
  let machine := le b 18 2
  unless machine == EM_X86_64 do throw (.badHeader "e_machine (EM_X86_64 = 62)" machine)
  let version := le b 20 4
  unless version == 1 do throw (.badHeader "e_version" version)
  let ehsize := le b 52 2
  unless ehsize == 64 do throw (.badHeader "e_ehsize" ehsize)
  let phoff := le b 32 8
  let shoff := le b 40 8
  let phnum := le b 56 2
  let shnum := le b 60 2
  let shstrndx := le b 62 2
  if phnum > 0 then
    let phentsize := le b 54 2
    unless phentsize == 56 do throw (.badHeader "e_phentsize" phentsize)
  if shoff > 0 then
    let shentsize := le b 58 2
    unless shentsize == 64 do throw (.badHeader "e_shentsize" shentsize)
  -- Extended numbering (gABI): the real counts and index live in section 0.
  let sh0 (what : String) (o n : Nat) : R Nat := field b s!"section header 0 ({what})" (shoff + o) n
  let shnum ← if shnum == 0 && shoff > 0 then sh0 "sh_size, the section count" 32 8 else pure shnum
  let phnum ← if phnum == 0xffff then (if shoff > 0 then sh0 "sh_info, the segment count" 44 4
    else throw (.badHeader "e_phnum (PN_XNUM without section headers)" phnum)) else pure phnum
  let shstrndx ← if shstrndx == SHN_XINDEX then sh0 "sh_link, the section-name table" 40 4 else pure shstrndx
  pure { type, entry := le b 24 8, phoff, shoff, phnum, shnum, shstrndx, phXnum := le b 56 2 == 0xffff }

def parseSegment (b : ByteArray) (h : Header) (i : Nat) : R Segment := do
  let o := h.phoff + 56 * i
  need b s!"program header {i}" o 56
  let s : Segment :=
    { index := i, type := le b o 4, flags := le b (o + 4) 4, offset := le b (o + 8) 8,
      vaddr := le b (o + 16) 8, filesz := le b (o + 32) 8, memsz := le b (o + 40) 8, align := le b (o + 48) 8 }
  if s.type == PT_LOAD then
    if s.filesz > s.memsz then throw (.badSegment i "p_filesz exceeds p_memsz")
    -- A segment with no file contents reads nothing at `p_offset`, which
    -- `ld` may put past the end of the file (a `.bss`-only segment; PR 18's
    -- third review).
    if s.filesz > 0 && s.offset + s.filesz > b.size then
      throw (.badSegment i s!"file contents end beyond the file ({b.size} bytes)")
    if s.vaddr + s.memsz > 2 ^ 64 then throw (.badSegment i "ends beyond the address space")
    -- The canonical user half of x86-64, page-rounded end included
    -- (`Link.LinkError.tooHigh` bounds the pieces; this bounds every
    -- mapping, sectionless ones too: PR 18's second review).
    if s.pages.2 > 2 ^ 47 then throw (.badSegment i "ends beyond the canonical user address space (2^47)")
    -- The loader maps the file by pages: whatever `p_align` says, the
    -- file offset and the address must have the same offset in a page.
    if s.vaddr % 4096 != s.offset % 4096 then
      throw (.badSegment i "p_vaddr and p_offset are not congruent modulo the page size (4096)")
    if s.align > 1 && s.align &&& (s.align - 1) != 0 then
      throw (.badSegment i s!"p_align {s.align} is not a power of two")
    if s.align > 1 && s.vaddr % s.align != s.offset % s.align then
      throw (.badSegment i "p_vaddr and p_offset are not congruent modulo p_align")
  pure s

/-- A section header without its name. -/
def parseSectionRaw (b : ByteArray) (h : Header) (i : Nat) : R Section := do
  let o := h.shoff + 64 * i
  need b s!"section header {i}" o 64
  let s : Section :=
    { index := i, name := "", type := le b (o + 4) 4, flags := le b (o + 8) 8,
      addr := le b (o + 16) 8, offset := le b (o + 24) 8, size := le b (o + 32) 8, link := le b (o + 40) 4,
      info := le b (o + 44) 4, entsize := le b (o + 56) 8 }
  if s.type != SHT_NOBITS && s.type != 0 && s.offset + s.size > b.size then
    throw (.badSection i s!"contents end beyond the file ({b.size} bytes)")
  if s.alloc && s.addr + s.size > 2 ^ 64 then throw (.badSection i "ends beyond the address space")
  pure s

def parseSections (b : ByteArray) (h : Header) : R (List Section) := do
  if h.shoff == 0 then return []
  need b "the section header table" h.shoff (64 * h.shnum)
  let raw ← (List.range h.shnum).mapM (parseSectionRaw b h)
  let some names := raw[h.shstrndx]?
    | throw (.badHeader s!"e_shstrndx (of {h.shnum} sections)" h.shstrndx)
  raw.mapM fun s => do
    let n ← str b h.shstrndx names (le b (h.shoff + 64 * s.index) 4)
    pure { s with name := n }

def parseSymbols (b : ByteArray) (secs : List Section) (st : Section) : R (List Symbol) := do
  unless st.entsize == 24 do throw (.badSection st.index s!"symbol table entry size {st.entsize}, not 24")
  unless st.size % 24 == 0 do throw (.badSection st.index "symbol table size not a multiple of 24")
  let some strtab := secs[st.link]? | throw (.badSection st.index s!"sh_link {st.link} names no section")
  -- Entries may share a name's string-table offset: each name is decoded
  -- once and reused, so many entries naming one long string cost no more
  -- than the string (PR 18's fourth review).
  let mut names : Std.HashMap Nat String := {}
  let mut out : Array Symbol := #[]
  for i in List.range (st.size / 24) do
    let o := st.offset + 24 * i
    let info := le b (o + 4) 1
    let shndx := le b (o + 6) 2
    if shndx == SHN_XINDEX then throw (.unsupported s!"symbol {i}: extended section index (SHT_SYMTAB_SHNDX)")
    -- An ordinary index names a section; of the reserved ones only
    -- `SHN_ABS` (an absolute value) is supported (`SHN_COMMON` has no
    -- place in an executable).
    if shndx < SHN_LORESERVE && shndx ≥ secs.length then
      throw (.badSymbol i s!"section index {shndx} names no section (of {secs.length})")
    if shndx ≥ SHN_LORESERVE && shndx != SHN_ABS then
      throw (.badSymbol i s!"unsupported reserved section index {hex shndx}")
    let off := le b o 4
    let name ← match names[off]? with
      | some n => pure n
      | none => (str b st.link strtab off).mapError fun e => .badSymbol i (toString e)
    names := names.insert off name
    out := out.push
      { index := i, name, value := le b (o + 8) 8, size := le b (o + 16) 8, bind := info / 16,
        type := info % 16, shndx }
  pure out.toList

def parseRelocs (b : ByteArray) (secs : List Section) (nsyms : Nat) (rs : Section) : R RelocSection := do
  unless rs.entsize == 24 do throw (.badSection rs.index s!"relocation entry size {rs.entsize}, not 24")
  unless rs.size % 24 == 0 do throw (.badSection rs.index "relocation section size not a multiple of 24")
  let some t := secs[rs.info]? | throw (.badSection rs.index s!"sh_info {rs.info} names no section")
  let relocs ← (List.range (rs.size / 24)).mapM fun i => do
    let o := rs.offset + 24 * i
    let info := le b (o + 8) 8
    let sym := info / 2 ^ 32
    if sym ≥ nsyms then throw (.badReloc rs.index i s!"symbol {sym} is not in the symbol table")
    let offset := le b o 8
    -- The field of a relocation of an allocated section lies at an
    -- address of it (`r_offset` is a virtual address). For a section that
    -- is not allocated, `ld` writes `r_offset` as an address too, from the
    -- section's `sh_addr` (usually 0, not always), and a compressed
    -- section's `sh_size` is its compressed size: not checked (PR 18's
    -- second and third reviews). The check of our pieces' relocations
    -- reads every retained relocation by its address, whatever section it
    -- names (`ImageCheck.relocProblems`), so a relocation naming the wrong
    -- section is not lost.
    if t.alloc then
      unless t.addr ≤ offset && offset < t.addr + t.size do
        throw (.badReloc rs.index i s!"address {hex offset} is not in its section {t.name}")
    pure { offset, type := info % 2 ^ 32, sym, addend := ← sfield64 b "r_addend" (o + 16) }
  pure { index := rs.index, name := rs.name, target := rs.info, relocs }

/-- The relocation tables' file ranges are disjoint (empty ones aside),
checked before any table is decoded: section headers describing one
table again and again would make the reader decode it again and again
(PR 18's fifth review). Each range is in the file (`parseSectionRaw`). -/
def relocOverlapErrors (relas : List Section) : R Unit := do
  let rt := Link.sortBy (·.offset) (relas.filter (·.size > 0))
  for (r, t) in rt.zip rt.tail do
    if t.offset < r.offset + r.size then
      throw (.badSection t.index s!"its relocation table overlaps that of section {r.index} in the file")

/-- **Read an ELF file** (see the module documentation). -/
def parse (b : ByteArray) : R File := do
  let h ← parseHeader b
  if h.phnum > 0 then need b "the program header table" h.phoff (56 * h.phnum)
  let segments ← (List.range h.phnum).mapM (parseSegment b h)
  let sections ← parseSections b h
  let symtabs := sections.filter (·.type == SHT_SYMTAB)
  if symtabs.length > 1 then throw (.unsupported "more than one SHT_SYMTAB section")
  let symbols ← match symtabs with
    | st :: _ => parseSymbols b sections st
    | [] => pure []
  if sections.any (·.type == SHT_REL) then throw (.unsupported "SHT_REL relocations (x86-64 uses SHT_RELA)")
  -- Dynamic relocations (against `.dynsym`) are not read: a file with a
  -- dynamic symbol table is not static, and `File.staticErrors` says so.
  let dynsym (i : Nat) := (sections[i]?.map (·.type == SHT_DYNSYM)).getD false
  let relas := sections.filter fun s => s.type == SHT_RELA && !dynsym s.link
  relocOverlapErrors relas
  let relocs ← relas.mapM fun rs => do
    unless symtabs.any (·.index == rs.link) do
      throw (.badSection rs.index s!"sh_link {rs.link} is not the symbol table")
    parseRelocs b sections symbols.length rs
  pure { bytes := b, header := h, segments, sections, symbols, hasSymtab := !symtabs.isEmpty, relocs }

/-! ## The loader's view -/

namespace File

variable (f : File)

def loads : List Segment := f.segments.filter (·.type == PT_LOAD)

/-- The checks of a static non-PIC executable's segments: a program-header
table Linux loads (one to 73 entries, counted by `e_phnum` itself, not
`PN_XNUM`), no interpreter, no dynamic
section, no TLS segment, loadable segments disjoint at page
granularity. -/
def staticErrors : R Unit := do
  -- Linux reads the program-header table into one buffer: it refuses an
  -- empty table, and one of more than 64 KiB or of more than the page
  -- (4 KiB on x86-64: at most 73 entries of 56 bytes; PR 18's third
  -- review).
  if f.header.phnum == 0 then throw (.unsupported "no program headers")
  -- Linux's loader reads `e_phnum` itself, so `PN_XNUM` (extended
  -- numbering, the count in section 0) is 65535 entries to it, past the
  -- limit: refused, whatever section 0 says (PR 18's fourth review).
  if f.header.phXnum then
    throw (.unsupported "e_phnum is PN_XNUM (0xffff): Linux applies its program-header limit to e_phnum itself")
  if 56 * f.header.phnum > 4096 then
    throw (.unsupported s!"{f.header.phnum} program headers: Linux loads a table of at most 4096 bytes (73 entries)")
  if f.segments.any (·.type == PT_INTERP) then throw (.unsupported "a program interpreter (PT_INTERP): not a static executable")
  if f.segments.any (·.type == PT_DYNAMIC) then throw (.unsupported "a dynamic section (PT_DYNAMIC): not a static executable")
  if f.segments.any (·.type == PT_TLS) then throw (.unsupported "thread-local storage (PT_TLS)")
  if f.sections.any (fun s => s.type == SHT_DYNAMIC || s.type == SHT_DYNSYM) then
    throw (.unsupported "a dynamic symbol table or dynamic section")
  -- Linux zero-fills a segment's tail (`p_memsz > p_filesz`) by clearing
  -- the rest of the last file page, which it does not ensure in a segment
  -- that is not writable, and maps the further pages anonymously: not
  -- modelled, so refused (`ld` gives the zero-filled `.bss` a writable
  -- segment; PR 18's second review).
  for g in f.loads do
    if !g.write && g.memsz > g.filesz then
      throw (.unsupported s!"loadable segment {g.index} is not writable but has a zero-filled tail (p_memsz > p_filesz)")
  let ls := Link.sortBy (·.pages.1) f.loads
  for (s, t) in ls.zip ls.tail do
    if t.pages.1 < s.pages.2 then throw (.segmentsOverlap s.index t.index)

/-- The segment loading the section, and the section as the check sees it. -/
def rawSection (s : Section) : R RawSection := do
  if s.flags &&& SHF_TLS != 0 then throw (.unsupported s!"thread-local section {s.name}")
  let some seg := f.loads.find? fun g => g.vaddr ≤ s.addr && s.addr + s.size ≤ g.vaddr + g.memsz
    | throw (.notLoaded s.name)
  let bytes ← if s.nobits then
      if s.addr < seg.vaddr + seg.filesz then throw (.nobitsInFile s.name) else pure ByteArray.empty
    else
      if s.addr + s.size > seg.vaddr + seg.filesz || s.offset != seg.offset + (s.addr - seg.vaddr) then
        throw (.offsetMismatch s.name)
      else pure (f.bytes.extract s.offset (s.offset + s.size))
  -- The loader grants the segment's permissions: those are the section's.
  -- What the section's flags ask for, the segment must grant.
  unless seg.read do throw (.permission s.name s!"its segment {seg.index} is not readable (PF_R)")
  if s.write && !seg.write then throw (.permission s.name s!"SHF_WRITE, but its segment {seg.index} is not writable (PF_W)")
  if s.exec && !seg.exec then throw (.permission s.name s!"SHF_EXECINSTR, but its segment {seg.index} is not executable (PF_X)")
  pure
    { name := s.name, addr := s.addr, size := s.size, write := seg.write, exec := seg.exec,
      nobits := s.nobits, bytes }

/-- The allocated sections with contents do not overlap (each address in
at most one): checked on the section headers, before any section's bytes
are copied, so overlapping sections cannot make the reader copy one range
of the file again and again (PR 18's third review). `LinkCheck`'s
`sectionErrors` checks the same of the image. -/
def sectionOverlapErrors : R Unit := do
  let ss := Link.sortBy (·.addr) (f.sections.filter fun s => s.alloc && s.size > 0)
  for (s, t) in ss.zip ss.tail do
    if t.addr < s.addr + s.size then throw (.sectionsOverlap s.name t.name)

/-- The allocated sections the check sees (see the module documentation). -/
def rawSections : R (List RawSection) := do
  for s in f.sections do
    if s.alloc && s.flags &&& SHF_TLS != 0 then throw (.unsupported s!"thread-local section {s.name}")
  f.sectionOverlapErrors
  let ss ← (f.sections.filter fun s => s.alloc && s.size > 0).mapM fun s => do
    pure (s, ← f.rawSection s)
  let kept := ss.filterMap fun (s, r) => if s.type == SHT_NOTE && !r.write && !r.exec then none else some r
  -- A checked section's name is the file's only section of that name, so
  -- `objdump`'s rows, listed by section name, are this section's (PR 18's
  -- second review).
  for r in kept do
    if (f.sections.filter (·.name == r.name)).length > 1 then throw (.duplicateSection r.name)
  pure kept

/-- Every defined symbol, local ones included, except section and file
symbols. -/
def definedSymbols : List Symbol :=
  f.symbols.filter fun s => s.defined && s.index != 0 && s.type != STT_SECTION && s.type != STT_FILE

/-- The global and weak symbols the check sees. -/
def rawSymbols : R (List RawSym) := do
  unless f.hasSymtab do throw .noSymtab
  let gs := f.definedSymbols.filter (·.isGlobal)
  -- The names seen so far, in a hash set: a linear scan of `out` would
  -- make the check quadratic in the number of symbols (PR 18's fifth
  -- review).
  let mut seen : Std.HashSet String := {}
  let mut out : Array RawSym := #[]
  for s in gs do
    if s.type == STT_TLS then throw (.unsupported s!"thread-local symbol {s.name}")
    if s.type == STT_GNU_IFUNC then throw (.unsupported s!"indirect function {s.name} (STT_GNU_IFUNC)")
    if seen.contains s.name then throw (.duplicateSymbol s.name)
    seen := seen.insert s.name
    out := out.push
      { name := s.name, value := s.value, size := s.size, func := s.type == STT_FUNC,
        weak := s.bind == STB_WEAK }
  pure out.toList

/-- **The image the linked-image check reads** (see the module
documentation). -/
def toRawImage : R RawImage := do
  f.staticErrors
  let R : RawImage := { sections := ← f.rawSections, symbols := ← f.rawSymbols }
  -- The loader starts the process at `e_entry`: it must be code.
  if (R.codeByte f.header.entry).isNone then throw (.entry f.header.entry)
  pure R

end File

end VerifiedCC.Target.Elf
