/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkCheck

/-!
# Reading a linked x86-64 ELF executable or shared object

`Elf.parse` reads the bytes of an ELF file as the gABI lays it out (ELF64,
little-endian, `EM_X86_64`; `ET_EXEC`, or `ET_DYN` for a PIE or a shared
object): the file header, the program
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

* a non-PIC executable (`ET_EXEC`), static, or dynamically linked
  against shared libraries with eager binding (lane D; *Dynamically
  linked executables* below, `dynamicErrors`), or a dynamically linked
  position-independent executable (`ET_DYN` with `DF_1_PIE`, read at
  bias 0; *Position-independent executables* below), or a shared object
  (`ET_DYN` without a program interpreter, read as a PIE is; `isShared`,
  milestone 6's PIC slice; no `R_X86_64_COPY`, an `R_X86_64_JUMP_SLOT`
  only for a name with no definition in `.dynsym`, no `R_X86_64_64` taken for a bias
  relocation, and each initialiser and finaliser tag at most once,
  `dynRelocErrors`, `selfObjects`, `initFiniTags`); no indirect-function (`STT_GNU_IFUNC`)
  symbols; thread-local storage only another object's (see `tlsErrors`,
  *Foreign thread-local storage* below; TLS in our units is milestone 9);
* the loadable segments (`PT_LOAD`) ascend by `p_vaddr` in the header
  table, as the loader's zero-filling assumes, and do not overlap, even
  at page granularity (the loader maps whole 4 KiB pages, so two
  segments sharing a page would share its permissions);
* every allocated section with bytes lies in one loadable segment; a
  section with file contents lies in the segment's file part, at the file
  offset the segment maps to its address (so its bytes are the ones
  loaded there), and a `SHT_NOBITS` section lies in the zero-filled part
  (but a `.tbss`: see `tlsErrors`);
* a section's permissions are its segment's (`PF_W`, `PF_X`: what the
  loader maps), and the segment grants what the section's flags ask for
  (`PF_R` always, `PF_W` for `SHF_WRITE`, `PF_X` for `SHF_EXECINSTR`;
  `Error.permission`): a segment more permissive than its sections makes
  them so, and the check sees it;
* the loadable segments map the file by pages: `p_offset` and `p_vaddr`
  have the same offset in a 4 KiB page, and `p_align` is a power of two
  (or, in an executable, 0 or 1) they are congruent modulo (a shared
  object's is a positive multiple of the page, `sharedLayoutErrors`);
* every loadable segment ends, page-rounded, in the canonical user half
  (at most `2 ^ 47`); one that is not writable has no zero-filled tail
  (`p_memsz = p_filesz`: Linux's zero fill of a read-only tail is not
  modelled);
* a section the check reads is the only section of its name;
* the entry point `e_entry` is in an executable section (`Error.entry`;
  that it is the startup code's is `ImageCheck`'s), but in a shared
  object, whose `e_entry` is decoded but not validated as a startup
  address;
* read-only notes (`SHT_NOTE`, such as `.note.gnu.property`) are loader
  metadata, like the file and program headers that the first segment also
  maps: they are not part of the program and are left out, as is a
  dynamically linked file's read-only dynamic-linking metadata
  (`dynMeta`); so is lld's zero-filled `.relro_padding` at the end of
  `PT_GNU_RELRO`, under the conditions of `relroPadding` and in a
  non-executable load segment (out of the section view, not unmapped);
* the symbols: see `rawSymbols`, `dynDefSymbols` and `pltSymbols`;
  a symbol's section index names a section, or is `SHN_ABS`;
* the program-header table is one Linux loads: one to 73 entries (at
  most 4096 bytes, the page; Linux also caps it at 64 KiB);
* a loadable segment's file contents lie in the file (when it has any:
  a segment with `p_filesz = 0` may have its offset past the end);
* the allocated sections do not overlap, checked before their bytes are
  copied (but a `.tbss`: see `sectionOverlapErrors`);
* a retained relocation of an allocated section has its address in that
  section (`sh_info`; not checked for a section that is not allocated,
  whose `r_offset` is an address from its `sh_addr` and whose `sh_size`
  may be a compressed size);
* string-table names are read up to their terminator, without copying
  the rest of the table.

`File.definedSymbols` (the model's placement of our units' pieces uses
them; `ImageCheck`) and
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
  /-- The dynamic linking information is not what the reader covers
  (eager binding of a non-PIE executable by the psABI's interpreter;
  docs/design/LINKING.md, *Dynamically linked executables*). -/
  | dynamic (why : String)
  /-- Dynamic relocation `i` of section `sec` is not one the reader covers. -/
  | dynReloc (sec i : Nat) (why : String)
  /-- The PLT entry at `addr`, of the function `name`, is not what `ld`
  writes for it. -/
  | plt (addr : Nat) (name : String) (why : String)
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
    | .dynamic w => s!"dynamic linking: {w}"
    | .dynReloc s i w => s!"dynamic relocation {i} of section {s}: {w}"
    | .plt a n w => s!"the PLT entry at {hex a} of {n}: {w}"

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
def ET_DYN := 3
def EM_X86_64 := 62
def PT_LOAD := 1
def PT_DYNAMIC := 2
def PT_INTERP := 3
def PT_PHDR := 6
def PT_TLS := 7
def PT_GNU_STACK := 0x6474e551
def PT_GNU_RELRO := 0x6474e552
def PF_X := 1
def PF_W := 2
def PF_R := 4
def SHT_PROGBITS := 1
def SHT_SYMTAB := 2
def SHT_STRTAB := 3
def SHT_RELA := 4
def SHT_DYNAMIC := 6
def SHT_NOTE := 7
def SHT_NOBITS := 8
def SHT_REL := 9
def SHT_DYNSYM := 11
def SHT_HASH := 5
def SHT_GNU_HASH := 0x6ffffff6
def SHT_GNU_VERDEF := 0x6ffffffd
def SHT_GNU_VERNEED := 0x6ffffffe
def SHT_GNU_VERSYM := 0x6fffffff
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
/-- GNU's unique binding, which glibc's lookup considers (with its own
path: the first definition of the name a lookup records in the
namespace's unique-symbol table is returned thereafter). -/
def STB_GNU_UNIQUE := 10
def STV_DEFAULT := 0
def STV_HIDDEN := 2
def STT_NOTYPE := 0
def STT_OBJECT := 1
def STT_FUNC := 2
def STT_SECTION := 3
def STT_FILE := 4
/-- `STT_COMMON`, a common block: the ELF gABI's *Symbol Table* has an
allocated one keep its type, an object's. -/
def STT_COMMON := 5
def STT_TLS := 6
def STT_GNU_IFUNC := 10

/-- A symbol type of an object: `STT_OBJECT`, or `STT_COMMON` (above). -/
def objType (t : Nat) : Bool := t == STT_OBJECT || t == STT_COMMON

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
  /-- `sh_addralign`. -/
  align : Nat := 1
  deriving Repr

namespace Section
def alloc (s : Section) : Bool := s.flags &&& SHF_ALLOC != 0
def write (s : Section) : Bool := s.flags &&& SHF_WRITE != 0
def exec (s : Section) : Bool := s.flags &&& SHF_EXECINSTR != 0
def nobits (s : Section) : Bool := s.type == SHT_NOBITS
/-- An allocated thread-local section (`SHF_TLS`): `.tdata`, part of the
TLS initialization image, or `.tbss`, which takes no address in the
image (see *Foreign thread-local storage*). -/
def tls (s : Section) : Bool := s.alloc && s.flags &&& SHF_TLS != 0
/-- A `.tbss`: a thread-local `SHT_NOBITS` section, which takes no
address in the image (*Foreign thread-local storage*; `File.tlsErrors`
checks that it lies in `PT_TLS`'s zero-filled tail). -/
def tbss (s : Section) : Bool := s.tls && s.nobits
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
  /-- `st_other`, whose low two bits are the visibility (`Symbol.vis`;
  a shared object's exports, `ImageCheck.sharedExportProblems`). -/
  other : Nat := 0
  deriving Repr

namespace Symbol
def defined (s : Symbol) : Bool := s.shndx != SHN_UNDEF
def isGlobal (s : Symbol) : Bool := s.bind == STB_GLOBAL || s.bind == STB_WEAK
/-- Default visibility (`STV_DEFAULT`). -/
def defaultVis (s : Symbol) : Bool := s.other % 4 == 0
/-- The visibility, `ELF64_ST_VISIBILITY(st_other)`: the low two bits
of `st_other` (`STV_DEFAULT` 0, `STV_INTERNAL` 1, `STV_HIDDEN` 2,
`STV_PROTECTED` 3; ELF gABI, *Symbol Visibility*). -/
def vis (s : Symbol) : Nat := s.other % 4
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
  /-- The dynamic symbol table (`SHT_DYNSYM`), entry 0 included; empty in
  a static file. -/
  dynsyms : List Symbol := []
  /-- The dynamic relocation sections: the `SHT_RELA` sections whose
  symbol table is the dynamic one (`.rela.dyn`, `.rela.plt`). -/
  dynRelocs : List RelocSection := []
  /-- The entries (`d_tag`, `d_val`) of the dynamic section
  (`SHT_DYNAMIC`) before its `DT_NULL`; empty without one. -/
  dynamic : List (Nat × Nat) := []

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
  unless type == ET_EXEC || type == ET_DYN do throw (.badHeader "e_type (ET_EXEC = 2, or ET_DYN = 3 for a PIE or a shared object)" type)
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
    -- Unless its address is page-aligned: Linux before 6.7 (`elf_map`)
    -- maps `p_filesz` plus `p_vaddr`'s offset in its page from the
    -- file, so one page from `p_offset` rounded down, which must then
    -- start in the file, or the kernel's zeroing of it faults (#169's
    -- twenty-first review). Linux 6.7 and later map such a segment
    -- anonymously; the rule is a compatibility restriction for the
    -- older kernels the profile supports (#169's twenty-second review).
    if s.filesz == 0 && s.memsz > 0 && s.vaddr % 4096 != 0 && s.offset - s.offset % 4096 ≥ b.size then
      throw (.badSegment i s!"no file contents at an address inside a page, whose file page starts beyond the file ({b.size} bytes)")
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
      info := le b (o + 44) 4, entsize := le b (o + 56) 8, align := le b (o + 48) 8 }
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
        type := info % 16, shndx, other := le b (o + 5) 1 }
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

/-- The entries (`d_tag`, `d_val`) of the dynamic section `d` before its
`DT_NULL`, which it must have: the loader reads the entries up to it. -/
def parseDynamic (b : ByteArray) (d : Section) : R (List (Nat × Nat)) := do
  unless d.entsize == 16 do throw (.badSection d.index s!"dynamic section entry size {d.entsize}, not 16")
  unless d.size % 16 == 0 do throw (.badSection d.index "dynamic section size not a multiple of 16")
  let es := (List.range (d.size / 16)).map fun i => (le b (d.offset + 16 * i) 8, le b (d.offset + 16 * i + 8) 8)
  unless es.any (·.1 == 0) do throw (.badSection d.index "the dynamic section has no DT_NULL entry")
  pure (es.takeWhile (·.1 != 0))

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
  -- A thread-local section is data (*Foreign thread-local storage*):
  -- refused here, after the section names are decoded and before the
  -- symbol, relocation and dynamic tables are read by their types.
  for s in sections do
    if s.flags &&& SHF_TLS != 0 && s.type != SHT_PROGBITS && s.type != SHT_NOBITS then
      throw (.badSection s.index s!"thread-local section {s.name}: type {s.type} is not SHT_PROGBITS or SHT_NOBITS")
  let symtabs := sections.filter (·.type == SHT_SYMTAB)
  if symtabs.length > 1 then throw (.unsupported "more than one SHT_SYMTAB section")
  let symbols ← match symtabs with
    | st :: _ => parseSymbols b sections st
    | [] => pure []
  if sections.any (·.type == SHT_REL) then throw (.unsupported "SHT_REL relocations (x86-64 uses SHT_RELA)")
  -- The dynamic symbol table and the dynamic relocations against it
  -- (lane D: dynamically linked executables); `File.dynamicErrors`
  -- checks them against the dynamic section, which the loader reads.
  let dynsymtabs := sections.filter (·.type == SHT_DYNSYM)
  if dynsymtabs.length > 1 then throw (.unsupported "more than one SHT_DYNSYM section")
  let dynsyms ← match dynsymtabs with
    | st :: _ => parseSymbols b sections st
    | [] => pure []
  let dynsym (i : Nat) := (sections[i]?.map (·.type == SHT_DYNSYM)).getD false
  let relas := sections.filter fun s => s.type == SHT_RELA && !dynsym s.link
  let drelas := sections.filter fun s => s.type == SHT_RELA && dynsym s.link
  relocOverlapErrors (relas ++ drelas)
  let relocs ← relas.mapM fun rs => do
    unless symtabs.any (·.index == rs.link) do
      throw (.badSection rs.index s!"sh_link {rs.link} is not the symbol table")
    parseRelocs b sections symbols.length rs
  let dynRelocs ← drelas.mapM fun rs => do
    unless rs.alloc do throw (.badSection rs.index "a relocation section of the dynamic symbol table that is not allocated")
    parseRelocs b sections dynsyms.length rs
  let dyns := sections.filter (·.type == SHT_DYNAMIC)
  if dyns.length > 1 then throw (.unsupported "more than one SHT_DYNAMIC section")
  let dynamic ← match dyns with
    | d :: _ => parseDynamic b d
    | [] => pure []
  pure { bytes := b, header := h, segments, sections, symbols, hasSymtab := !symtabs.isEmpty, relocs,
         dynsyms, dynRelocs, dynamic }

/-- The dynamic string tokens glibc expands in a dependency's name
(`_dl_dst_count`, `is_dst`): `$ORIGIN`, `$LIB` and `$PLATFORM`, or the
same in braces (`${ORIGIN}`). Unbraced, the name must not go on with a
letter, a digit or `_`; braced, it must be closed. -/
def dstNames : List String := ["ORIGIN", "LIB", "PLATFORM"]

/-- The name `s` has a dynamic string token glibc expands (`dstNames`;
PR #43's fourth review: another `$`, as in `libvcc$debug.so`, is a
literal character of the name). -/
def hasDst (s : String) : Bool :=
  let cs := s.toList
  let rec go : List Char → Bool
    | [] => false
    | '$' :: rest =>
      let braced := match rest with
        | '{' :: r => dstNames.any fun n => r.take n.length == n.toList && (r.drop n.length).head? == some '}'
        | _ => false
      let bare := dstNames.any fun n =>
        rest.take n.length == n.toList &&
          !((rest.drop n.length).head?.any fun c => c.isAlphanum || c == '_')
      braced || bare || go rest
    | _ :: rest => go rest
  go cs

/-! ## The loader's view -/

/-- The dynamic loader an image is checked for. The driver's mode chooses
it (`lean-cc --check-image=FILE --loader=musl`), never the file. It
selects the interpreter a dynamically linked executable must name
(`Loader.interp`) and, under musl's, four refusals in
`File.dynamicErrors`: version tables and counts, `R_X86_64_COPY`, a file
without a lookup table, and a file in which musl's lookup and the
reader's walk find different entries, or a name's first entry is
undefined with a nonzero value (`File.muslLookupDiffers`). A
static file has no interpreter, and the loader changes nothing for it.
The other checks are the same for both loaders; docs/TRUST.md, *musl's
dynamic loader*, says for each whether it refuses or agrees with musl. -/
inductive Loader where
  /-- glibc's `ld.so`, the psABI's interpreter. -/
  | glibc
  /-- musl 1.2.5's `libc.so`, installed as its own interpreter. -/
  | musl
  deriving DecidableEq, Repr

/-- The program interpreter a dynamically linked executable must name.
glibc's is the psABI's (x86-64 psABI §5.2.1). musl's is its
`LDSO_PATHNAME` with `syslibdir = /lib`, the name `musl-gcc.specs` writes
and the musl profile passes to the linker (`-Wl,-dynamic-linker`). -/
def Loader.interp : Loader → String
  | .glibc => "/lib64/ld-linux-x86-64.so.2"
  | .musl => "/lib/ld-musl-x86_64.so.1"

namespace File

variable (f : File)

def loads : List Segment := f.segments.filter (·.type == PT_LOAD)

/-- The program-header and loadable-segment checks common to every
executable this reader accepts: a program-header table Linux loads (one
to 73 entries, counted by `e_phnum` itself, not `PN_XNUM`), loadable
segments in ascending `p_vaddr` order, disjoint at page granularity,
and writable if they have a zero-filled tail. An interpreter and a dynamic section are `dynamicErrors`', a `PT_TLS`
`tlsErrors`'. -/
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
  -- A program interpreter or dynamic section: `dynamicErrors`.
  -- Another object's thread-local storage: `tlsErrors`, from `toRawImage`.
  -- Linux zero-fills a segment's tail (`p_memsz > p_filesz`) by clearing
  -- the rest of the last file page, which it does not ensure in a segment
  -- that is not writable, and maps the further pages anonymously: not
  -- modelled, so refused (`ld` gives the zero-filled `.bss` a writable
  -- segment; PR 18's second review).
  for g in f.loads do
    if !g.write && g.memsz > g.filesz then
      throw (.unsupported s!"loadable segment {g.index} is not writable but has a zero-filled tail (p_memsz > p_filesz)")
  -- The `PT_LOAD` headers ascend by `p_vaddr`, as the ELF specification
  -- requires: Linux's `load_elf_binary` maps them in header order and
  -- zero-fills a segment's tail only past the highest file-backed end it
  -- has seen, so a lower segment's tail after a higher one may stay
  -- unmapped (#169's sixth review).
  for (s, t) in f.loads.zip f.loads.tail do
    if t.vaddr < s.vaddr then
      throw (.unsupported s!"loadable segment {t.index} follows segment {s.index} but has a lower p_vaddr (the loader zero-fills tails in header order)")
  let ls := Link.sortBy (·.pages.1) f.loads
  for (s, t) in ls.zip ls.tail do
    if t.pages.1 < s.pages.2 then throw (.segmentsOverlap s.index t.index)

/-! ## Dynamically linked executables (lane D)

A non-PIE executable linked against shared libraries (`gcc -no-pie
-Wl,-z,now`) is loaded by the kernel as a static one is, and then, before
control reaches `e_entry`, by the dynamic loader the mode selects
(`Loader`: glibc's, the psABI's interpreter
`/lib64/ld-linux-x86-64.so.2`, by default), which maps the shared
libraries outside the image and applies the dynamic relocations
(docs/TRUST.md, *The dynamic loader*). The reader checks that the file
asks the loader for no more than that (`dynamicErrors`):

* one `PT_INTERP`, naming the loader's interpreter (`Loader.interp`: the
  psABI's for glibc, the default; `/lib/ld-musl-x86_64.so.1` under
  `--loader=musl`, where version tables are refused too, docs/TRUST.md,
  *musl's dynamic loader*) (the same bytes mapped,
  readable, at its `p_vaddr`, where the loader reads the name; PR 21's
  ninth review), and one `PT_DYNAMIC`, the dynamic section
  (`SHT_DYNAMIC`), with one dynamic symbol table;
* the dynamic section's tags are among those the reader knows
  (`knownTags`), each that it reads at most once; no text relocations
  (`DT_TEXTREL`, `DF_TEXTREL`), no `SHT_REL`/`DT_RELR` relocations;
* **eager binding**: `DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW`, so
  glibc's loader resolves every relocation before `e_entry`, and the
  GOT's initial contents are overwritten (lazy binding is not covered;
  musl's loader binds eagerly regardless, and the profile still requires
  the tag);
* the tables the loader reads are the sections the reader reads:
  `DT_SYMTAB`/`DT_SYMENT` the dynamic symbol table, `DT_STRTAB`/`DT_STRSZ`
  its string table, `DT_RELA`/`DT_RELASZ`/`DT_RELAENT` and
  `DT_JMPREL`/`DT_PLTRELSZ`/`DT_PLTREL` exactly the dynamic relocation
  sections, each once, `DT_PLTREL`, `DT_JMPREL` and `DT_PLTRELSZ` all or
  none, and the two ranges in a layout the loader applies as they are
  (`relaLayoutOk`; PR 21's ninth review); `DT_HASH`, `DT_GNU_HASH`, `DT_VERSYM`, `DT_VERNEED`
  and `DT_VERDEF` the one section of their table's type, loaded from its
  contents, and what the loader walks there stays inside it
  (`lookupTableErrors`; PR 21's seventh review), and the file each
  version requirement names (`vn_file`) is one of the `DT_NEEDED`
  entries (PR 21's eleventh review);
* the names the loader reads by offset in the dynamic string table
  (`DT_NEEDED`, `DT_RPATH`, `DT_RUNPATH`) are NUL-terminated strings of
  it (PR 21's eighth review);
* with `DT_DEBUG`, whose value the loader writes before `e_entry`, the
  dynamic section is in a writable loadable segment (PR 21's eighth
  review);
* the program-header table, which the loader reads at `AT_PHDR`, is
  mapped from the file by the first loadable segment (readable), no
  other loadable segment's file range contains `e_phoff` (Linux passes
  the last such mapping; PR 21's tenth review), and a `PT_PHDR` is that
  table at that address (PR 21's seventh review);
* no preinitializers (`DT_PREINIT_ARRAY`, which glibc's loader runs
  before `e_entry`; musl's runs its constructor queue after it);
* every dynamic relocation (`dynRelocErrors`) is `R_X86_64_64`,
  `R_X86_64_COPY` (refused under musl's loader), `R_X86_64_GLOB_DAT` or `R_X86_64_JUMP_SLOT` (only in
  the `DT_JMPREL` table), against a symbol, with addend 0 but for
  `R_X86_64_64`, and its field (8 bytes; a `COPY`'s, its defined
  symbol's size, not 0) inside one allocated writable section that is not
  executable, meeting none of the loader's metadata (`loaderMeta`: the
  dynamic section, `.interp`, the hash, symbol, string, version and
  relocation tables, which the loader reads while it relocates), and no
  two fields overlap;
* no dynamic symbol is thread-local or an indirect function.

The loader's view then gains the functions the shared libraries define,
at their PLT entries (`pltSymbols`): an entry of `.plt` or `.plt.sec` (16
bytes each) that is `jmp *G(%rip)` (`ff 25`, after an `endbr64` and/or a
`bnd` prefix) through the field `G` of a `R_X86_64_JUMP_SLOT` relocation
against an undefined function `f` is the address of `f`. The loader fills
`G` with `f`'s definition, so a call of the entry is a call of `f`. As a
consistency check the field's initial contents are what `ld` writes
there, the entry's lazy stub (`push $i` of the relocation's index `i`,
after an `endbr64`), though eager binding overwrites them. And it gains
`dynDefSymbols` (see also `versionedDynName`). The dynamic-linking metadata
(`.interp`, the hash tables, `.dynsym`, `.dynstr`, the version tables,
the dynamic relocation tables) is, like the notes, not part of the
program. -/

/-- The file is dynamically linked: it has a program interpreter, a
dynamic segment or section, or a dynamic symbol table. -/
def isDynamic : Bool :=
  f.segments.any (fun g => g.type == PT_INTERP || g.type == PT_DYNAMIC) ||
    f.sections.any (fun s => s.type == SHT_DYNAMIC || s.type == SHT_DYNSYM)

/-- The dynamic tags the reader knows (`DT_*`): the others are refused,
among them `DT_PREINIT_ARRAY` and `DT_PREINIT_ARRAYSZ` (32, 33): the
loader runs the executable's preinitializers before `e_entry`, where they
could change the bytes the check establishes `Link.InitMem` of (PR 21's
fifth review). The initializers `DT_INIT`, `DT_INIT_ARRAY` and the
finalizers run after `e_entry`, as the environment's startup and exit
code (docs/TRUST.md, *The dynamic loader*). -/
def knownTags : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30,
    0x6ffffef5, 0x6ffffff0, 0x6ffffff9, 0x6ffffffb, 0x6ffffffc, 0x6ffffffd, 0x6ffffffe, 0x6fffffff]

/-- `DT_INIT`, `DT_FINI`, `DT_INIT_ARRAY`, `DT_FINI_ARRAY`,
`DT_INIT_ARRAYSZ` and `DT_FINI_ARRAYSZ`: the initialiser and finaliser
tags, which may each occur once in a shared object (whose targets
`ImageCheck.initFiniProblems` checks). -/
def initFiniTags : List Nat := [12, 13, 25, 26, 27, 28]

/-- The dynamic tags the reader reads, each of which may occur once. -/
def readTags : List Nat :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 23, 24, 30, 0x6ffffef5, 0x6ffffff0, 0x6ffffff9, 0x6ffffffb, 0x6ffffffc,
    0x6ffffffd, 0x6ffffffe, 0x6fffffff]

/-- The value of the dynamic tag `t`, if present. -/
def tag (t : Nat) : Option Nat := (f.dynamic.find? (·.1 == t)).map (·.2)

/-- The dynamic symbol table's section. -/
def dynsymSection : Option Section := f.sections.find? (·.type == SHT_DYNSYM)

/-- The dynamic relocation section at `addr` of `size` bytes. -/
def dynRelaAt (addr size : Nat) : List RelocSection :=
  f.dynRelocs.filter fun rs => match f.sections[rs.index]? with
    | some s => s.addr == addr && s.size == size
    | none => false

/-- The dynamic relocation table `DT_JMPREL` names (the PLT's). -/
def jmprel : Option RelocSection := do
  let a ← f.tag 23
  let n ← f.tag 2
  (f.dynRelaAt a n).head?

/-- The bytes `[a, a + n)` of the image's file contents at address `a`, if
one allocated section with contents holds them all, not a thread-local
one (the TLS initialization image: no field is looked up there by
address). -/
def readAddr (a n : Nat) : Option Nat :=
  (f.sections.find? fun s => s.alloc && !s.nobits && !s.tls && s.addr ≤ a && a + n ≤ s.addr + s.size).map fun s =>
    le f.bytes (s.offset + (a - s.addr)) n

/-- The size of the field a dynamic relocation writes: 8 bytes, or the
copied symbol's size for `R_X86_64_COPY`. -/
def dynFieldSize (r : Reloc) : Nat :=
  if r.type == 5 then ((f.dynsyms[r.sym]?).map (·.size)).getD 0 else 8

/-- The fields `[r_offset, r_offset + size)` the dynamic relocations
write: the loader changes the image's bytes there and nowhere else. -/
def dynTargets : List (Nat × Nat) :=
  (f.dynRelocs.flatMap (·.relocs)).map fun r => (r.offset, r.offset + f.dynFieldSize r)

/-- The symbol-lookup and version tables the dynamic loader reads at the
addresses dynamic tags give (PR 21's seventh review): `DT_HASH`,
`DT_GNU_HASH`, `DT_VERSYM`, `DT_VERNEED` and `DT_VERDEF`, each with its
section type and name. -/
def lookupTags : List (Nat × Nat × String) :=
  [(4, SHT_HASH, "DT_HASH"), (0x6ffffef5, SHT_GNU_HASH, "DT_GNU_HASH"), (0x6ffffff0, SHT_GNU_VERSYM, "DT_VERSYM"),
    (0x6ffffffe, SHT_GNU_VERNEED, "DT_VERNEED"), (0x6ffffffc, SHT_GNU_VERDEF, "DT_VERDEF")]

/-- The table the dynamic tag `t` names: the file's one allocated section
of type `ty`, if the tag is its address. -/
def tagSection (t ty : Nat) : Option Section := do
  let a ← f.tag t
  match f.sections.filter (fun s => s.alloc && s.type == ty) with
  | [s] => if s.addr == a then some s else none
  | _ => none

/-- The loadable segments whose file range contains `e_phoff`. Linux
(`load_elf_binary`, from 5.18) sets `AT_PHDR` from each of them in turn,
so the last one wins; earlier kernels took `e_phoff` in the first
loadable segment's mapping. Two segments can map the same file bytes at
different addresses without overlapping in memory (PR 21's tenth
review), so the reader asks for exactly one (`dynamicErrors`), the first
loadable segment, where both rules agree. -/
def phdrLoads : List Segment :=
  f.loads.filter fun g => g.offset ≤ f.header.phoff && f.header.phoff < g.offset + g.filesz

/-- The program-header table's address as the kernel passes it to the
loader (`AT_PHDR`): `e_phoff` in the mapping of the one loadable segment
whose file range contains it (`phdrLoads`); `none` if there is not
exactly one. -/
def phdrAddr : Option Nat :=
  match f.phdrLoads with
  | [g] => some (g.vaddr + (f.header.phoff - g.offset))
  | _ => none

/-- **The loader's metadata** (PR 21's sixth review): the ranges the
dynamic loader reads while it applies the relocations, the dynamic
section (and `PT_DYNAMIC`), `.interp` (`PT_INTERP`), the hash tables, the
dynamic symbol table and its strings, the version tables and the dynamic
relocation tables (the sections, and the ranges `DT_RELA`/`DT_RELASZ`,
`DT_JMPREL`/`DT_PLTRELSZ` and `DT_STRTAB`/`DT_STRSZ` name; PR 21's seventh
review: the ranges `DT_HASH`, `DT_GNU_HASH`, `DT_VERSYM`, `DT_VERNEED` and
`DT_VERDEF` name, from the tag's address over its table, at least a
byte, and the program-header table at `AT_PHDR`). A relocation writing
there could change an entry the loader has yet to consume, so that its
actual writes would not be `dynTargets`. `PT_INTERP`'s range is
`[p_vaddr, interpEnd g)`: to `p_vaddr + p_memsz` here (`loaderMeta`),
to the end of the name the loader reads (`p_filesz`) for the TLS
initialization image (`tlsErrors`). -/
def loaderMetaWith (interpEnd : Segment → Nat) : List (Nat × Nat) :=
  -- The dynamic symbol table found once, not once per section.
  let dsym := f.dynsymSection
  let dynsymLink (s : Section) := (dsym.map (·.link == s.index)).getD false
  ((f.sections.filter fun s => s.alloc &&
      ([SHT_DYNAMIC, SHT_HASH, SHT_GNU_HASH, SHT_DYNSYM, SHT_GNU_VERDEF, SHT_GNU_VERNEED, SHT_GNU_VERSYM].contains s.type ||
        s.type == SHT_RELA && f.dynRelocs.any (·.index == s.index) ||
        s.type == SHT_STRTAB && dynsymLink s)).map fun s => (s.addr, s.addr + s.size)) ++
  ((f.segments.filter fun g => g.type == PT_DYNAMIC).map fun g => (g.vaddr, g.vaddr + g.memsz)) ++
  ((f.segments.filter fun g => g.type == PT_INTERP).map fun g => (g.vaddr, interpEnd g)) ++
  ([(7, 8), (23, 2), (5, 10)].filterMap fun (t, sz) => do
    let a ← f.tag t
    let n ← f.tag sz
    pure (a, a + n)) ++
  (lookupTags.filterMap fun (t, ty, _) => (f.tag t).map fun a =>
    (a, a + max 1 (((f.tagSection t ty).map (·.size)).getD 1))) ++
  (f.phdrAddr.map fun a => (a, a + 56 * f.header.phnum)).toList

/-- The loader's metadata (`loaderMetaWith`), `PT_INTERP` to its `p_memsz`. -/
def loaderMeta : List (Nat × Nat) := f.loaderMetaWith fun g => g.vaddr + g.memsz

/-! ### Foreign thread-local storage

Our units have no thread-local objects: lean-cc refuses, at intake
(`slice.global`), every thread-local definition it retains and every
reference that needs a thread-local symbol, after elaboration and
pruning (`sizeof own` needs none; a `static _Thread_local`
definition in a system header with no symbol attribute (no `used`,
`section`, ...), like such a header helper that alone refers to one,
is pruned unless a retained definition reaches it, `Slice.prune`; an unused
thread-local declaration, which needs no object, passes; TLS in our units is
milestone 9). Another
object of the link may have them, and a Lake executable always does
(the Lean runtime's), so the file has a `PT_TLS` segment and its
thread-local sections (gABI, *Thread-Local Storage*; docs/TRUST.md,
*Foreign thread-local storage*): its initialization image, which
holds the `.tdata` sections, and its zero-filled tail, which holds
the `.tbss` ones, each possibly with padding, and either of which may
be absent or empty. The kernel ignores `PT_TLS`. The dynamic loader reads it to lay
out the main thread's TLS block, which it allocates outside the image, as
glibc's dynamic loader allocates the thread control block of every
dynamically linked executable, `PT_TLS` or not (a static glibc's
startup sets up its own; the driver's freestanding startup sets up
neither, docs/DRIVER.md), and copies the
initialization image into it, reading the image's memory and writing
nothing in the image (trusted).
A later thread's block would be the thread library's (possibly in
storage a foreign component supplies, such as a thread stack it
allocates), but the current guarantee is single-threaded: a thread
start (a successful `pthread_create`, or a
foreign component's own thread) is to be announced in the first
response it can affect, possibly a call into the units before
`pthread_create` returns, as the bad operation `EnvOp.threadStart`,
which the target's `Open.Ops` has no rule for (and a thread-creating
function's contract is to require the announcement in its success
responses; docs/C-SEMANTICS.md, *Restrictions*, 16, has the
exceptions). The end of the
main thread before the process (`thrd_exit` or `pthread_exit` on the
only thread, after which the `atexit` handlers run with its
thread-local objects dead) is likewise to be announced, as
`EnvOp.threadExit`, which has no rule either: such an execution is not
covered from the exit on. So `PT_TLS` maps nothing: the initialization image is bytes
of a loadable segment, and `.tdata` is a foreign section like any other,
its contents opaque (`ImageCheck.foreignPieces`), while `.tbss` is no
memory of the image and is left out: its link addresses only place it
in the TLS block (at offset `sh_addr - p_vaddr`). A thread-local symbol's value
(`st_value`) is an offset in the TLS block, not an address: it labels
no byte of the image (`definedSymbols`). The reader asks (`tlsErrors`;
each refusal names its program or section header, or its symbol):

* at most one `PT_TLS`;
* `p_filesz ≤ p_memsz`, and `p_align` a power of two (1 included; the
  gABI also allows 0 for none, which this profile refuses) modulo which
  `p_vaddr` and `p_offset` are congruent (the gABI's rule, which admits
  a nonzero residue; glibc keeps it in every thread's block); `p_align`
  and `p_memsz` at most `2 ^ 47` (`tlsAlignMax`, `tlsSizeMax`), so that
  the loader's layout arithmetic cannot overflow;
* the initialization image, if not empty, mapped from the file, readable
  and not executable, at `p_vaddr` by one loadable segment (`p_offset`
  the file offset that segment maps there), and its file bytes in no
  other loadable segment's declared file range `[p_offset, p_offset +
  p_filesz)`, so the sections and metadata the reader reads by address
  never reach them elsewhere (the kernel may still map a file page they
  share with a neighbouring segment twice, as padding no check reads); not at address 0; and sharing no byte used
  for checking or as loader metadata, other than its own (the reader
  reads `.tdata` as a foreign section, `rawSection`, and the loader
  copies the image into the main thread's block): by address, none of
  the loader's metadata
  (`loaderMetaWith`: the ranges it reads while it applies the
  relocations, which it lists, among them the program-header table at
  `AT_PHDR` and the interpreter's name, `p_filesz` bytes at
  `PT_INTERP`'s address; ranges read later, such as `DT_INIT_ARRAY`'s,
  are not listed: in GNU ld's layout they are ordinary sections, which
  the image must not meet, and what the startup reads there is the
  environment's, docs/TRUST.md, *The dynamic loader*), no nonempty
  allocated section that is not thread-local, and no range a program
  header describes (its `p_vaddr` or `p_offset` and `p_filesz`) but
  those of a `PT_NULL`, a loadable one, `PT_GNU_STACK`, `PT_GNU_RELRO`
  or `PT_TLS` itself (so not a note's payload, `PT_GNU_PROPERTY`'s or
  `PT_DYNAMIC`'s); by file offset, not the file header, the
  program-header or section-header table (whose entries include
  `PT_TLS`'s own), another section's contents (allocated or not, an
  allocated `SHT_NULL` entry included) or such a described range;
* every thread-local section (`SHF_TLS`) allocated, data
  (`SHT_PROGBITS` or `SHT_NOBITS`, which `parse` checks once the
  section names are decoded, before it reads the symbol, relocation and
  dynamic tables by their types; not executable) and inside
  `PT_TLS`: one with contents (a `.tdata`; there may be several) within
  the initialization image, at the file offset `PT_TLS` maps there, a
  `SHT_NOBITS` one (a `.tbss`) within the zero-filled range
  `[p_vaddr + p_filesz, p_vaddr + p_memsz)` (which may also hold
  padding before it), each with its
  alignment (`sh_addralign`, 0 or a power of two) at most `p_align` and
  met by its address, so met in every thread's copy, and no two of them
  sharing bytes of the block; no thread-local section without a
  `PT_TLS`;
* (the other allocated sections, above: so that no byte the check relies
  on, our pieces, which `ImageCheck.place` refuses in a thread-local
  section, the loader's metadata or the other sections, is a byte of
  the image);
* every defined thread-local symbol of nonzero size in a thread-local
  section, or at `SHN_ABS` (GNU ld's absolute alias of one, also a TLS
  offset); no other symbol in a thread-local section, in the symbol
  table or the dynamic one, but GNU ld's markers `tlsBound` lists, left
  out of the view, and, in the symbol table, a section or file symbol;
  and no symbol the
  view keeps, whatever its section index, labelling a byte of the
  initialization image.

The reader reads no field from a thread-local section (`readAddr`), and
`__dso_handle` takes no extent from one (`dsoHandleSize`). Thread-local
dynamic symbols stay refused (`dynamicErrors`), and so do the TLS
dynamic relocations (`dynRelocErrors`): a TLS block a shared library
defines or binds to is not covered. -/

/-- The bounds of the arrays GNU ld's default script provides, which,
for an empty array, take the index of a neighbouring section. -/
def ldArrayBounds : List String :=
  ["__preinit_array_start", "__preinit_array_end", "__init_array_start",
   "__init_array_end", "__fini_array_start", "__fini_array_end"]

/-- Size-0 linker markers at a thread-local boundary (the cases are
the definition's). They label no byte the model uses, and are left out
of the view like the thread-local symbols (*Foreign thread-local
storage*). -/
def tlsBound (y : Symbol) : Bool :=
  y.size == 0 && y.shndx < SHN_LORESERVE &&
    match f.sections[y.shndx]? with
    | some s => (y.type == STT_NOTYPE && ((s.tls && ((y.name == "__start_" ++ s.name && y.value == s.addr) ||
        (ldArrayBounds.contains y.name && y.value == (if s.nobits then s.addr else s.addr + s.size)) ||
        (("__start_".isPrefixOf y.name || "__stop_".isPrefixOf y.name) && y.value == s.addr + s.size))) ||
        (y.name == "__tdata_start" && f.segments.any fun g => g.type == PT_TLS && g.vaddr == y.value))) ||
      ((y.type == STT_NOTYPE || y.type == STT_OBJECT) && !s.tls && y.value == s.addr + s.size &&
        f.segments.any fun g => g.type == PT_TLS && g.filesz > 0 && g.vaddr == y.value)
    | none => false

/-- Every defined symbol, local ones included, except section and file
symbols, thread-local ones, whose value is an offset in a TLS block,
not an address, and those `tlsBound` accepts (*Foreign thread-local
storage*). -/
def definedSymbols : List Symbol :=
  f.symbols.filter fun s =>
    s.defined && s.index != 0 && s.type != STT_SECTION && s.type != STT_FILE && s.type != STT_TLS &&
      !f.tlsBound s

/-- The global and weak symbols the file defines in its dynamic symbol
table. -/
def dynDefs : List Symbol := f.dynsyms.filter fun d => d.index != 0 && d.defined && d.isGlobal

/-- The `PT_TLS` program headers. -/
def tlsSegs : List Segment := f.segments.filter (·.type == PT_TLS)

/-- The largest `p_align` of a `PT_TLS` the reader accepts: `2 ^ 47`. -/
def tlsAlignMax : Nat := 2 ^ 47

/-- The largest `p_memsz` of a `PT_TLS` the reader accepts: `2 ^ 47`. -/
def tlsSizeMax : Nat := 2 ^ 47

/-- **Foreign thread-local storage** (see the section documentation). -/
def tlsErrors : R Unit := do
  for s in f.sections do
    if s.flags &&& SHF_TLS != 0 && !s.alloc then
      throw (.badSection s.index s!"thread-local section {s.name} is not allocated (SHF_ALLOC)")
    -- Data only: no thread-local section is code (nor a table the reader
    -- reads, which `parse` refuses).
    if s.tls && s.exec then
      throw (.badSection s.index s!"thread-local section {s.name} is executable (SHF_EXECINSTR)")
  match f.tlsSegs with
  | [] =>
    for s in f.sections do
      if s.tls then throw (.badSection s.index s!"thread-local section {s.name} without a PT_TLS segment")
  | [g] =>
    if g.filesz > g.memsz then throw (.badSegment g.index "PT_TLS: p_filesz exceeds p_memsz")
    if g.align == 0 || g.align &&& (g.align - 1) != 0 then
      throw (.badSegment g.index s!"PT_TLS: p_align {g.align} is not a power of two")
    if g.align > tlsAlignMax then
      throw (.badSegment g.index s!"PT_TLS: p_align {hex g.align} is above {hex tlsAlignMax}")
    if g.memsz > tlsSizeMax then
      throw (.badSegment g.index s!"PT_TLS: p_memsz {hex g.memsz} is above {hex tlsSizeMax}")
    -- The gABI's rule, which admits a nonzero residue; glibc keeps it in
    -- every thread's block (`l_tls_firstbyte_offset`).
    if g.vaddr % g.align != g.offset % g.align then
      throw (.badSegment g.index s!"PT_TLS: p_vaddr {hex g.vaddr} and p_offset {hex g.offset} are not congruent modulo p_align {g.align}")
    let lo := g.vaddr
    let mid := g.vaddr + g.filesz
    let hi := g.vaddr + g.memsz
    if g.filesz > 0 then
      -- glibc rebases `l_tls_initimage` only when nonzero, so a PIE's
      -- image at 0 would be copied from address 0.
      if lo == 0 then throw (.badSegment g.index "PT_TLS: a nonempty initialization image at address 0")
      unless f.loads.any (fun l => l.read && l.vaddr ≤ lo && mid ≤ l.vaddr + l.filesz &&
          g.offset == l.offset + (lo - l.vaddr)) do
        throw (.badSegment g.index s!"PT_TLS: its initialization image [{hex lo}, {hex mid}) is not mapped from the file, readable, at p_vaddr by one loadable segment")
      -- Data only: no loadable segment that maps it is executable (the
      -- loader's view takes a section's permissions from its segment).
      if let some l := f.loads.find? fun l => l.exec && l.vaddr < mid && lo < l.vaddr + l.memsz then
        throw (.badSegment g.index s!"PT_TLS: its initialization image [{hex lo}, {hex mid}) is in the executable loadable segment {l.index} (PF_X)")
      -- The interpreter's name as the loader reads it, `p_filesz` bytes
      -- (`dynamicErrors`), not `loaderMeta`'s `p_memsz` range.
      let ranges := f.loaderMetaWith fun i => i.vaddr + i.filesz
      if ranges.any (fun (a, b) => a < b && lo < b && a < mid) then
        throw (.badSegment g.index s!"PT_TLS: its initialization image [{hex lo}, {hex mid}) meets the dynamic loader's metadata")
    for s in f.sections do
      if s.tls then
        if s.align &&& (s.align - 1) != 0 then
          throw (.badSection s.index s!"thread-local section {s.name}: sh_addralign {s.align} is not 0 or a power of two")
        if s.align > g.align || (s.align > 1 && s.addr % s.align != 0) then
          throw (.badSection s.index s!"thread-local section {s.name}: its alignment {s.align} is not met in PT_TLS (p_align {g.align})")
        if s.nobits then
          unless mid ≤ s.addr && s.addr + s.size ≤ hi do
            throw (.badSection s.index s!"thread-local SHT_NOBITS section {s.name} is not inside PT_TLS's zero-filled tail [{hex mid}, {hex hi})")
        else
          unless lo ≤ s.addr && s.addr + s.size ≤ mid do
            throw (.badSection s.index s!"thread-local section {s.name} is not inside PT_TLS's initialization image [{hex lo}, {hex mid})")
          unless s.offset == g.offset + (s.addr - lo) do
            throw (.badSection s.index s!"thread-local section {s.name}: its file offset {hex s.offset} is not the one PT_TLS maps to its address")
      else if g.filesz > 0 && s.alloc && s.size > 0 && s.addr < mid && lo < s.addr + s.size then
        throw (.badSection s.index s!"section {s.name} meets PT_TLS's initialization image [{hex lo}, {hex mid})")
    -- No two thread-local sections share bytes of the TLS block (the
    -- initialization image or the tail).
    let ts := f.sections.filter fun s => s.tls && s.size > 0
    for s in ts do
      if let some t := ts.find? fun t => t.index < s.index && t.addr < s.addr + s.size && s.addr < t.addr + t.size then
        throw (.badSection s.index s!"thread-local section {s.name} meets the thread-local section {t.name} (section header {t.index})")
    if g.filesz > 0 then
      -- The initialization image's bytes in the file, `[fo, fe)`: no other
      -- bytes the reader reads, by file offset (the file's header and
      -- tables, every other section's contents) or by address (what a
      -- program header other than a loadable one, `PT_GNU_STACK` or
      -- `PT_GNU_RELRO` names: `PT_DYNAMIC`, `PT_INTERP`, a note,
      -- `PT_GNU_PROPERTY`, `PT_GNU_EH_FRAME`, ...).
      let fo := g.offset
      let fe := g.offset + g.filesz
      let meets (a n : Nat) : Bool := n > 0 && a < fe && fo < a + n
      if meets 0 64 || meets f.header.phoff (56 * f.header.phnum) || meets f.header.shoff (64 * f.header.shnum) then
        throw (.badSegment g.index s!"PT_TLS: its initialization image's file bytes [{hex fo}, {hex fe}) meet the file header or a header table")
      -- In no other loadable segment's declared file range (mapped there
      -- at another address, where a read by address, such as the
      -- interpreter's name, would meet them; a shared page's padding,
      -- which the kernel may map twice, is read by no check).
      for l in f.loads do
        if meets l.offset l.filesz && !(l.vaddr ≤ lo && mid ≤ l.vaddr + l.filesz && fo == l.offset + (lo - l.vaddr)) then
          throw (.badSegment l.index s!"loadable segment {l.index} maps PT_TLS's initialization image's file bytes [{hex fo}, {hex fe}) at another address")
      for s in f.sections do
        if !s.tls && !s.nobits && (s.type != 0 || s.alloc) && meets s.offset s.size then
          throw (.badSection s.index s!"section {s.name}'s file bytes meet PT_TLS's initialization image at file offsets [{hex fo}, {hex fe})")
      for h in f.segments do
        if ![0, PT_LOAD, PT_TLS, PT_GNU_STACK, PT_GNU_RELRO].contains h.type &&
            (meets h.offset h.filesz || (h.filesz > 0 && h.vaddr < mid && lo < h.vaddr + h.filesz)) then
          throw (.badSegment h.index s!"its bytes meet PT_TLS's initialization image [{hex lo}, {hex mid}) (program header {g.index})")
  | g :: h :: _ => throw (.badSegment h.index s!"a second PT_TLS (the first is program header {g.index})")
  -- A defined thread-local symbol, which the view leaves out
  -- (`definedSymbols`), names a thread-local section, is `SHN_ABS`
  -- (GNU ld's absolute alias of one, a TLS offset) or has size 0 (GCC's
  -- zero-length array). Every symbol the
  -- view keeps is outside the thread-local sections: `.tdata`'s bytes
  -- are the initialization image, opaque to the model, and `.tbss` is no
  -- storage of the image.
  let secs := f.sections.toArray
  for y in f.symbols do
    if y.defined && y.index != 0 then
      let inTls := y.shndx < SHN_LORESERVE && (secs[y.shndx]?.map (·.tls)).getD false
      if y.type == STT_TLS then
        unless inTls || y.shndx == SHN_ABS || y.size == 0 do
          throw (.badSymbol y.index s!"thread-local symbol {y.name} is not defined in a thread-local section")
      else if inTls && y.type != STT_SECTION && y.type != STT_FILE && !f.tlsBound y then
        throw (.badSymbol y.index s!"symbol {y.name} is defined in a thread-local section but is not STT_TLS")
  -- Likewise in the dynamic symbol table (whose thread-local symbols
  -- `dynamicErrors` refuses).
  for d in f.dynsyms do
    if d.defined && d.index != 0 && d.type != STT_TLS && !f.tlsBound d &&
        d.shndx < SHN_LORESERVE && (secs[d.shndx]?.map (·.tls)).getD false then
      throw (.dynamic s!"dynamic symbol {d.name} (entry {d.index}) is defined in a thread-local section but is not STT_TLS")
  -- No symbol the view keeps (by its value: an `SHN_ABS` one included)
  -- labels a byte of the initialization image.
  if let [g] := f.tlsSegs then
    let lo := g.vaddr
    let mid := g.vaddr + g.filesz
    let meets (y : Symbol) : Bool := g.filesz > 0 && y.value < mid && lo < y.value + max y.size 1
    if let some y := f.definedSymbols.find? meets then
      throw (.badSymbol y.index s!"symbol {y.name} labels bytes of PT_TLS's initialization image [{hex lo}, {hex mid})")
    -- (A thread-local dynamic symbol's value is an offset, not an
    -- address: `dynamicErrors` refuses it for what it is.)
    if let some d := (f.dynDefs.filter fun d => d.type != STT_TLS && !f.tlsBound d).find? meets then
      throw (.dynamic s!"dynamic symbol {d.name} (entry {d.index}) labels bytes of PT_TLS's initialization image [{hex lo}, {hex mid})")

/-! ### Position-independent executables (milestone 6)

docs/design/CODE-MODELS.md, section 4. A PIE is an `ET_DYN` file with
a program interpreter and `DF_1_PIE`; the reader requires the loader's
(`Loader.interp`: the psABI's under glibc's loader); the kernel loads it at a bias
`β` it chooses (`BiasOk`) and the dynamic loader writes the run-time
value of every bias relocation (`biasRelocs`) into its field before
`e_entry` (docs/TRUST.md, *The dynamic loader*). `toRawImage` reads it
at bias 0: at its link addresses, with each bias relocation's field
holding its value at bias 0 (`RawSection.withBias`). `dataByteAt` and
`codeByteAt` below are the memory the loader makes of it at a bias `β`.
Static PIEs and PIEs whose first loadable segment is not at 0 or whose
segments end past `pieSpan` are refused.

A shared object (docs/design/CODE-MODELS.md, section 10) is a file of
which `isShared` holds (`ET_DYN` without `PT_INTERP`, a syntactic
predicate) and which the reader then accepts: `dynamicErrors` and
`toRawImage` require its dynamic linking information without
`DF_1_PIE` (with it, the file is a static PIE, refused). It is read as a PIE is,
at bias 0, with the PIE's bias relocations but for an `R_X86_64_64`
naming its own object, which is not one in a shared object
(`selfObjects`): `ld.so` maps it at one page-aligned bias of its choosing
(docs/TRUST.md, *Shared objects*).
What differs: no program interpreter and no requirement of a
`PT_PHDR` first (one, when present, is validated as for a PIE), `e_entry`
(decoded with the header) not validated as a startup address
(`toRawImage`, `ImageCheck.entryProblemsOf`), `DT_SONAME`
accepted, each loadable segment's `p_align` a positive multiple of the
page (`sharedLayoutErrors`), and its exports checked
(`ImageCheck.sharedExportProblems`). -/

def R_X86_64_RELATIVE := 8
/-- `DT_FLAGS_1`'s `DF_1_PIE`. -/
def DF_1_PIE := 0x08000000

/-- The file is loaded at a bias (`ET_DYN`): a position-independent
executable, or a shared object (`isShared`); the reader requires the
rest, `dynamicErrors` and `toRawImage`. -/
def isPie : Bool := f.header.type == ET_DYN

/-- The file is a shared object: `ET_DYN` without a program interpreter
(`toRawImage` refuses one with `DF_1_PIE`, a static PIE). -/
def isShared : Bool := f.header.type == ET_DYN && !f.segments.any (·.type == PT_INTERP)

/-- `DT_SONAME`: the checker's profile accepts it only in a shared object
(the ELF gABI has an executable's ignored; this checker refuses it). -/
def DT_SONAME := 14

/-- glibc's `dl_new_hash`, the `DT_GNU_HASH` hash of a name: from 5381,
`h * 33 + c` for each byte, modulo `2 ^ 32`. -/
def _root_.VerifiedCC.Target.Elf.gnuHash (name : String) : Nat :=
  name.toUTF8.foldl (fun h c => (h * 33 + c.toNat) % 2 ^ 32) 5381

/-- glibc's `_dl_elf_hash`, the `DT_HASH` hash of a name: for each byte,
`h = (h << 4) + c` (32 bits), its top nibble `g` folded in at bits 4 to
7 and then cleared. -/
def _root_.VerifiedCC.Target.Elf.elfHash (name : String) : Nat :=
  name.toUTF8.foldl (fun h c =>
    let h := ((h <<< 4) + c.toNat) % 2 ^ 32
    (h ^^^ ((h / 2 ^ 28) <<< 4)) % 2 ^ 28) 0

/-- An entry glibc's `check_match` does not skip whatever the version
asked for: `st_value` nonzero unless `SHN_ABS` or `STT_TLS` (#169's
tenth review: an absolute symbol of value 0 is a match), and a type it
looks up (`ALLOWED_STT`: no type, object, function, common, TLS,
indirect function; #169's ninth review). -/
def lookupCandidate (d : Symbol) : Bool :=
  (d.value != 0 || d.shndx == SHN_ABS || d.type == STT_TLS) &&
    [STT_NOTYPE, STT_OBJECT, STT_FUNC, STT_COMMON, STT_TLS, STT_GNU_IFUNC].contains d.type

/-- The `n`-byte word at offset `k` of the contents of section `s`
(callers check `k + n ≤ s.size`; `parseSectionRaw` that the contents
are in the file). -/
def secWord (s : Section) (k n : Nat) : Nat := le f.bytes (s.offset + k) n

/-- The lookup table glibc walks: `DT_GNU_HASH`'s (`true`) if the tag is
there (glibc then ignores `DT_HASH`), else `DT_HASH`'s; `none` if the
tag's table is not the file's one of its type, or there is no tag. Read
once per file by `selfObjects` (#169's fourteenth review). -/
def lookupTable : Option (Bool × Section) :=
  if (f.tag 0x6ffffef5).isSome then (f.tagSection 0x6ffffef5 SHT_GNU_HASH).map (true, ·)
  else if (f.tag 4).isSome then (f.tagSection 4 SHT_HASH).map (false, ·)
  else none

/-- Where glibc's lookup of `name` walks in the table `t`
(`lookupTable`; `lookupFinds`): the bucket of its hash and the hash bits
a chain entry must match (`DT_GNU_HASH`; 0 for `DT_HASH`), or `none` if
the walk finds nothing: no table, no bucket, or a Bloom filter bit of
the name clear. -/
def lookupStart (t : Option (Bool × Section)) (name : String) : Option (Nat × Nat) := Id.run do
  let w (s : Section) (k n : Nat) : Nat := le f.bytes (s.offset + k) n
  match t with
  | some (true, s) =>
    let h := gnuHash name
    let nb := w s 0 4
    let bloom := w s 8 4
    let shift := w s 12 4
    let chain := 16 + 8 * bloom + 4 * nb
    if nb == 0 || bloom == 0 || chain > s.size then return none
    let word := w s (16 + 8 * ((h / 64) % bloom)) 8
    unless (word >>> (h % 64)) % 2 == 1 && (word >>> ((h >>> shift) % 64)) % 2 == 1 do return none
    return some (h % nb, h >>> 1)
  | some (false, s) =>
    let h := elfHash name
    let nb := w s 0 4
    if nb == 0 then return none
    return some (h % nb, 0)
  | none => return none

/-- The reader's candidate walk of bucket `b` of the table `t`
(`lookupTable`; `lookupFinds`), after glibc's, for every name at once:
for each hash bits and name (`lookupStart`), the first entry of the
chain, before its end, with those bits and that name that passes the
reader's type-and-value filter (`lookupCandidate`, glibc's `check_match`
in those respects only: binding, visibility and versions are left to
other checks). With `keep` everywhere
true, the first entry of those bits and that name whatever it is:
musl's walk (`muslLookupDiffers`). -/
def lookupWalk (t : Option (Bool × Section)) (syms : Array Symbol) (b : Nat) (keep : Symbol → Bool := lookupCandidate) :
    Std.HashMap (Nat × String) Nat := Id.run do
  let w (s : Section) (k n : Nat) : Nat := le f.bytes (s.offset + k) n
  let note (m : Std.HashMap (Nat × String) Nat) (bits i : Nat) : Std.HashMap (Nat × String) Nat :=
    match syms[i]? with
    | some d => if keep d then m.insertIfNew (bits, d.name) i else m
    | none => m
  let mut m : Std.HashMap (Nat × String) Nat := {}
  match t with
  | some (true, s) =>
    let nb := w s 0 4
    let off := w s 4 4
    let bloom := w s 8 4
    let chain := 16 + 8 * bloom + 4 * nb
    let nc := (s.size - chain) / 4
    if nb == 0 || bloom == 0 || chain > s.size then return m
    let mut i := w s (16 + 8 * bloom + 4 * b) 4
    for _ in [0:nc] do
      if i < off || off + nc ≤ i || i == 0 then return m
      let hv := w s (chain + 4 * (i - off)) 4
      m := note m (hv >>> 1) i
      if hv % 2 == 1 then return m
      i := i + 1
    return m
  | some (false, s) =>
    let nb := w s 0 4
    let nc := w s 4 4
    if nb == 0 then return m
    let mut i := w s (8 + 4 * b) 4
    for _ in [0:nc] do
      if i == 0 || nc ≤ i then return m
      m := note m 0 i
      i := w s (8 + 4 * (nb + i)) 4
    return m
  | none => return m

/-- **glibc's lookup of `name` in the executable finds dynamic symbol
`idx`** (#169's fourth review): the walk `do_lookup_x` makes, with the
`DT_GNU_HASH` table if there is one (glibc then ignores `DT_HASH`), else
the `DT_HASH` table. For `DT_GNU_HASH`, both of the name's Bloom filter
bits are set, and the chain from its bucket reaches `idx` before any other
entry of that hash and name, and before a chain end. For `DT_HASH`, the
chain from its bucket reaches `idx` before any other symbol of that name,
and before index 0. An entry of that name that glibc's `check_match`
skips whatever the version, one with `st_value` 0 (not `SHN_ABS` or
`STT_TLS`) or of
a type it does not look up (`lookupCandidate`), is passed over, as
glibc passes over it (#169's ninth review); any other entry of that name
ends the walk. Version matching is not walked: the relocation's
symbol is the definition itself, so its version entry is the definition's,
and the reader requires every version index above 1 to name an entry
(`lookupTableErrors`), and `selfObjectIn` one with a nonzero hash
(`zeroHashVersions`; #169's fourteenth review), so that glibc looks it
up with that version and `check_match` accepts the definition (docs/TRUST.md,
*The dynamic loader*; #169's fifth review). `syms` is the dynamic symbol
table as an array, made once per file. Each walk takes at most as many
steps as the chain has entries; otherwise, or with no table, `false`.
The walk is split at its bucket (`lookupStart`, then `lookupWalk`), so
that names of one bucket share one walk (`selfObjects`; #169's twelfth
review). -/
def lookupFinds (syms : Array Symbol) (idx : Nat) (name : String) : Bool :=
  match f.lookupStart f.lookupTable name with
  | some (b, bits) => (f.lookupWalk f.lookupTable syms b)[(bits, name)]? == some idx
  | none => false

/-- An entry musl's `find_sym2` accepts once its walk has stopped at it
(`ldso/dynlink.c:326–335`): defined (an undefined entry is accepted
when `need_def` is 0, as for non-PLT relocations and `dlsym`: see
`muslLookupDiffers`), `st_value`
nonzero unless `STT_TLS` (an absolute entry of value 0 included), a type
of `OK_TYPES` (no type, object, function, common, TLS: not an indirect
function) and a binding of `OK_BINDS` (global, weak, GNU unique). -/
def muslEligible (d : Symbol) : Bool :=
  d.defined && (d.value != 0 || d.type == STT_TLS) &&
    [STT_NOTYPE, STT_OBJECT, STT_FUNC, STT_COMMON, STT_TLS].contains d.type &&
    [STB_GLOBAL, STB_WEAK, STB_GNU_UNIQUE].contains d.bind

/-- **Where musl's lookup in this file and the reader's walk differ**
(MUSL-SH-3), for the names of the dynamic symbols (every name a walk of
the reader's is made for: `selfObjects`, `ImageCheck.sharedExportProblems`):
the first such name, with whether the difference is an undefined
first entry of nonzero value, or `none`. musl's `gnu_lookup` and `sysv_lookup`
(`ldso/dynlink.c:255`, `:270`) stop at the first entry of the chain with
the name's hash bits and name (no version table is read: under musl's
loader the reader refuses them), and `find_sym2` (`:312`) takes it if it
is eligible (`muslEligible`), else moves to the next object. The
reader's walk (`lookupWalk`) passes over an entry its type-and-value
filter rejects (`lookupCandidate`) and goes on in the same chain. The two find the
same entry of this file, or both none, unless the first entry is one
the reader's filter passes over and a later one is not, or the first entry is a
candidate of one and not the other. An undefined first entry of nonzero
value (a canonical PLT address, for example) counts as a difference too,
whatever its type and binding: musl accepts such an entry, when its
other `find_sym2` tests pass, where `need_def` is 0 (non-PLT relocations,
`dlsym`), and
the reader refuses the shape rather than model that. Each bucket is
walked twice, once each way. -/
def muslLookupDiffers : Option (String × Bool) := Id.run do
  let syms := f.dynsyms.toArray
  let t := f.lookupTable
  let mut walks : Std.HashMap Nat (Std.HashMap (Nat × String) Nat × Std.HashMap (Nat × String) Nat) := {}
  for d in f.dynsyms do
    if d.index != 0 then
      if let some (b, bits) := f.lookupStart t d.name then
        unless walks.contains b do walks := walks.insert b (f.lookupWalk t syms b, f.lookupWalk t syms b (fun _ => true))
        if let some (g, m) := walks[b]? then
          let first := (m[(bits, d.name)]?).bind (syms[·]?)
          let musl := (first.filter muslEligible).map (·.index)
          let pltAddr := first.any fun e => !e.defined && e.value != 0
          if pltAddr then return some (d.name, true)
          if g[(bits, d.name)]? != musl then return some (d.name, false)
  return none

/-- The version indices whose defining entry's hash is 0: a
`DT_VERNEED` auxiliary entry's `vna_other` with `vna_hash` 0, or a
`DT_VERDEF` entry's `vd_ndx` with `vd_hash` 0 (not `VER_FLG_BASE`, which
defines no index). A zero hash can be a version name's true hash, and
GNU ld emits one (#169's fourteenth review); glibc then looks a symbol
of that version up unversioned, so its relocations are not taken for
bias relocations (`selfObjectIn`). The tables are read as
`lookupTableErrors` checks them, each walk at most its count long. -/
def zeroHashVersions : Std.HashSet Nat := Id.run do
  let mut z : Std.HashSet Nat := {}
  if let some s := f.tagSection 0x6ffffffe SHT_GNU_VERNEED then
    let mut p := 0
    for _ in [0:min ((f.tag 0x6fffffff).getD 0) s.size] do
      let mut q := p + f.secWord s (p + 8) 4
      for _ in [0:min (f.secWord s (p + 2) 2) s.size] do
        if f.secWord s q 4 == 0 then z := z.insert (f.secWord s (q + 6) 2 % 0x8000)
        let nx := f.secWord s (q + 12) 4
        if nx == 0 then break
        q := q + nx
      let nx := f.secWord s (p + 12) 4
      if nx == 0 then break
      p := p + nx
  if let some s := f.tagSection 0x6ffffffc SHT_GNU_VERDEF then
    let mut p := 0
    for _ in [0:min ((f.tag 0x6ffffffd).getD 0) s.size] do
      unless f.secWord s (p + 2) 2 &&& 1 == 1 do
        if f.secWord s (p + 8) 4 == 0 then z := z.insert (f.secWord s (p + 4) 2 % 0x8000)
      let nx := f.secWord s (p + 16) 4
      if nx == 0 then break
      p := p + nx
  return z

/-- Whether dynamic symbol `i`'s version (its `DT_VERSYM` index, in the
table `vs`) has a zero hash (`zeroHashVersions` `zero`): glibc looks it
up unversioned. -/
def zeroVersioned (vs : Option Section) (zero : Std.HashSet Nat) (i : Nat) : Bool :=
  match vs with
  | some s => zero.contains (f.secWord s (2 * i) 2 % 0x8000)
  | none => false

/-- The object the executable defines that the `R_X86_64_64`
relocation `r` names, if it names one: a global `STT_OBJECT` of the
dynamic symbol table, defined in a section (not `SHN_ABS`, which the
loader does not move). The executable comes first in the loader's
lookup scope, so the loader binds `r` to that definition (a shared
library's object copied into the executable by `R_X86_64_COPY`;
docs/design/CODE-MODELS.md, section 2). A weak one is not: under
`LD_DYNAMIC_WEAK` glibc passes over it for a strong definition later in
the scope. glibc finds the definition by name: the executable's lookup
table must lead to it (`lookupFinds`; #169's second and fourth reviews),
and glibc skips a definition whose `st_value` is 0, which the walk
passes over (`lookupCandidate`). Nor is one whose version has a zero
hash (`unversioned`, `zeroVersioned`), which glibc looks up
unversioned (#169's fourteenth review). -/
def selfObjectIn (syms : Array Symbol) (r : Reloc) (finds : Nat → String → Bool := f.lookupFinds syms)
    (unversioned : Nat → Bool := f.zeroVersioned (f.tagSection 0x6ffffff0 SHT_GNU_VERSYM) f.zeroHashVersions) :
    Option Symbol :=
  if r.type != 1 then none else
  match syms[r.sym]? with
  | some d => if d.index != 0 && d.defined && d.shndx != SHN_ABS && d.bind == STB_GLOBAL && d.type == STT_OBJECT &&
      !unversioned r.sym && finds r.sym d.name then some d
    else none
  | none => none

/-- `selfObjectIn` for every symbol an `R_X86_64_64` dynamic relocation
names, by symbol index, in a PIE (none in an `ET_EXEC` file, whose
relocations are not bias relocations, `isBiasRelocIn`): each symbol is
looked up once, not once per relocation (#169's eighth review), and
each bucket walked once for all its names (`lookupWalk`; #169's twelfth
review), so the walks take at most as many steps as the chains have
entries: in a PIE no two buckets share a chain entry
(`lookupTableErrors`; #169's thirteenth review). `selfObjectIn` depends only
on the relocation's type and symbol, and `finds` here is `lookupFinds
syms` of the symbol and its name (the same `lookupStart` of the same
`lookupTable`, read once, and `lookupWalk` of the same bucket), so
`selfObjectAt` of this map is `selfObjectIn` of the dynamic symbol
table, in a PIE that is not a shared object. None in a shared object (PIC PR 4b): an object a library defines
with default visibility may be preempted by an earlier definition in the
lookup scope (the executable's, say), so the file alone does not
establish that an `R_X86_64_64` naming it resolves into the library,
and the reader does not take it for a bias relocation; our address words
there are then `R_X86_64_RELATIVE` alone (docs/design/CODE-MODELS.md,
section 10). -/
def selfObjects : Std.HashMap Nat Symbol := Id.run do
  if !f.isPie || f.isShared then return {}
  let syms := f.dynsyms.toArray
  let t := f.lookupTable
  let vs := f.tagSection 0x6ffffff0 SHT_GNU_VERSYM
  let zero := f.zeroHashVersions
  -- One relocation per symbol, and the start of each symbol's lookup.
  let mut seen : Std.HashSet Nat := {}
  let mut rels : Array Reloc := #[]
  let mut starts : Std.HashMap Nat (Nat × Nat) := {}
  let mut walks : Std.HashMap Nat (Std.HashMap (Nat × String) Nat) := {}
  for r in f.dynRelocs.flatMap (·.relocs) do
    if r.type == 1 && !seen.contains r.sym then
      seen := seen.insert r.sym
      rels := rels.push r
      if let some d := syms[r.sym]? then
        if let some (b, bits) := f.lookupStart t d.name then
          starts := starts.insert r.sym (b, bits)
          unless walks.contains b do walks := walks.insert b (f.lookupWalk t syms b)
  -- `finds` is asked only of a relocation's own symbol and its name.
  let finds (idx : Nat) (name : String) : Bool :=
    match starts[idx]? with
    | some (b, bits) => ((walks[b]?).bind (·[(bits, name)]?)) == some idx
    | none => false
  let mut m : Std.HashMap Nat Symbol := {}
  for r in rels do
    if let some d := f.selfObjectIn syms r finds (f.zeroVersioned vs zero) then m := m.insert r.sym d
  return m

/-- The object the executable defines that the relocation `r` names
(`selfObjectIn`), read from `selves`, `selfObjects`. -/
def selfObjectAt (selves : Std.HashMap Nat Symbol) (r : Reloc) : Option Symbol :=
  if r.type != 1 then none else selves[r.sym]?

/-- **The bias relocations of a PIE**, `(r_offset, v)`: those the
checker models as bias relocations, whose 8-byte field the loader writes
as `β + v` (trusted, docs/TRUST.md, *The
dynamic loader*). Every `R_X86_64_RELATIVE` (`v = r_addend`, no symbol
lookup, whatever `v` points at) and, in a PIE that is not a shared
object, every `R_X86_64_64` for which `selfObjectIn` finds a qualifying
definition of the executable's (a global object, by section, version
and lookup; a weak one such as `environ` stays symbolic;
`v = st_value + r_addend`: that glibc resolves the reference to the
executable's own definition, by direct binding or by name lookup, is
the trusted fact;
`selfObjects`). None in an
`ET_EXEC` file, which the loader does not move. -/
def biasRelocs : List (Nat × Int) :=
  if !f.isPie then [] else
  let selves := f.selfObjects
  (f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
    if r.type == R_X86_64_RELATIVE then some (r.offset, r.addend)
    else (selfObjectAt selves r).map fun d => (r.offset, d.value + r.addend)

/-- The relocation is a bias relocation (`biasRelocs`), with the
executable's objects the relocations name as `selves`
(`selfObjects`). -/
def isBiasRelocIn (selves : Std.HashMap Nat Symbol) (r : Reloc) : Bool :=
  f.isPie && (r.type == R_X86_64_RELATIVE || (selfObjectAt selves r).isSome)

/-- The fields the dynamic relocations other than the bias relocations
write (`dynTargets` without `biasRelocs`): the bias relocations of our
pieces are `ImageCheck.relativeProblems`'s. -/
def symbolicTargets : List (Nat × Nat) :=
  let selves := f.selfObjects
  ((f.dynRelocs.flatMap (·.relocs)).filter (!f.isBiasRelocIn selves ·)).map fun r =>
    (r.offset, r.offset + f.dynFieldSize r)

/-- The largest `p_align` of the loadable segments, and at least the
page: the kernel loads a PIE at a multiple of it (`BiasOk`). -/
def loadAlign : Nat := f.loads.foldl (fun a g => max a g.align) 4096

/-- The alignment every bias is a multiple of: a PIE's `loadAlign`, which
the kernel rounds its base to; a shared object's page (4096), which is
all `ld.so`'s mapping of a shared object guarantees (upstream glibc 2.34
does not honour a larger `p_align` there; docs/TRUST.md, *The dynamic
loader*; docs/design/CODE-MODELS.md, section 10). -/
def biasAlign : Nat := if f.isShared then 4096 else f.loadAlign

/-- **The biases the transfer covers**: the alignment and address bound
it uses, not which bias the loader picks (trusted,
docs/TRUST.md, *The dynamic loader* and *Shared objects*): a multiple of
`biasAlign`, with every loadable segment, page-rounded, still ending at
most at `2 ^ 47`. For a PIE, `biasAlign` is `loadAlign` (Linux 5.10 on,
`load_elf_binary`'s `maximum_alignment`); for a shared object, which
`ld.so` maps at a bias of its choosing, the page (upstream glibc 2.34's
`_dl_map_segments` guarantees no larger alignment;
docs/design/CODE-MODELS.md, section 10). An `ET_EXEC` file is loaded at
its link addresses (`β = 0`). For a PIE, the kernel's bias is `ELF_PAGESTART(A − v₀)` for a base `A` that is a
multiple of `loadAlign` and the first loadable segment's `p_vaddr` `v₀`,
which the reader requires to be 0 (`toRawImage`), so the bias is `A`;
`maximum_alignment` counts only powers of two, and the reader requires
every `p_align` above 1 to be one. The segments' bound holds for every
base the kernel may choose because the reader keeps them within
`pieSpan` (`pieLayoutErrors`). For a shared object, glibc's first
`mmap` reserves the whole span at a page boundary the kernel chooses in
user space, below `2 ^ 47`, which fixes the bias; the later segments are
mapped at fixed offsets inside it. -/
def BiasOk (β : Nat) : Prop :=
  if f.isPie then β % f.biasAlign = 0 ∧ ∀ g ∈ f.loads, g.pages.2 + β ≤ 2 ^ 47 else β = 0

/-- `DT_RELACOUNT`, which glibc's loader applies as the number of leading
`DT_RELA` entries to treat as relative relocations without reading their
types: 0 or absent in a non-PIE; in a PIE, at most the number of leading
`R_X86_64_RELATIVE` entries of the `DT_RELA` table. -/
def relaCountOk : Bool :=
  match f.tag 0x6ffffff9 with
  | none => true
  | some 0 => true
  | some n => f.isPie &&
    match f.tag 7, f.tag 8 with
    | some a, some sz => match f.dynRelaAt a sz with
      | [rs] => n ≤ rs.relocs.length && (rs.relocs.take n).all (·.type == R_X86_64_RELATIVE)
      | _ => false
    | _, _ => false

/-- The dynamic relocations (see the section documentation). -/
def dynRelocErrors : R Unit := do
  let jmp := (f.jmprel.map (·.index)).getD 0
  -- The dynamic symbols as an array, indexed once per relocation, and a
  -- shared object's defined names (PIC PR 4b), its slot's own symbol's
  -- included when that is defined.
  let syms := f.dynsyms.toArray
  let defNames : Std.HashSet String :=
    if f.isShared then Std.HashSet.ofList ((f.dynsyms.filter fun d => d.index != 0 && d.defined).map (·.name)) else {}
  -- The executable's objects the relocations name, once (#169's seventh
  -- and eighth reviews).
  let selves := f.selfObjects
  -- The nonempty allocated `@nobits` ranges, once (#169's seventeenth
  -- review). A `.tbss` takes no address in the image (*Foreign
  -- thread-local storage*): its link addresses only place it in the TLS
  -- block, and `ld` may give them to the sections after it.
  let nobits := (f.sections.filter fun s => s.alloc && s.nobits && s.size > 0 && !s.tbss).map fun s => (s.addr, s.addr + s.size)
  for rs in f.dynRelocs do
    for (r, i) in rs.relocs.zip (List.range rs.relocs.length) do
      unless [1, 5, 6, 7].contains r.type || (f.isPie && r.type == R_X86_64_RELATIVE) do
        throw (.dynReloc rs.index i (if f.isShared then s!"type {r.type} is not R_X86_64_64, _GLOB_DAT, _JUMP_SLOT or _RELATIVE (in a shared object)"
          else s!"type {r.type} is not R_X86_64_64, _COPY, _GLOB_DAT or _JUMP_SLOT (or _RELATIVE in a PIE)"))
      if r.type == 7 && rs.index != jmp then throw (.dynReloc rs.index i "R_X86_64_JUMP_SLOT outside the DT_JMPREL table")
      -- A shared object (PIC PR 4b; docs/design/CODE-MODELS.md,
      -- section 10, D1): no `R_X86_64_COPY`, which GNU ld does not emit
      -- in an ordinary shared link and the checker's profile refuses
      -- (glibc 2.34's x86-64 `elf_machine_rela` would copy for one, from
      -- whatever definition its lookup finds; the reader models no such
      -- copy into a library). An `R_X86_64_JUMP_SLOT` is allowed only for
      -- a name no defined dynamic symbol of the library has: its own
      -- symbol undefined, and no other entry of `.dynsym` (under another
      -- version, say) defining that name. So the loader's lookup for a
      -- slot cannot select a same-name definition in this library,
      -- whatever PLT entry uses it. Where the slot's destination ends
      -- up (an outside IFUNC resolver could return an address in the
      -- library) is a condition recorded for PR 5
      -- (docs/design/CODE-MODELS.md, section 10).
      if f.isShared && r.type == 5 then throw (.dynReloc rs.index i "R_X86_64_COPY in a shared object")
      if f.isShared && r.type == 7 &&
          (match syms[r.sym]? with | some d => defNames.contains d.name | none => false) then
        throw (.dynReloc rs.index i "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")
      if r.type != 7 && rs.index == jmp then throw (.dynReloc rs.index i "only R_X86_64_JUMP_SLOT in the DT_JMPREL table")
      -- A relative relocation names no symbol (`β + r_addend`); every other kind names one.
      if (r.sym == 0) != (r.type == R_X86_64_RELATIVE) then
        throw (.dynReloc rs.index i (if r.sym == 0 then "no symbol" else "R_X86_64_RELATIVE with a symbol"))
      if r.type != 1 && r.type != R_X86_64_RELATIVE && r.addend != 0 then throw (.dynReloc rs.index i s!"addend {r.addend}, not 0")
      if r.type == 5 && !((syms[r.sym]?).map (·.defined)).getD false then
        throw (.dynReloc rs.index i "R_X86_64_COPY against an undefined symbol")
      let n := f.dynFieldSize r
      if n == 0 then throw (.dynReloc rs.index i "an empty field")
      unless f.sections.any (fun s => s.alloc && s.write && !s.exec && s.addr ≤ r.offset && r.offset + n ≤ s.addr + s.size && !s.tbss) do
        throw (.dynReloc rs.index i s!"its field at {hex r.offset} is not inside one writable section that is not executable")
      -- A bias relocation's field has bytes the reader's view holds its
      -- link-time value in (`RawSection.withBias`): not `@nobits` (an
      -- empty `@nobits` section holds none of them). Only a bias
      -- relocation's field is looked up, so a non-PIE's are not.
      if f.isBiasRelocIn selves r && nobits.any (fun (a, b) => a < r.offset + n && r.offset < b) then
        throw (.dynReloc rs.index i s!"a bias relocation's field at {hex r.offset} in a @nobits section")
      -- Not into the loader's metadata (PR 21's sixth review).
      if f.loaderMeta.any (fun (a, b) => r.offset < b && a < r.offset + n) then
        throw (.dynReloc rs.index i s!"its field at {hex r.offset} meets the dynamic loader's metadata")
  -- No two fields overlap (PR 21's fifth review): the loader's writes to
  -- a byte are then at most one, so a `R_X86_64_JUMP_SLOT` field ends up
  -- holding its symbol's address (`pltSymbols`), whatever order the loader
  -- applies the tables in. A merge sort: GNU ld groups a PIE's relative
  -- relocations before its symbolic ones whatever their fields'
  -- addresses, an order an insertion sort takes quadratic time over
  -- (#169's fifteenth review).
  let ts := f.dynTargets.mergeSort fun a b => decide (a.1 ≤ b.1)
  for (a, b) in ts.zip ts.tail do
    if b.1 < a.2 then throw (.dynamic s!"the dynamic relocations' fields at {hex a.1} and {hex b.1} overlap")

/-- A table the loader reads by address is the bytes the reader decodes
from the section's file offset: the section is allocated, nonempty, has
file contents, and lies in the file part of a loadable segment at the
offset the segment maps it from (as `rawSection` checks of the sections
it reads; PR 21's fourth review). -/
def loadBacked (s : Section) : Bool :=
  s.alloc && !s.nobits && s.size > 0 &&
    f.loads.any fun g => g.vaddr ≤ s.addr && s.addr + s.size ≤ g.vaddr + g.filesz &&
      s.offset == g.offset + (s.addr - g.vaddr)


/-- The walk of a `DT_HASH` chain (`s`, with `nb` buckets) from index
`y`, at most `k` steps, stopping at index 0 or at an index known to end
(`ends`): the index it stops at and the indices it passed, last first.
Structural in `k`; the bound is exact, not a cap: with `k` the chain's
length `nc`, a walk that has not stopped repeats an index (a cycle). -/
def hashWalk (s : Section) (nb : Nat) (ends : Array Bool) : Nat → Nat → List Nat → Nat × List Nat
  | 0, y, path => (y, path)
  | k + 1, y, path =>
    if y == 0 || ends.getD y false then (y, path)
    else hashWalk s nb ends k (f.secWord s (8 + 4 * (nb + y)) 4) (y :: path)

/-- The buckets `[b, b + n)` of a `DT_HASH` table (`s`, `nb` buckets, a
chain of `nc` entries, each below `nc`), walked in order: the first
whose chain does not end at index 0, or `none`. The indices known to
end (`ends`) are kept, so each walk that ends passes only indices no
earlier walk passed, and the walks take `nb + nc` steps in all (one
that does not end takes at most `nc` and is the last): linear, with no
list of `nc` steps made per bucket (PR 21's tenth review). Structural
in `n`. -/
def hashBuckets (s : Section) (nb nc : Nat) : Nat → Nat → Array Bool → Option Nat
  | 0, _, _ => none
  | n + 1, b, ends =>
    let (y, path) := f.hashWalk s nb ends nc (f.secWord s (8 + 4 * b) 4) []
    if y == 0 || ends.getD y false then
      hashBuckets s nb nc n (b + 1) (path.foldl (fun e p => e.set! p true) ends)
    else some b

/-- The first bucket of a `DT_HASH` table (`s`, `nb` buckets, `nc`
chain entries) whose chain does not end at index 0 (`hashBuckets`). -/
def hashUnendedBucket (s : Section) (nb nc : Nat) : Option Nat :=
  f.hashBuckets s nb nc nb 0 (Array.replicate nc false)

/-- **The lookup and version tables are what the loader walks** (PR 21's
seventh review). The loader reads them by address and trusts their
counts and links; the reader checks those against the table's section,
so every byte the loader reads is in it (and so in `loaderMeta`):

* `DT_HASH` (`SHT_HASH`): `nbucket` (nonzero, the loader divides by it)
  and `nchain` (the dynamic symbol count), then exactly the buckets and
  chains, each entry a symbol index below `nchain`, and every chain a
  bucket reaches ends at index 0, with no cycle (PR 21's ninth review),
  and in a PIE no entry on two buckets' chains (#169's thirteenth review);
* `DT_GNU_HASH` (`SHT_GNU_HASH`): `nbuckets` and the Bloom filter's word
  count nonzero, the word count a power of two (glibc's `_dl_setup_hash`
  asserts it; PR 21's eighth review), the shift below 32 (glibc 2.36 shifts
  a 32-bit `unsigned int` hash by it, where a larger shift is undefined,
  C17 6.5.7p3, and 2.34 and 2.35 a 64-bit `uint_fast32_t`, where it is
  not, so a shift of 32 or more means different lookups on different
  glibc versions; #169's fifth and sixth reviews), `symoffset` at most the symbol
  count, then the filter, the buckets and the chain, a word per hashed
  symbol from `symoffset` on, none past the last dynamic symbol; a
  bucket is 0 or the index of a hashed symbol, and the last chain word
  ends a chain (so every walk stops inside the table), and in a PIE no
  symbol on two buckets' chains;
* `DT_VERSYM` (`SHT_GNU_VERSYM`): one half-word per dynamic symbol, each
  version index 0, 1 or one that an entry of `DT_VERNEED` or `DT_VERDEF`
  defines (the loader indexes its version array with it, and gives an
  index no entry defines a zero hash, looking the symbol up unversioned;
  PR 21's tenth review, #169's fifth); a `DT_VERSYM` without either is
  refused, and either without a `DT_VERSYM`, which glibc's
  `_dl_check_map_versions` then reads;
* `DT_VERNEED` (`SHT_GNU_VERNEED`) and `DT_VERDEF` (`SHT_GNU_VERDEF`),
  with their counts `DT_VERNEEDNUM` and `DT_VERDEFNUM` (at most the
  table's size, checked before the walk; PR 21's eighth review): the loader
  follows `vn_next`/`vd_next` and `vna_next`/`vda_next` until one is 0;
  the reader follows exactly the count of entries (`vn_cnt`/`vd_cnt`
  auxiliary entries each, at least one), each inside the table, the last
  link 0 and every other nonzero, version 1, and every name a
  NUL-terminated string of the dynamic string table `strs`. A version
  hash (`vna_hash`, `vd_hash`) may be 0, a version name's true hash
  (GNU ld emits one; #169's fourteenth review): glibc then looks the
  version's symbols up unversioned, which `selfObjectIn` takes into
  account (`zeroHashVersions`). -/
def lookupTableErrors (strs : Section) : R Unit := do
  let nsyms := f.dynsyms.length
  let name (what : String) (off : Nat) : R Unit := do
    match str f.bytes strs.index strs off with
    | .ok _ => pure ()
    | .error _ => throw (.dynamic s!"{what}: a name that is no string of the dynamic string table")
  if let some s := f.tagSection 4 SHT_HASH then
    unless s.size ≥ 8 do throw (.dynamic "DT_HASH: the table is shorter than its header")
    let nb := f.secWord s 0 4
    let nc := f.secWord s 4 4
    unless nb > 0 && nc == nsyms && s.size == 8 + 4 * (nb + nc) do
      throw (.dynamic "DT_HASH: the header's counts are not the table's buckets and its dynamic symbols' chain")
    for i in List.range (nb + nc) do
      unless f.secWord s (8 + 4 * i) 4 < nc do throw (.dynamic s!"DT_HASH: entry {i} is no dynamic symbol")
    -- glibc follows a chain from its bucket until it finds the symbol or
    -- reaches index 0 (PR 21's ninth review): every chain a bucket
    -- reaches ends at 0, or a lookup with no match would follow a cycle
    -- forever (`hashUnendedBucket`, linear: PR 21's tenth review).
    if let some b := f.hashUnendedBucket s nb nc then
      throw (.dynamic s!"DT_HASH: the chain from bucket {b} does not end at index 0")
    -- In a PIE, no entry is on two buckets' chains (#169's thirteenth
    -- review): the bias relocations' lookups walk each bucket once
    -- (`selfObjects`, an executable's), and so does a shared object's
    -- export check (`ImageCheck.sharedExportProblems`, which caches its
    -- walks by bucket), so shared chains would be walked and kept once
    -- per bucket. GNU ld never shares them. Linear: each step marks a
    -- new entry.
    if f.isPie then
      let mut seen := Array.replicate nc false
      for b in List.range nb do
        let mut i := f.secWord s (8 + 4 * b) 4
        for _ in [0:nc] do
          if i == 0 then break
          if seen.getD i false then
            throw (.dynamic s!"DT_HASH: entry {i} is on the chain of bucket {b} and of an earlier one (refused in a PIE)")
          seen := seen.set! i true
          i := f.secWord s (8 + 4 * (nb + i)) 4
  if let some s := f.tagSection 0x6ffffef5 SHT_GNU_HASH then
    unless s.size ≥ 16 do throw (.dynamic "DT_GNU_HASH: the table is shorter than its header")
    let nb := f.secWord s 0 4
    let off := f.secWord s 4 4
    let bloom := f.secWord s 8 4
    let chain := 16 + 8 * bloom + 4 * nb
    -- The chain words, one per hashed symbol from `symoffset` on.
    let nc := (s.size - chain) / 4
    unless nb > 0 && bloom > 0 && f.secWord s 12 4 < 32 && chain ≤ s.size && (s.size - chain) % 4 == 0 &&
        off + nc ≤ nsyms do
      throw (.dynamic "DT_GNU_HASH: the header is not the table's filter, buckets and chain")
    -- glibc's `_dl_setup_hash` asserts the Bloom word count is a power of
    -- two (it masks indices with it; PR 21's eighth review).
    unless bloom &&& (bloom - 1) == 0 do
      throw (.dynamic "DT_GNU_HASH: the Bloom filter's word count is not a power of two")
    -- glibc skips the filter with `2 * bitmask_nwords` 32-bit words, in
    -- `Elf32_Word` arithmetic, which wraps to 0 for `2^31` words (C17
    -- 6.2.5p9): the buckets it reads are then not these (#169's
    -- nineteenth review).
    unless bloom < 2 ^ 31 do
      throw (.dynamic "DT_GNU_HASH: the Bloom filter's word count is 2^31 or more (glibc's 32-bit word arithmetic wraps)")
    for i in List.range nb do
      let v := f.secWord s (16 + 8 * bloom + 4 * i) 4
      unless v == 0 || (off ≤ v && v < off + nc) do throw (.dynamic s!"DT_GNU_HASH: bucket {i} is no hashed symbol")
    if nc > 0 && f.secWord s (s.size - 4) 4 % 2 == 0 then
      throw (.dynamic "DT_GNU_HASH: the last chain word does not end a chain")
    -- In a PIE, no two buckets' chains share an entry, as for
    -- `DT_HASH` (#169's thirteenth review).
    if f.isPie then
      let mut seen := Array.replicate nc false
      for b in List.range nb do
        let mut i := f.secWord s (16 + 8 * bloom + 4 * b) 4
        if i != 0 then
          for _ in [0:nc] do
            if seen.getD (i - off) false then
              throw (.dynamic s!"DT_GNU_HASH: symbol {i} is on the chain of bucket {b} and of an earlier one (refused in a PIE)")
            seen := seen.set! (i - off) true
            if f.secWord s (chain + 4 * (i - off)) 4 % 2 == 1 then break
            i := i + 1
  -- The names the `DT_NEEDED` entries give (each checked a string of the
  -- table in `dynamicErrors`).
  let needed := f.dynamic.filterMap fun (t, v) =>
    if t == 1 then (str f.bytes strs.index strs v).toOption else none
  -- The version-needed and version-definition tables, walked as their
  -- counts say; the version indices each defines (a zero hash too, which
  -- glibc treats as no version, `zeroHashVersions`; #169's fifth and
  -- fourteenth reviews), and the highest index any entry names, `VER_FLG_BASE` ones too,
  -- which bounds glibc's version array (#169's seventh review).
  let walk (tag numTag ty entSz auxSz : Nat) (nm : String) (ndx : Section → Nat → Nat)
      (fileOff : Option Nat) (cntOff auxOff nextOff auxNameOff auxNextOff : Nat)
      (auxNdx : Option Nat) (defines : Bool) : R (Option (Std.HashSet Nat × Nat)) := do
    let some _ := f.tag tag
      | if (f.tag numTag).isSome then throw (.dynamic s!"{nm}NUM without {nm}") else return none
    let some s := f.tagSection tag ty | throw (.dynamic s!"{nm} is not the address of the file's one allocated table of its type")
    let some n := f.tag numTag | throw (.dynamic s!"{nm} without {nm}NUM")
    if n == 0 then throw (.dynamic s!"{nm}NUM is 0")
    -- Each entry starts past the last (a nonzero link) and ends inside the
    -- table, so there are at most `s.size` of them: a larger count is
    -- refused before it is walked (PR 21's eighth review).
    unless n ≤ s.size do throw (.dynamic s!"{nm}NUM is larger than the table")
    let mut p := 0
    -- A set, so that entries sharing auxiliary chains retain no more
    -- than the index space (#169's ninth review).
    let mut defs : Std.HashSet Nat := {}
    let mut high := 0
    for i in List.range n do
      unless p + entSz ≤ s.size do throw (.dynamic s!"{nm}: entry {i} is outside the table")
      unless f.secWord s p 2 == 1 do throw (.dynamic s!"{nm}: entry {i}'s version is not 1")
      if defines then
        high := max high (ndx s p)
        -- glibc's `_dl_check_map_versions` skips an entry flagged
        -- `VER_FLG_BASE` (the file's own name, `vd_flags` bit 0): it
        -- defines no index, so a symbol given only its index is looked up
        -- unversioned (#169's sixth review), and its hash is never read
        -- (#169's tenth review).
        unless f.secWord s (p + 2) 2 &&& 1 == 1 do
          defs := defs.insert (ndx s p)
      if let some k := fileOff then
        let off := f.secWord s (p + k) 4
        name nm off
        -- glibc's `_dl_check_map_versions` looks the object `vn_file` names
        -- up and stops before `e_entry` when there is none (PR 21's
        -- eleventh review). glibc finds it among the objects loaded in the
        -- namespace and then on the dependency search list, so it need not
        -- be one of this file's own `DT_NEEDED` entries; requiring that it
        -- is one, by name, is a conservative restriction of this check, not
        -- a condition of the loader (issue #65).
        -- A name with a dynamic string token (`$ORIGIN`, `$LIB`,
        -- `$PLATFORM`, braced or not: `hasDst`) is expanded before its
        -- object is loaded, and the object is known by the expansion,
        -- while `vn_file` is compared as it is (PR #43's second review):
        -- never a match. Another `$` is literal (PR #43's fourth review).
        let file := (str f.bytes strs.index strs off).toOption
        if file.any hasDst then
          throw (.dynamic s!"{nm}: entry {i}'s file has a dynamic string token ($ORIGIN, $LIB, $PLATFORM), which the loader expands in DT_NEEDED but compares unexpanded in a version requirement")
        unless file.any needed.contains do
          throw (.dynamic s!"{nm}: entry {i}'s file is not one of the DT_NEEDED dependencies")
      let cnt := f.secWord s (p + cntOff) 2
      if cnt == 0 then throw (.dynamic s!"{nm}: entry {i} has no auxiliary entry")
      let mut q := p + f.secWord s (p + auxOff) 4
      for j in List.range cnt do
        unless q + auxSz ≤ s.size do throw (.dynamic s!"{nm}: an auxiliary entry of entry {i} is outside the table")
        name nm (f.secWord s (q + auxNameOff) 4)
        if let some k := auxNdx then
          let v := f.secWord s (q + k) 2 % 0x8000
          high := max high v
          defs := defs.insert v
        let nx := f.secWord s (q + auxNextOff) 4
        if (j + 1 == cnt) != (nx == 0) then throw (.dynamic s!"{nm}: entry {i}'s auxiliary chain is not its count long")
        q := q + nx
      let nx := f.secWord s (p + nextOff) 4
      if (i + 1 == n) != (nx == 0) then throw (.dynamic s!"{nm}: the chain of entries is not {nm}NUM long")
      p := p + nx
    pure (some (defs, high))
  -- `Elf64_Verneed`: version, `vn_cnt`, `vn_file`, `vn_aux`, `vn_next`;
  -- `Elf64_Vernaux`: hash, flags, `vna_other` (the index), `vna_name`, `vna_next`.
  let need ← walk 0x6ffffffe 0x6fffffff SHT_GNU_VERNEED 16 16 "DT_VERNEED" (fun _ _ => 0) (some 4) 2 8 12 8 12 (some 6)
    false
  -- `Elf64_Verdef`: version, flags, `vd_ndx`, `vd_cnt`, hash, `vd_aux`,
  -- `vd_next`; `Elf64_Verdaux`: `vda_name`, `vda_next`.
  let defn ← walk 0x6ffffffc 0x6ffffffd SHT_GNU_VERDEF 20 8 "DT_VERDEF" (fun s p => f.secWord s (p + 4) 2 % 0x8000)
    none 6 12 16 0 4 none true
  -- With a version table (`DT_VERNEED` or `DT_VERDEF`), glibc's
  -- `_dl_check_map_versions` takes the symbols' version indices from
  -- `DT_VERSYM`, which must then be there (PR 21's tenth review). The
  -- converse, a `DT_VERSYM` needs a version table, is checked below (a
  -- `DT_VERSYM` naming no table of its type is refused before this walk,
  -- in `dynamicErrors`).
  if (need.isSome || defn.isSome) && (f.tag 0x6ffffff0).isNone then
    throw (.dynamic "DT_VERNEED or DT_VERDEF without DT_VERSYM")
  if let some s := f.tagSection 0x6ffffff0 SHT_GNU_VERSYM then
    let some (defs, high) := (match need, defn with
      | some a, some b => some (a.1.insertMany b.1, max a.2 b.2) | some a, none => some a | none, b => b)
      | throw (.dynamic "DT_VERSYM without DT_VERNEED or DT_VERDEF")
    unless s.size == 2 * nsyms do throw (.dynamic "DT_VERSYM: the table is not one entry per dynamic symbol")
    -- Each index above 1 names a version an entry defines (#169's fifth
    -- review: glibc gives an index no entry defines a zero hash, and looks
    -- the symbol up unversioned, passing over a definition at that index).
    -- glibc's relocation loop indexes its version array with every
    -- symbol's index, 0 too, once `DT_VERSYM` is there; the array is
    -- allocated only when some entry names an index above 0 (`ndx_high`,
    -- `VER_FLG_BASE` entries included), and indexing a null array is
    -- undefined (C17 6.5.6p8), so one is required (#169's seventh and
    -- eighth reviews).
    if high == 0 then
      throw (.dynamic "DT_VERSYM, but no version entry names an index above 0 (glibc then allocates no version array, which its relocation loop indexes)")
    let defined := defs
    for i in List.range nsyms do
      let v := f.secWord s (2 * i) 2 % 0x8000
      unless v ≤ 1 || defined.contains v do
        throw (.dynamic s!"DT_VERSYM: symbol {i}'s version index is not defined")

/-- **The relocation ranges glibc's loader applies as they are** (PR 21's
ninth review): `DT_RELA` `[r, r + rs)` and `DT_JMPREL` `[j, j + js)`.
Eager binding applies them as at most two ranges: when the ends
coincide it takes `js` off `rs`, and when the first then ends where the
second starts it merges them into one. So a `DT_RELASZ` of 0 at the end
of a nonempty `DT_JMPREL` becomes an empty range, and the PLT's
relocations are never applied. Only simple layouts are accepted: two
nonempty ranges that are disjoint (adjacent or not); an empty range
anywhere but strictly inside, or at the end of, the other (its start is
harmless: the merge or the separate range applies the other whole).
`DT_JMPREL` as the tail of `DT_RELA` is refused (PR 21's tenth review):
glibc would apply it as `DT_RELA` minus the tail, but each range must
then be one relocation section (`dynamicErrors`), and the combined
`DT_RELA` range is none. GNU ld (2.41, the host linker of our links,
with and without `-z combreloc`, `-z separate-code` and `-pie`) never
emits that form: its `DT_RELASZ` is `.rela.dyn` alone, and `DT_JMPREL`
`.rela.plt`, disjoint from it. -/
def relaLayoutOk (r rs j js : Nat) : Bool :=
  -- `p` is strictly inside `[q, q + n)`, or at its end.
  let within (p q n : Nat) := q < p && p ≤ q + n
  if rs == 0 then !within r j js
  else if js == 0 then !within j r rs
  else r + rs ≤ j || j + js ≤ r

/-- **The dynamic linking information** (see the section documentation),
for the loader `ld`. -/
def dynamicErrors (ld : Loader := .glibc) : R Unit := do
  let interps := f.segments.filter (·.type == PT_INTERP)
  let dsegs := f.segments.filter (·.type == PT_DYNAMIC)
  let dsecs := f.sections.filter (·.type == SHT_DYNAMIC)
  -- A shared object has no program interpreter (`isShared`); every
  -- other dynamically linked file has one.
  let (some dg, some ds, some st) := (dsegs.head?, dsecs.head?, f.dynsymSection)
    | throw (.dynamic (if f.isShared then "a dynamic segment, a dynamic section and a dynamic symbol table are needed"
        else "a program interpreter, a dynamic segment, a dynamic section and a dynamic symbol table are needed"))
  if interps.isEmpty && !f.isShared then
    throw (.dynamic "a program interpreter, a dynamic segment, a dynamic section and a dynamic symbol table are needed")
  unless interps.length ≤ 1 && dsegs.length == 1 do throw (.dynamic "more than one PT_INTERP or PT_DYNAMIC")
  -- The interpreter's name, NUL-terminated, as the kernel reads it from the file.
  for ip in interps do
    need f.bytes "the program interpreter's name" ip.offset ip.filesz
    unless f.bytes.extract ip.offset (ip.offset + ip.filesz) == (ld.interp.toUTF8.push 0) do
      throw (.dynamic s!"the program interpreter is not {ld.interp}")
  -- musl's lookup reads the version table only for its hidden bit
  -- (`sysv_lookup` and `gnu_lookup`, `versym >= 0`; `find_sym2` then
  -- tests the entry's eligibility) and ignores version names, which the
  -- version checks below model for glibc: under musl the reader refuses
  -- version tables rather than model that lookup (docs/TRUST.md, *musl's
  -- dynamic loader*, *Lookup*; a completeness restriction,
  -- docs/COMPLETENESS.md).
  if ld == .musl then
    if [0x6ffffff0, 0x6ffffffe, 0x6fffffff, 0x6ffffffc, 0x6ffffffd].any (f.tag · |>.isSome) ||
        f.sections.any (fun s => [SHT_GNU_VERSYM, SHT_GNU_VERNEED, SHT_GNU_VERDEF].contains s.type) then
      throw (.dynamic "a version table or count (DT_VERSYM, DT_VERNEED, DT_VERNEEDNUM, DT_VERDEF or DT_VERDEFNUM, or a version section) under musl's loader, which ignores version names")
    -- The musl profile has no copy relocations (docs/design/MUSL-SHARED.md,
    -- the PIE ruling): musl copies from the first eligible definition its
    -- lookup finds after the executable, a provider the reader does not
    -- check (I14).
    if (f.dynRelocs.flatMap (·.relocs)).any (·.type == 5) then
      throw (.dynamic "R_X86_64_COPY under musl's loader (the musl profile refuses copy relocations: the provider musl copies from is not checked, I14)")
  -- The loader reads the dynamic section where `PT_DYNAMIC` says.
  unless ds.alloc && dg.vaddr == ds.addr && dg.filesz == ds.size do
    throw (.dynamic "PT_DYNAMIC is not the dynamic section")
  unless f.loadBacked ds do throw (.dynamic "the dynamic section is not loaded from its file contents")
  -- With `DT_DEBUG`, the loader writes the debugger's pointer into the
  -- dynamic section before the program starts: a loadable segment that
  -- maps it must be writable (PR 21's eighth review).
  -- In a PIE, glibc also adds the bias to the address-valued entries in
  -- place (`elf_get_dynamic_info`; milestone 6) when `PT_DYNAMIC` is
  -- `PF_W` (otherwise it adds the bias on each read): the reader requires
  -- `PF_W` too, so that only the in-place case is trusted (#169's first
  -- review).
  if f.dynamic.any (·.1 == 21) || f.isPie then
    unless f.loads.any (fun g => g.write && g.vaddr ≤ ds.addr && ds.addr + ds.size ≤ g.vaddr + g.memsz) do
      throw (.dynamic (if f.isPie then "a PIE whose dynamic section is not in a writable loadable segment"
        else "DT_DEBUG: the dynamic section is not in a writable loadable segment"))
  if f.isPie && dg.flags &&& 2 == 0 then throw (.dynamic "a PIE whose PT_DYNAMIC is not PF_W")
  -- `DT_SONAME` only in a shared object, once (docs/design/CODE-MODELS.md,
  -- section 10).
  for (t, _) in f.dynamic do
    unless knownTags.contains t || (f.isShared && t == DT_SONAME) do throw (.dynamic s!"unsupported dynamic tag {hex t}")
  -- In a shared object, the initialiser and finaliser tags too
  -- (`initFiniTags`): their targets are checked (PIC PR 4b), and glibc
  -- reads only the last of a repeated tag.
  for t in DT_SONAME :: readTags ++ (if f.isShared then initFiniTags else []) do
    if (f.dynamic.filter (·.1 == t)).length > 1 then throw (.dynamic s!"dynamic tag {hex t} more than once")
  -- `DT_RELACOUNT`: the loader applies the first that many `DT_RELA`
  -- entries as relative relocations, whatever their types (PR 21's
  -- fourth review): in a non-PIE, which has no relative relocation, it
  -- is 0; in a PIE, those entries must be `R_X86_64_RELATIVE`
  -- (`relaCountOk`).
  let flags := (f.tag 30).getD 0
  let flags1 := (f.tag 0x6ffffffb).getD 0
  unless flags &&& (0xffffffff - 9) == 0 do throw (.dynamic s!"DT_FLAGS {hex flags}: only DF_ORIGIN and DF_BIND_NOW are supported")
  -- `DF_1_PIE` exactly in a PIE (`ET_DYN` with a program interpreter):
  -- an `ET_DYN` without it may still run as an executable, but the
  -- marker is what tells a PIE from a shared library, so the reader
  -- requires it (#169's thirteenth review); a shared object (`ET_DYN`
  -- without an interpreter) has none (`toRawImage` refuses a static PIE
  -- before this).
  unless flags1 &&& (0xffffffff - 1 - DF_1_PIE) == 0 do
    throw (.dynamic s!"DT_FLAGS_1 {hex flags1}: only DF_1_NOW and DF_1_PIE are supported")
  unless (flags1 &&& DF_1_PIE != 0) == (f.isPie && !f.isShared) do
    throw (.dynamic (if f.isShared then "DF_1_PIE in an ET_DYN file without a program interpreter (a static PIE) is not supported"
      else if f.isPie then "an ET_DYN file without DF_1_PIE (the marker GNU ld gives a PIE, which the reader requires; a shared library has none) is not supported"
      else "DF_1_PIE in an ET_EXEC file (GNU ld's PIE linked at a fixed address, as -Ttext-segment gives, is not supported: link it with -no-pie)"))
  -- After the PIE marker, so that a PIE linked at a fixed address is
  -- told by it (#187's eighth review).
  unless f.relaCountOk do
    throw (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)")
  unless (f.tag 24).isSome || flags &&& 8 != 0 || flags1 &&& 1 != 0 do
    throw (.dynamic (if ld == .musl then "no -z now (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW): the checker's profile requires it, though musl's loader binds every relocation at startup"
      else "lazy binding: link with -z now (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW)"))
  -- The tables the loader reads are the reader's.
  let some strs := f.sections[st.link]? | throw (.dynamic "the dynamic symbol table has no string table")
  unless f.tag 6 == some st.addr && f.tag 11 == some 24 do throw (.dynamic "DT_SYMTAB is not the dynamic symbol table")
  unless f.tag 5 == some strs.addr && f.tag 10 == some strs.size do throw (.dynamic "DT_STRTAB is not its string table")
  -- The loader reads the tables at their addresses, the reader at their
  -- file offsets: the same bytes (PR 21's fourth review).
  unless f.loadBacked st do throw (.dynamic "the dynamic symbol table is not loaded from its file contents")
  unless f.loadBacked strs do throw (.dynamic "the dynamic string table is not loaded from its file contents")
  -- The lookup and version tables the tags name are the sections of
  -- their types, loaded from their contents, and what the loader walks
  -- (PR 21's seventh review).
  for (t, ty, nm) in lookupTags do
    if (f.tag t).isSome then
      let some s := f.tagSection t ty
        | throw (.dynamic s!"{nm} is not the address of the file's one allocated table of its type")
      unless f.loadBacked s do throw (.dynamic s!"the table {nm} names is not loaded from its file contents")
  -- The loader reads the names `DT_NEEDED`, `DT_RPATH`, `DT_RUNPATH`
  -- and a shared object's `DT_SONAME` give at their offsets in the
  -- dynamic string table: each must be a NUL-terminated string of it
  -- (PR 21's eighth review), and UTF-8, as every name the reader reads
  -- (`str`): a restriction of the checker's profile, not of ELF, whose
  -- strings are any bytes;
  -- checked before the version requirements, which name `DT_NEEDED`
  -- entries (PR 21's eleventh review).
  for (t, v) in f.dynamic do
    if t == 1 || t == 15 || t == 29 || t == DT_SONAME then
      match str f.bytes strs.index strs v with
      | .ok _ => pure ()
      | .error _ => throw (.dynamic s!"dynamic tag {hex t}: an offset that names no string of the dynamic string table")
  f.lookupTableErrors strs
  -- Under musl's loader, the reader's glibc walk must find what musl's
  -- `find_sym2` finds in this file, for every name, or the file is
  -- refused (docs/TRUST.md, *musl's dynamic loader*, *Lookup*).
  if ld == .musl then
    -- musl's `find_sym2` walks `DT_GNU_HASH`'s table, else `DT_HASH`'s,
    -- which it reads without checking it is there (`sysv_lookup`,
    -- `ldso/dynlink.c:255`), and it looks up names before the handoff.
    if f.lookupTable.isNone then
      throw (.dynamic "no DT_GNU_HASH or DT_HASH table under musl's loader, whose lookup reads one unconditionally")
    match f.muslLookupDiffers with
    | some (n, true) =>
      throw (.dynamic s!"dynamic symbol {n}: its first entry of that name is undefined with a nonzero value, which musl's lookup (find_sym2) accepts for some relocations when its other tests pass (the shape is refused under musl's loader until I3/MUSL-SH-5 models musl's lookup)")
    | some (n, false) =>
      throw (.dynamic s!"dynamic symbol {n}: musl's lookup (find_sym2) stops at the name's first entry in this file (and goes to the next object if that entry is ineligible), which the reader's walk would treat otherwise (refused under musl's loader until I3/MUSL-SH-5 models musl's lookup)")
    | none => pure ()
  -- The program-header table, which the loader reads at `AT_PHDR` (the
  -- kernel's address for `e_phoff`: in the first loadable segment), is
  -- mapped from the file there; a `PT_PHDR`, from which glibc computes
  -- the executable's load bias, says the same (PR 21's seventh review).
  -- No other loadable segment's file range contains `e_phoff`: Linux
  -- would pass the last such mapping as `AT_PHDR` (`phdrLoads`; PR 21's
  -- tenth review).
  let phSz := 56 * f.header.phnum
  let some g0 := f.loads.head? | throw (.dynamic "no loadable segment")
  unless g0.read && g0.offset ≤ f.header.phoff && f.header.phoff + phSz ≤ g0.offset + g0.filesz do
    throw (.dynamic "the first loadable segment does not map the program-header table from the file")
  unless f.phdrLoads.length == 1 do
    throw (.dynamic "more than one loadable segment maps e_phoff from the file (Linux passes the last one's address as AT_PHDR)")
  let phdrs := f.segments.filter (·.type == PT_PHDR)
  if phdrs.length > 1 then throw (.dynamic "more than one PT_PHDR")
  for g in phdrs do
    unless g.offset == f.header.phoff && f.phdrAddr == some g.vaddr && g.filesz == phSz && g.memsz == phSz do
      throw (.dynamic "PT_PHDR is not the program-header table where the first loadable segment maps it")
  -- A PIE (milestone 6; docs/design/CODE-MODELS.md, section 4): glibc
  -- computes the executable's bias from `PT_PHDR` as it walks the
  -- program headers, and uses it for the later ones (`PT_DYNAMIC`,
  -- `PT_INTERP`), so `PT_PHDR` comes first. A shared object's bias is
  -- `ld.so`'s mapping address, not read from `PT_PHDR`.
  if f.isPie then
    unless f.isShared || (f.segments.head?.map (·.type == PT_PHDR)).getD false do
      throw (.dynamic "a PIE whose first program header is not its PT_PHDR")
    -- No table pointer of a PIE is 0, where its ELF header is: glibc
    -- reads a 0 `DT_RELA` as absent (2.36 on; #169's second review), and
    -- the reader refuses the others too, conservatively (#169's fifth).
    for t in [3, 4, 5, 6, 7, 23, 0x6ffffef5, 0x6ffffff0, 0x6ffffffc, 0x6ffffffe] do
      if f.tag t == some 0 then throw (.dynamic s!"a PIE whose dynamic tag {hex t} is address 0 (a table pointer the reader requires nonzero)")
  -- glibc's loader records `p_vaddr` as the interpreter's name and may
  -- read it there (PR 21's ninth review): the same bytes are mapped from
  -- the file there by a readable loadable segment.
  for ip in interps do
    unless f.loads.any (fun g => g.read && g.vaddr ≤ ip.vaddr && ip.vaddr + ip.filesz ≤ g.vaddr + g.filesz &&
        f.bytes.extract (g.offset + (ip.vaddr - g.vaddr)) (g.offset + (ip.vaddr - g.vaddr) + ip.filesz) ==
          (ld.interp.toUTF8.push 0)) do
      throw (.dynamic "PT_INTERP: the interpreter's name is not mapped from the file, readable, at p_vaddr")
  let named := (match f.tag 7, f.tag 8 with
    | some a, some n => [(a, n)] | _, _ => []) ++ (match f.tag 23, f.tag 2 with
    | some a, some n => [(a, n)] | _, _ => [])
  if (f.tag 7).isSome != (f.tag 8).isSome || ((f.tag 7).isSome && f.tag 9 != some 24) then
    throw (.dynamic "DT_RELA needs DT_RELASZ and DT_RELAENT = 24")
  -- glibc enters the PLT's relocations on `DT_PLTREL` alone, then reads
  -- `DT_JMPREL` and `DT_PLTRELSZ` (PR 21's ninth review): all or none.
  unless (f.tag 23).isSome == (f.tag 2).isSome && (f.tag 23).isSome == (f.tag 20).isSome do
    throw (.dynamic "DT_PLTREL, DT_JMPREL and DT_PLTRELSZ: all three or none")
  if (f.tag 23).isSome && f.tag 20 != some 7 then
    throw (.dynamic "DT_JMPREL needs DT_PLTRELSZ and DT_PLTREL = DT_RELA")
  -- The two ranges in a layout glibc's loader applies as they are
  -- (`relaLayoutOk`; PR 21's ninth review).
  if let (some r, some rs, some j, some js) := (f.tag 7, f.tag 8, f.tag 23, f.tag 2) then
    unless relaLayoutOk r rs j js do
      throw (.dynamic (if ld == .musl then "DT_RELA and DT_JMPREL: a layout the checker's profile refuses (a table empty at the end of or inside the other, or the tables overlapping, DT_JMPREL as DT_RELA's tail included; glibc's loader may merge or skip such tables, musl's applies the two ranges apart)"
        else "DT_RELA and DT_JMPREL: a layout the loader may merge or skip (a table empty at the end of or inside the other, or the tables overlapping, DT_JMPREL as DT_RELA's tail included)"))
  for (a, n) in named do
    unless n == 0 || (f.dynRelaAt a n).length == 1 do throw (.dynamic s!"the relocation table at {hex a} is no dynamic relocation section")
    for rs in f.dynRelaAt a n do
      let some s := f.sections[rs.index]? | throw (.dynamic "a relocation section")
      unless n == 0 || f.loadBacked s do
        throw (.dynamic s!"the relocation table at {hex a} is not loaded from its file contents")
  if named.length == 2 && named.head? == named.tail.head? then throw (.dynamic "DT_RELA and DT_JMPREL name one table")
  for rs in f.dynRelocs do
    let some s := f.sections[rs.index]? | throw (.dynamic "a relocation section")
    unless s.size == 0 || named.any (fun (a, n) => s.addr == a && s.size == n) do
      throw (.dynamic s!"the dynamic relocation section {s.name} is not one the dynamic section names")
  for d in f.dynsyms do
    if d.type == STT_TLS || d.type == STT_GNU_IFUNC then throw (.unsupported s!"dynamic symbol {d.name}: TLS or STT_GNU_IFUNC")
  f.dynRelocErrors

/-- The field a PLT entry at address `p` (its bytes at file offset `o`)
jumps through: `jmp *G(%rip)` (`ff 25` and a 32-bit displacement), after
an `endbr64` (`f3 0f 1e fa`, IBT) and/or a `bnd` prefix (`f2`, MPX). -/
def pltSlot (b : ByteArray) (o p : Nat) : Option Nat :=
  let disp (n : Nat) : Option Nat :=
    let d := le b (o + n) 4
    some ((p + n + 4 + d + (if d < 2 ^ 31 then 0 else 2 ^ 64 - 2 ^ 32)) % 2 ^ 64)
  if le b o 2 == 0x25ff then disp 2
  else if le b o 3 == 0x25fff2 then disp 3
  else if le b o 4 == 0xfa1e0ff3 && le b (o + 4) 2 == 0x25ff then disp 6
  else if le b o 4 == 0xfa1e0ff3 && le b (o + 4) 3 == 0x25fff2 then disp 7
  else none

/-- `ld`'s lazy stub of the PLT relocation `i` is at `v`: `push $i`
(`68` and `i`), after an `endbr64`, in an executable `.plt`. -/
def lazyStub (v i : Nat) : Bool :=
  f.sections.any (fun s => s.alloc && s.exec && s.name == ".plt" && s.addr ≤ v && v + 9 ≤ s.addr + s.size) &&
    (f.readAddr v 5 == some (0x68 + 256 * i) || (f.readAddr v 4 == some 0xfa1e0ff3 && f.readAddr (v + 4) 5 == some (0x68 + 256 * i)))

/-- **The shared libraries' functions, at their PLT entries** (see the
section documentation). -/
def pltSymbols : R (List RawSym) := do
  let some jr := f.jmprel | return []
  let slots := jr.relocs.zip (List.range jr.relocs.length)
  let mut out : Array RawSym := #[]
  for s in f.sections do
    if s.alloc && s.exec && !s.nobits && (s.name == ".plt" || s.name == ".plt.sec") then
      for k in List.range (s.size / 16) do
        let p := s.addr + 16 * k
        match pltSlot f.bytes (s.offset + 16 * k) p with
        | none => pure ()
        | some g =>
          match slots.filter (·.1.offset == g) with
          | [] => pure ()
          | [(r, i)] =>
            let some d := f.dynsyms[r.sym]? | throw (.plt p "" "no symbol")
            if d.defined then throw (.plt p d.name (if f.isShared then "its function is defined in the shared object" else "its function is defined in the executable"))
            unless d.type == STT_FUNC || d.type == STT_NOTYPE do throw (.plt p d.name s!"symbol type {d.type}")
            if d.name.isEmpty then throw (.plt p d.name "no name")
            -- What `ld` writes in the field (a consistency check: eager
            -- binding overwrites it before `e_entry`).
            match f.readAddr g 8 with
            | some v => unless f.lazyStub v i do throw (.plt p d.name s!"its GOT field at {hex g} does not hold its lazy stub")
            | none => throw (.plt p d.name s!"its GOT field at {hex g} is not in the file")
            out := out.push { name := d.name, value := p, size := 16, func := true, obj := false, weak := d.bind == STB_WEAK }
          | _ => throw (.plt p "" s!"two R_X86_64_JUMP_SLOT relocations at {hex g}")
  pure out.toList

def dynDefSymbols : List RawSym :=
  (f.dynDefs.filter (!f.tlsBound ·)).map fun d =>
    ({ name := d.name, value := d.value, size := d.size, func := d.type == STT_FUNC,
       obj := objType d.type, notype := d.type == STT_NOTYPE, weak := d.bind == STB_WEAK } : RawSym)

/-- A symbol-table name `n@VERSION` (or `n@@VERSION`) of a dynamic symbol
`n` the file defines at the same address: `ld`'s versioned name of
it, left out of the loader's view. -/
def versionedDynName (s : Symbol) : Bool :=
  match s.name.splitOn "@" with
  | n :: _ :: _ => f.dynDefs.any fun d => d.name == n && d.value == s.value
  | _ => false

/-- The section is dynamic-linking metadata (read-only, not executable):
`.interp`, a hash or version table, the dynamic symbol table or its
strings, a dynamic relocation table. -/
def dynMeta (s : Section) : Bool :=
  !s.write && !s.exec && f.isDynamic &&
    ([SHT_HASH, SHT_GNU_HASH, SHT_DYNSYM, SHT_GNU_VERDEF, SHT_GNU_VERNEED, SHT_GNU_VERSYM].contains s.type ||
      (s.type == SHT_RELA && f.dynRelocs.any (·.index == s.index)) ||
      (s.type == SHT_STRTAB && (f.dynsymSection.map (·.link == s.index)).getD false) ||
      f.segments.any (fun g => g.type == PT_INTERP && g.vaddr == s.addr && g.filesz == s.size))

/-- **lld's `.relro_padding`**: the zero-filled writable section lld
appends to the RELRO region so that `PT_GNU_RELRO` ends on a boundary of
lld's effective common page size (which `-z common-page-size` does not
set alone: lld also bounds it by the maximum page size). It is not part of the program.
This rule, and the reading below, concern a nonempty padding section:
`rawSections` loads, checks for overlaps and puts in the section view
only the nonempty allocated sections (other than `.tbss`), so an empty
`.relro_padding` (lld emits one when the RELRO region already ends on
that boundary) is none of those, as no empty section is (#488's sixth
review). `Elf.parse` still decodes its header and name, and its name
still counts in `rawSections`' duplicate-name check (#488's seventh
review). A nonempty one is left out
of the section view (docs/TRUST.md) only when all four hold: the
section is named `.relro_padding`; it is `SHT_NOBITS` and its header
has `SHF_WRITE` (the section's own flag, not its segment's `PF_W`); no
symbol of the symbol table or the dynamic symbol table is in it; and it
ends
exactly where a `PT_GNU_RELRO` segment ends. A symbol is in it when
its section index names it, whatever its type (an ordinary index: a
reserved one such as `SHN_ABS` names no section, even where extended
numbering gives a section that number; #488's fifth review). A symbol is also in it
when its raw `st_value` lies in `[sh_addr, sh_addr + sh_size)`, unless it
is thread-local (its value is an offset in the TLS block): the
comparison is numeric, whatever the symbol's section, so an absolute
constant (`SHN_ABS`) whose value falls there keeps the section too
(#488's eighth review). A nonempty one is still read as any
section first: its segment must load it and grant its flags
(`rawSection`), and it may not overlap another nonempty allocated
section in image memory (`sectionOverlapErrors`, which leaves out
`.tbss`); `rawSections` keeps it when its segment is executable, so that
an image the rest of the reader accepts (`toRawImage`, which can still
refuse it first, for a missing symbol table, say) is refused by the
writable-and-executable check (`loaderFileProblems`, which
`--loader-only` reports); the full check may refuse it earlier, while
building the model (its layout, where it is a `.text` piece, or a
missing environment return label). -/
def relroPadding (s : Section) : Bool :=
  s.name == ".relro_padding" && s.nobits && s.write &&
    !((f.symbols ++ f.dynsyms).any fun y =>
      (y.shndx < SHN_LORESERVE && y.shndx == s.index) ||
        (y.type != STT_TLS && s.addr ≤ y.value && y.value < s.addr + s.size)) &&
    f.segments.any fun g => g.type == PT_GNU_RELRO && g.vaddr + g.memsz == s.addr + s.size

/-- The segment loading the section, and the section as the check sees it. -/
def rawSection (s : Section) : R RawSection := do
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
  let ss := Link.sortBy (·.addr) (f.sections.filter fun s => s.alloc && s.size > 0 && !s.tbss)
  for (s, t) in ss.zip ss.tail do
    if t.addr < s.addr + s.size then throw (.sectionsOverlap s.name t.name)

/-- The allocated sections the check sees (see the module documentation). -/
def rawSections : R (List RawSection) := do
  f.sectionOverlapErrors
  let ss ← (f.sections.filter fun s => s.alloc && s.size > 0 && !s.tbss).mapM fun s => do
    pure (s, ← f.rawSection s)
  let kept := ss.filterMap fun (s, r) =>
    if (s.type == SHT_NOTE || f.dynMeta s) && !r.write && !r.exec then none
    else if f.relroPadding s && !r.exec then none else some r
  -- A checked section's name is the file's only section of that name, so
  -- `objdump`'s rows, listed by section name, are this section's (PR 18's
  -- second review).
  for r in kept do
    if (f.sections.filter (·.name == r.name)).length > 1 then throw (.duplicateSection r.name)
  pure kept

/-- **The extent of `__dso_handle`** (milestone 6): GCC's `crtstuff.c`
defines it as one pointer, but its symbol records size 0; the
definition below gives its extent, so that it is in the model's
footprint (`Open.footprint`; #169's nineteenth review). Every other
symbol keeps its `st_size`. -/
def dsoHandleSize (s : Symbol) : Nat :=
  if s.name == "__dso_handle" && s.size == 0 &&
      f.sections.any (fun t => t.alloc && !t.tls && t.addr ≤ s.value && s.value + 8 ≤ t.addr + t.size) then 8
  else s.size

/-- A local symbol of the `.symtab` of a shared object or a dynamically
linked executable that may stand for a definition made local
(`rawSymbols`): a function or object (`objType`: an `STT_OBJECT` or
`STT_COMMON`) of nonzero size whose section index is an ordinary one (not `SHN_UNDEF`, nor a
reserved index such as `SHN_ABS`, whatever the number of sections) and
names an allocated, non-thread-local section holding all of it. `secs` is
the section table as an array, made once per file. -/
def localCandidate (secs : Array Section) (s : Symbol) : Bool :=
  s.bind == STB_LOCAL && s.size > 0 && (s.type == STT_FUNC || objType s.type) &&
    SHN_UNDEF < s.shndx && s.shndx < SHN_LORESERVE &&
    match secs[s.shndx]? with
    | some t => t.alloc && !t.tls && t.addr ≤ s.value && s.value + s.size ≤ t.addr + t.size
    | none => false

/-- The global and weak symbols the check sees, the local definitions of
a shared object or a dynamically linked executable (the localised ones,
below), and the dynamic definitions and PLT entries the reader adds to
them. -/
def rawSymbols : R (List RawSym) := do
  unless f.hasSymtab do throw .noSymtab
  let gs := f.definedSymbols.filter fun s => s.isGlobal && !f.versionedDynName s
  -- The names seen so far, in a hash set: a linear scan of `out` would
  -- make the check quadratic in the number of symbols (PR 18's fifth
  -- review).
  let mut seen : Std.HashSet String := {}
  let mut out : Array RawSym := #[]
  for s in gs do
    if s.type == STT_GNU_IFUNC then throw (.unsupported s!"indirect function {s.name} (STT_GNU_IFUNC)")
    if seen.contains s.name then throw (.duplicateSymbol s.name)
    seen := seen.insert s.name
    out := out.push
      { name := s.name, value := s.value, size := f.dsoHandleSize s, func := s.type == STT_FUNC, obj := objType s.type,
        notype := s.type == STT_NOTYPE, weak := s.bind == STB_WEAK }
  -- In a shared object or a dynamically linked executable, a definition
  -- made local by its visibility or a version script (GNU ld 2.41 turns
  -- a hidden external definition into an `STB_LOCAL` one of `.symtab`
  -- and leaves it out of `.dynsym`, in a shared object, in a PIE for one
  -- an `R_X86_64_PLT32` relocation refers to and under
  -- `--export-dynamic`; lld does always; docs/TRUST.md, *The dynamic
  -- loader*), so that a model symbol of ours made local is checked at its
  -- address all the same (docs/design/CODE-MODELS.md, section 10; #245
  -- for executables, where `ImageCheck.modelWith` takes no foreign
  -- definition from one). A static executable's locals are not read. A candidate is a local
  -- function or object of nonzero size inside the allocated section its
  -- section index names (`localCandidate`), whose name
  -- * no other local symbol of `.symtab` has, whatever its type, size or
  --   section (but for section and file symbols, `STT_SECTION` and
  --   `STT_FILE`, metadata which are not counted), and
  -- * no non-local symbol of either table has, defined or not (a
  --   versioned name included), nor any entry of `.dynsym`: a file's
  --   `static` function is a different entity from an external one of
  --   its name (C17 6.2.2p2-3), so a local of an imported, PLT or
  --   dynamic name is not ours, and is left out rather than taking that
  --   name from the loader's view.
  -- Linker-made locals of size 0 (`_DYNAMIC`, `_GLOBAL_OFFSET_TABLE_`)
  -- are left out. A localised symbol's binding before localisation is not
  -- in the file, so it is read as strong (`weak := false`): a weak
  -- definition made local loses the evidence the weak-tie check uses
  -- against a different winner. No supported link localises a weak
  -- definition of ours beside a foreign one of its name; if one is
  -- supported later, it needs the binding's provenance first.
  if f.isShared || f.isDynamic then
    let secs := f.sections.toArray
    let mut taken : Std.HashSet String := {}
    for s in f.symbols do
      if s.index != 0 && s.bind != STB_LOCAL then taken := taken.insert s.name
    for s in f.dynsyms do
      if s.index != 0 then taken := taken.insert s.name
    let mut count : Std.HashMap String Nat := {}
    for s in f.symbols do
      if s.index != 0 && s.bind == STB_LOCAL && s.type != STT_SECTION && s.type != STT_FILE then
        count := count.insert s.name ((count.getD s.name 0) + 1)
    for s in f.definedSymbols do
      if localCandidate secs s && !taken.contains s.name && count.getD s.name 0 == 1 then
        seen := seen.insert s.name
        out := out.push
          { name := s.name, value := s.value, size := s.size, func := s.type == STT_FUNC, obj := objType s.type,
            weak := false }
  -- The dynamic symbols the file defines (unless the symbol table
  -- has them, at the same address) and the PLT's functions.
  let dyn := f.dynDefSymbols.filter fun s => !out.any fun t => t.name == s.name && t.value == s.value
  for s in dyn ++ (← f.pltSymbols) do
    if seen.contains s.name then throw (.duplicateSymbol s.name)
    seen := seen.insert s.name
    out := out.push s
  pure out.toList

/-- The section with the field of every bias relocation `(o, v)` inside
it holding the 8 little-endian bytes of `v`: the loader's memory at bias
0 (docs/design/CODE-MODELS.md, section 3). `ld` writes `S + A` into a
relative relocation's field, which the loader ignores, and 0 into the
`R_X86_64_64` of a copied object. -/
def _root_.VerifiedCC.Target.LinkCheck.RawSection.withBias (rel : List (Nat × Int)) (s : RawSection) : RawSection :=
  { s with bytes := rel.foldl (fun bs (o, v) =>
      if !s.nobits && s.addr ≤ o && o + 8 ≤ s.addr + s.size then
        (List.range 8).foldl (fun b i => b.set! (o - s.addr + i) ((X86Asm.Encode.leBytes 8 v).getD i 0)) bs
      else bs) s.bytes }

/-- The span a PIE's loadable segments may take, from 0: `2 ^ 44`. The
kernel's base for a PIE is at most `ELF_ET_DYN_BASE` (`0x555555554aaa`
on x86-64) plus a random offset below `2 ^ 44` (`arch_mmap_rnd`, at most
32 bits of pages), so every segment ending by `pieSpan` ends below
`0x755555555000`, under `2 ^ 47` and the stack (`BiasOk`;
docs/design/CODE-MODELS.md, section 4). -/
def pieSpan : Nat := 2 ^ 44

/-- The largest `loadAlign` a PIE may ask: `2 ^ 30`. The kernel rounds
its base down to `loadAlign`; from at least `ELF_ET_DYN_BASE`, a multiple
of `2 ^ 30` stays at least `0x555540000000`. A larger alignment, up to
`2 ^ 47`, can round every base down to 0, below `mmap_min_addr`, and the
kernel refuses to start the program (#169's fourth review). -/
def pieAlignMax : Nat := 2 ^ 30

/-- A PIE's layout (docs/design/CODE-MODELS.md, section 4). The kernel's
bias is its chosen base minus the first loadable segment's `p_vaddr`
(`load_elf_binary`): with it 0, as `ld` lays out a PIE, the bias is the
base, a multiple of `loadAlign` and never negative. Every loadable
segment's pages end by `pieSpan`, so that every base the kernel may
choose keeps them below `2 ^ 47` (`BiasOk`; #169's third review), and
`loadAlign` is at most `pieAlignMax`, so that the base is never rounded
down to 0 (#169's fourth review). -/
def pieLayoutErrors : R Unit := do
  if f.isPie then
    match f.loads.head? with
    | some g => unless g.vaddr == 0 do
        throw (.unsupported s!"{if f.isShared then "a shared object" else "a PIE"} whose first loadable segment's p_vaddr {hex g.vaddr} is not 0")
    | none => pure ()
    for g in f.loads do
      if g.pages.2 > pieSpan then
        throw (.unsupported (if f.isShared then s!"a shared object whose loadable segment {g.index} ends beyond {hex pieSpan}, the checker's limit for a PIE, kept for a shared object" else s!"a PIE whose loadable segment {g.index} ends beyond {hex pieSpan}, which the kernel's PIE base may not leave room for"))
    if f.loadAlign > pieAlignMax then
      throw (.unsupported (if f.isShared then s!"a shared object whose loadable segments' alignment {hex f.loadAlign} is above {hex pieAlignMax}, the checker's limit for a PIE, kept for a shared object" else s!"a PIE whose loadable segments' alignment {hex f.loadAlign} is above {hex pieAlignMax}, which may round the kernel's PIE base down to 0"))

/-- **A shared object's segments** (docs/design/CODE-MODELS.md,
section 10): each loadable segment's `p_align` is a positive multiple of
the page (4096), as upstream glibc 2.34's `_dl_map_object_from_fd`
requires of a shared object before it maps one (`p_align` 1 is refused
there; 0, with which it requires `p_vaddr` and `p_offset` equal, is
refused here too, conservatively). A distribution build may check page
congruence alone (this host's `glibc-2.34-231.amzn2023` does): the rule
is then the checker's own, conservative. -/
def sharedLayoutErrors : R Unit := do
  if f.isShared then
    for g in f.loads do
      unless g.align > 0 && g.align % 4096 == 0 do
        throw (.unsupported s!"a shared object whose loadable segment {g.index} has p_align {g.align}, not a positive multiple of the page size (4096)")

/-- The bias relocations `rel` whose field lies in each of the sections
`secs` (by position), as `rel.filter` of the section would give them, in
one sweep of both sorted by address (#169's eleventh review): the
sections with bytes do not overlap (`sectionOverlapErrors`), so a field
lies in at most the first section, in address order, that ends past its
start. -/
def relocsBySection (secs : List RawSection) (rel : List (Nat × Int)) : Array (List (Nat × Int)) := Id.run do
  let ss := ((secs.toArray.zipIdx).qsort fun a b => a.1.addr < b.1.addr)
  let rs := rel.toArray.qsort fun a b => a.1 < b.1
  let mut out : Array (List (Nat × Int)) := Array.replicate secs.length []
  let mut i := 0
  for (o, v) in rs do
    for _ in [i:ss.size] do
      match ss[i]? with
      | some (s, _) => if s.addr + s.size ≤ o then i := i + 1 else break
      | none => break
    if let some (s, k) := ss[i]? then
      if s.addr ≤ o && o + 8 ≤ s.addr + s.size then out := out.modify k ((o, v) :: ·)
  return out.map List.reverse

/-- **The image the linked-image check reads** (see the module
documentation), for the loader `ld`. -/
def toRawImage (ld : Loader := .glibc) : R RawImage := do
  f.staticErrors
  f.tlsErrors
  -- A PIE without an interpreter (`-static-pie`) relocates itself before
  -- `main`, which nothing models (docs/design/CODE-MODELS.md, section 4).
  -- Read by its missing `PT_INTERP`: a static PIE has `PT_DYNAMIC` and
  -- `.dynamic` for its own relocation (#169's twenty-third review). A
  -- shared object has no `PT_INTERP` either, and both kinds have dynamic
  -- linking information; a shared object is told from it by `DF_1_PIE`,
  -- which GNU ld gives a static PIE and not a shared object (#169's
  -- twenty-fourth review; docs/design/CODE-MODELS.md, section 10).
  if f.isShared && ((f.tag 0x6ffffffb).getD 0) &&& DF_1_PIE != 0 then
    throw (.unsupported "an ET_DYN file without a program interpreter, with DF_1_PIE (a static PIE)")
  if f.isShared && !f.isDynamic then
    throw (.unsupported "an ET_DYN file without a program interpreter or dynamic linking information")
  f.pieLayoutErrors
  f.sharedLayoutErrors
  if f.isDynamic then f.dynamicErrors ld
  -- A PIE's view is its memory at bias 0 (`RawSection.withBias`): the
  -- bias relocations computed once, each section given only those whose
  -- field is in it (#169's fourth review), found in one sweep
  -- (`relocsBySection`; #169's eleventh review).
  let secs ← f.rawSections
  let bySec := relocsBySection secs f.biasRelocs
  let sections := secs.zipIdx.map fun (s, k) => s.withBias (bySec.getD k [])
  let R : RawImage := { sections, symbols := ← f.rawSymbols }
  -- The loader starts the process at `e_entry`: it must be code. A
  -- shared object's `e_entry`, decoded with the header, is not validated
  -- as a startup address (`ld.so` does not start it;
  -- docs/design/CODE-MODELS.md, section 10).
  if !f.isShared && (R.codeByte f.header.entry).isNone then throw (.entry f.header.entry)
  pure R

end File

/-! ## The loader's memory of a PIE at a bias (milestone 6)

docs/design/CODE-MODELS.md, sections 3, 4 and 10; trusted (docs/TRUST.md,
*The dynamic loader* and *Shared objects*). `dataByteAt` and
`codeByteAt` are the reader's view `R` (`File.toRawImage`, at the link
addresses, `RawSection.withBias`) moved by a bias `β` that
`File.BiasOk` admits, with the field of each bias relocation `(o, v)`
(`File.biasRelocs`) holding the 8 little-endian bytes of `β + v`. What
is trusted of them (docs/TRUST.md): in the state after relocation and
before any initialiser of this load runs, our pieces hold these bytes at `a + β`
(under the pre-start premises there; that relocations write none of our code bytes is the image check's).
Foreign bytes are not stated: the symbolic relocations' fields,
`.dynamic` and foreign data the loader or foreign code may write are
open in the model. For an `ET_EXEC` file `β = 0` and there is no bias
relocation. -/

/-- The data at `a` of the reader's view moved by `β`, with the bias
relocations `rel` applied (what of it the loader's memory holds: the
section above). -/
def dataByteAt (R : RawImage) (rel : List (Nat × Int)) (β a : Nat) : Option (BitVec 8) :=
  if a < β then none else
  match rel.find? (fun (o, _) => o ≤ a - β && a - β < o + 8) with
  | some (o, add) => (R.dataByte (a - β)).map fun _ =>
      ((X86Asm.Encode.leBytes 8 (β + add)).getD (a - β - o) 0).toBitVec
  | none => R.dataByte (a - β)

/-- The code the loader maps at `a`, at bias `β`, with no relocation
applied. That holds for an image the linked-image check accepts: the
reader requires every relocation field in a writable section without
`SHF_EXECINSTR`, and the check refuses a section that is writable and
executable (`ImageCheck`'s `.writeExec`), a section's permissions being
its segment's (#169's ninth review); the reader alone does not rule out
a field in a writable section of an executable segment. -/
def codeByteAt (R : RawImage) (β a : Nat) : Option UInt8 :=
  if a < β then none else R.codeByte (a - β)

end VerifiedCC.Target.Elf
