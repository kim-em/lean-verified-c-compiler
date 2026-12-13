/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageTests

/-!
# Tests of the ELF reader (`Target/Elf.lean`)

The reader's validation of the file and program headers on hand-built
bytes (`header`, `withSeg`), and the loader's view `File.toRawImage` of a
small hand-built static executable (`elf`, `Spec`): a read-and-execute
segment holding `.text`, a read-write one holding `.data` and `.bss`, the
section-name table, a symbol table with a local and two global symbols.

* `hdr_*`, `seg_*`: truncated files, a bad magic, a 32-bit class, a
  relocatable file, another machine, a missing program header table, a
  segment past the end of the file or with `p_filesz > p_memsz`;
* `elf_ok`: the loader's view of the executable: the three sections with
  their permissions, the global symbols only (`elf_ok_syms`; the local
  `loc` is left out);
* `seg_page`, `seg_align_pow2`: a segment whose address and file offset
  differ modulo the page, or whose `p_align` is not a power of two, is
  refused;
* `elf_seg_write`, `elf_seg_exec`: a section is writable or executable
  when its segment is, whatever its own flags;
* `elf_seg_perm`: a section whose segment does not grant what its flags
  ask for (`PF_R`; `PF_X` for `SHF_EXECINSTR`, `PF_W` for `SHF_WRITE`) is
  refused;
* `elf_entry`: an entry point outside the executable sections is refused;
* `elf_shndx`: a symbol whose section index names no section, or is a
  reserved index other than `SHN_ABS`, is refused;
* `elf_page_overlap`: two segments disjoint in bytes but sharing a page
  are refused;
* `elf_offset`: a section whose file offset is not the one its segment
  maps to its address is refused;
* `elf_nobits_in_file`: a `SHT_NOBITS` section in its segment's file part
  is refused;
* `elf_interp`: a program interpreter (a dynamic executable) is refused;
* `elf_dup_global`: two global symbols of one name are refused;
* `reloc_in_section`: a relocation whose address is not in the allocated
  section its relocation section applies to is refused;
* PR 18's third review: `seg_bss_offset` (a segment with no file
  contents may have its offset past the end of the file),
  `elf_section_overlap` (overlapping sections are refused before their
  bytes are copied), `elf_phnum` (a program-header table Linux loads, one
  to 73 entries), `reloc_nonalloc` (a relocation of a section that is not
  allocated is not checked against the section's size), `loader_only`
  (the loader's view alone, with the startup symbol), `ro_segment_page`
  (a writable segment on the read-only data range's page).
* PR 18's fourth review: `elf_xnum` (`e_phnum = PN_XNUM` is refused,
  whatever section 0 says), `sym_shared_name` (symbols sharing a
  string-table offset).
* PR 18's fifth review: `reloc_overlap` (relocation tables overlapping in
  the file are refused before they are decoded).

Like the read-back tests (`Target/ImageTests.lean`), these are evaluated
when the file is elaborated (`run_tac expectEq`): the kernel does not
reduce the reader's string functions.
-/

namespace VerifiedCC.Target.ElfTests

open VerifiedCC.Target VerifiedCC.Target.LinkCheck
open VerifiedCC.Target.ImageTests (expectEq)

def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i % 256).toUInt8

/-! ### Headers -/

/-- An ELF header with the given class, type and machine, and no program or
section headers. -/
def header (cls type machine : Nat) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, cls.toUInt8, 1, 1] ++ List.replicate 9 0 ++ le 2 type ++ le 2 machine ++ le 4 1 ++
    le 8 0x401000 ++ le 8 0 ++ le 8 0 ++ le 4 0 ++ le 2 64 ++ le 2 56 ++ le 2 0 ++ le 2 64 ++ le 2 0 ++ le 2 0

def parse (bs : List UInt8) : Except Elf.Error Elf.File := Elf.parse ⟨bs.toArray⟩

def err (bs : List UInt8) : Option Elf.Error :=
  match parse bs with | .error e => some e | .ok _ => none

/-- A loadable segment whose file contents are `filesz` bytes at offset `off`. -/
def withSegOff (off filesz memsz : Nat) : List UInt8 :=
  ((header 2 2 62).set 32 64 |>.set 56 1) ++
    le 4 1 ++ le 4 5 ++ le 8 off ++ le 8 0x400000 ++ le 8 0x400000 ++ le 8 filesz ++ le 8 memsz ++ le 8 0x1000

/-- A loadable segment whose file contents are `filesz` bytes at offset 0. -/
def withSeg (filesz memsz : Nat) : List UInt8 := withSegOff 0 filesz memsz

theorem hdr_length : (header 2 2 62).length = 64 := by decide

theorem hdr_errors : True := by
  run_tac expectEq (err []) (some (.truncated "the ELF identification" 0 16 0))
  run_tac expectEq (err (List.replicate 64 0)) (some .badMagic)
  run_tac expectEq (err (header 1 2 62)) (some (.badIdent "EI_CLASS (ELFCLASS64 = 2)" 1))
  run_tac expectEq (err ((header 2 2 62).take 40)) (some (.truncated "the ELF header" 0 64 40))
  run_tac expectEq (err (header 2 1 62)) (some (.badHeader "e_type (ET_EXEC = 2)" 1))
  run_tac expectEq (err (header 2 2 3)) (some (.badHeader "e_machine (EM_X86_64 = 62)" 3))
  trivial

/-- A header alone parses; without a symbol table the check cannot run. -/
theorem hdr_no_symtab : True := by
  run_tac expectEq (err (header 2 2 62)) none
  run_tac expectEq ((parse (header 2 2 62) >>= (·.toRawImage)).toOption.isNone) true
  trivial

theorem seg_errors : True := by
  run_tac expectEq (err ((header 2 2 62).set 32 64 |>.set 56 1)) (some (.truncated "the program header table" 64 56 64))
  run_tac expectEq (err (withSeg 120 120)) none
  run_tac expectEq (err (withSeg 121 121)) (some (.badSegment 0 "file contents end beyond the file (120 bytes)"))
  run_tac expectEq (err (withSeg 100 50)) (some (.badSegment 0 "p_filesz exceeds p_memsz"))
  trivial

/-- A segment with no file contents (`.bss` only) may have its offset past
the end of the file: nothing is read there; with one byte of contents it
may not (PR 18's third review). -/
theorem seg_bss_offset : True := by
  run_tac expectEq (err (withSegOff 0x10000 0 0x1000)) none
  run_tac expectEq (err (withSegOff 0x10000 1 0x1000)) (some (.badSegment 0 "file contents end beyond the file (120 bytes)"))
  trivial

/-- A loadable segment at `vaddr`, file offset 0, aligned to `align`. -/
def withSegAt (vaddr align : Nat) : List UInt8 :=
  ((header 2 2 62).set 32 64 |>.set 56 1) ++
    le 4 1 ++ le 4 5 ++ le 8 0 ++ le 8 vaddr ++ le 8 vaddr ++ le 8 120 ++ le 8 120 ++ le 8 align

def pageMsg : String := "p_vaddr and p_offset are not congruent modulo the page size (4096)"

/-- Congruent modulo `p_align` (16, or 1, or 0) but not modulo the page:
the loader cannot map it (PR 18's first review). -/
theorem seg_page : True := by
  run_tac expectEq (err (withSegAt 0x400010 0x10)) (some (.badSegment 0 pageMsg))
  run_tac expectEq (err (withSegAt 0x400010 1)) (some (.badSegment 0 pageMsg))
  run_tac expectEq (err (withSegAt 0x400010 0)) (some (.badSegment 0 pageMsg))
  run_tac expectEq (err (withSegAt 0x401000 0x1000)) none
  trivial

/-- A segment ending, page-rounded, above `2 ^ 47` (PR 18's second review). -/
theorem seg_canonical : True := by
  run_tac expectEq (err (withSegAt (2 ^ 47 - 0x1000) 0x1000)) none
  run_tac expectEq (err (withSegAt (2 ^ 47 - 0x10) 0x10)) (some (.badSegment 0 "ends beyond the canonical user address space (2^47)"))
  trivial

theorem seg_align_pow2 : True := by
  run_tac expectEq (err (withSegAt 0x400000 0x3000)) (some (.badSegment 0 "p_align 12288 is not a power of two"))
  trivial

/-! ### A small static executable -/

/-- What the tests vary in the executable. -/
structure Spec where
  seg0type : Nat := 1
  seg0flags : Nat := 5
  seg1flags : Nat := 6
  seg1vaddr : Nat := 0x401200
  dataFlags : Nat := 3
  dataOff : Nat := 0x200
  bssAddr : Nat := 0x401208
  mainName : Nat := 1
  mainShndx : Nat := 1
  entry : Nat := 0x400100
  seg0memsz : Nat := 0x104
  dataName : Nat := 7
  textFlags : Nat := 6
  dataSize : Nat := 8

def pad (bs : List UInt8) (n : Nat) : List UInt8 := bs ++ List.replicate (n - bs.length) 0

def phdr (type flags off vaddr filesz memsz : Nat) : List UInt8 :=
  le 4 type ++ le 4 flags ++ le 8 off ++ le 8 vaddr ++ le 8 vaddr ++ le 8 filesz ++ le 8 memsz ++ le 8 0x1000

def shdr (name type flags addr off size : Nat) (link info entsize : Nat := 0) : List UInt8 :=
  le 4 name ++ le 4 type ++ le 8 flags ++ le 8 addr ++ le 8 off ++ le 8 size ++ le 4 link ++ le 4 info ++
    le 8 1 ++ le 8 entsize

def sym (name info shndx value size : Nat) : List UInt8 :=
  le 4 name ++ [info.toUInt8, 0] ++ le 2 shndx ++ le 8 value ++ le 8 size

def strs (ss : List String) : List UInt8 := ss.flatMap fun s => s.toUTF8.toList ++ [0]

/-- The executable: `.text` (`c3 90 90 90`) at `0x400100` in segment 0
(`[0x400000, 0x400104)`, file offset 0), `.data` (8 bytes) at `0x401200`
and `.bss` (8 bytes) at `0x401208` in segment 1 (file offset `0x200`, 8
bytes of file contents, 16 in memory); symbols `loc` (local, in `.data`),
`main` (global function) and `x` (global object). -/
def elf (sp : Spec := {}) : ByteArray :=
  let ehdr := [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++ le 2 2 ++ le 2 62 ++ le 4 1 ++
    le 8 sp.entry ++ le 8 64 ++ le 8 0x300 ++ le 4 0 ++ le 2 64 ++ le 2 56 ++ le 2 2 ++ le 2 64 ++ le 2 7 ++ le 2 4
  let phdrs := phdr sp.seg0type sp.seg0flags 0 0x400000 0x104 sp.seg0memsz ++ phdr 1 sp.seg1flags 0x200 sp.seg1vaddr 8 16
  let shstr := strs ["", ".text", ".data", ".bss", ".shstrtab", ".symtab", ".strtab"]
  let symtab := sym 0 0 0 0 0 ++ sym 8 1 2 0x401204 4 ++ sym sp.mainName 0x12 sp.mainShndx 0x400100 4 ++ sym 6 0x11 2 0x401200 4
  let strtab := strs ["", "main", "x", "loc"]
  let shdrs := List.replicate 64 0 ++ shdr 1 1 sp.textFlags 0x400100 0x100 4 ++ shdr sp.dataName 1 sp.dataFlags 0x401200 sp.dataOff sp.dataSize ++
    shdr 13 8 3 sp.bssAddr 0x208 8 ++ shdr 18 3 0 0 0x240 shstr.length ++
    shdr 28 2 0 0 0x280 symtab.length 6 2 24 ++ shdr 36 3 0 0 0x2e0 strtab.length
  let bs := pad (pad (pad (pad (pad (pad (ehdr ++ phdrs) 0x100 ++ [0xc3, 0x90, 0x90, 0x90]) 0x200 ++
    [1, 2, 3, 4, 5, 6, 7, 8]) 0x240 ++ shstr) 0x280 ++ symtab) 0x2e0 ++ strtab) 0x300 ++ shdrs
  ⟨bs.toArray⟩

/-- The loader's view: each section's name, address, size and
permissions (writable, executable, `@nobits`), and the symbols. -/
def view (sp : Spec := {}) : Except Elf.Error (List (String × Nat × Nat × Bool × Bool × Bool) × List RawSym) := do
  let R ← Elf.parse (elf sp) >>= (·.toRawImage)
  pure (R.sections.map (fun s => (s.name, s.addr, s.size, s.write, s.exec, s.nobits)), R.symbols)

def viewErr (sp : Spec) : Option Elf.Error :=
  match view sp with | .error e => some e | .ok _ => none

def okSections : List (String × Nat × Nat × Bool × Bool × Bool) :=
  [(".text", 0x400100, 4, false, true, false), (".data", 0x401200, 8, true, false, false),
    (".bss", 0x401208, 8, true, false, true)]

theorem elf_ok : True := by
  run_tac expectEq ((view).toOption.map (·.1)) (some okSections)
  trivial

def okSyms : List RawSym :=
  [{ name := "main", value := 0x400100, size := 4, func := true },
    { name := "x", value := 0x401200, size := 4, func := false }]

def okBytes : List (List UInt8) := [[0xc3, 0x90, 0x90, 0x90], [1, 2, 3, 4, 5, 6, 7, 8], []]

def sectionBytes (sp : Spec := {}) : Option (List (List UInt8)) :=
  ((Elf.parse (elf sp) >>= (·.toRawImage)).map fun R => R.sections.map (·.bytes.toList)).toOption

theorem elf_ok_syms : True := by
  run_tac expectEq ((view).toOption.map (·.2)) (some okSyms)
  trivial

theorem elf_ok_bytes : True := by
  run_tac expectEq (sectionBytes) (some okBytes)
  trivial

/-- Segment 0 writable (`PF_W`): `.text` is writable, though its flags say not. -/
theorem elf_seg_write : True := by
  run_tac expectEq ((view { seg0flags := 7 }).toOption.map (·.1.head?)) (some (some (".text", 0x400100, 4, true, true, false)))
  trivial

/-- Segment 1 executable (`PF_X`): `.data` is executable, though its flags say not. -/
theorem elf_seg_exec : True := by
  run_tac expectEq ((view { seg1flags := 7 }).toOption.map (·.1[1]?)) (some (some (".data", 0x401200, 8, true, true, false)))
  trivial

/-- The loader grants the segment's permissions, and the segment must
grant what the section asks for (PR 18's first review): `.text`
(`SHF_EXECINSTR`) in a read-only segment, `.text` made `SHF_WRITE` in a
read-and-execute one, `.text` in an execute-only one. -/
theorem elf_seg_perm : True := by
  run_tac expectEq (viewErr { seg0flags := 4 }) (some (.permission ".text" "SHF_EXECINSTR, but its segment 0 is not executable (PF_X)"))
  run_tac expectEq (viewErr { textFlags := 7 }) (some (.permission ".text" "SHF_WRITE, but its segment 0 is not writable (PF_W)"))
  run_tac expectEq (viewErr { seg0flags := 1 }) (some (.permission ".text" "its segment 0 is not readable (PF_R)"))
  trivial

/-- A read-and-execute segment with a zero-filled tail (PR 18's second
review): Linux's zero fill there is not modelled. -/
theorem elf_ro_tail : True := by
  run_tac expectEq (viewErr { seg0memsz := 0x200 }) (some (.unsupported "loadable segment 0 is not writable but has a zero-filled tail (p_memsz > p_filesz)"))
  trivial

/-- `.data` named `.text`: two sections of one name (PR 18's second review). -/
theorem elf_dup_section : True := by
  run_tac expectEq (viewErr { dataName := 1 }) (some (.duplicateSection ".text"))
  trivial

/-- A string not terminated inside its table (the scan stops at the
table's end, not the file's). -/
theorem str_unterminated : True := by
  run_tac expectEq ((Elf.str ⟨#[0x61, 0x62, 0]⟩ 5 { ImageTests.sec0 with type := 3, size := 2 } 0).toOption) none
  run_tac expectEq ((Elf.str ⟨#[0x61, 0x62, 0]⟩ 5 { ImageTests.sec0 with type := 3, size := 3 } 0).toOption) (some "ab")
  run_tac expectEq ((Elf.str ⟨#[0x61, 0x62, 0]⟩ 5 { ImageTests.sec0 with type := 3, size := 3 } 1).toOption) (some "b")
  trivial

/-- The entry point in `.data`, or in no section: not code. -/
theorem elf_entry : True := by
  run_tac expectEq (viewErr { entry := 0x401200 }) (some (.entry 0x401200))
  run_tac expectEq (viewErr { entry := 0x500000 }) (some (.entry 0x500000))
  trivial

/-- `main`'s section index beyond the section table, or `SHN_COMMON`. -/
theorem elf_shndx : True := by
  run_tac expectEq (viewErr { mainShndx := 99 }) (some (.badSymbol 2 "section index 99 names no section (of 7)"))
  run_tac expectEq (viewErr { mainShndx := 0xfff2 }) (some (.badSymbol 2 "unsupported reserved section index 0xfff2"))
  trivial

/-- Segment 1 at `0x400200`: past segment 0's last byte (`0x400103`) but on its page. -/
theorem elf_page_overlap : True := by
  run_tac expectEq (viewErr { seg1vaddr := 0x400200, bssAddr := 0x400208 }) (some (.segmentsOverlap 0 1))
  trivial

theorem elf_offset : True := by
  run_tac expectEq (viewErr { dataOff := 0x208 }) (some (.offsetMismatch ".data"))
  trivial

/-- `.data` cut to 4 bytes and `.bss` at `0x401204`: in the segment's
file part (its 8 bytes). -/
theorem elf_nobits_in_file : True := by
  run_tac expectEq (viewErr { dataSize := 4, bssAddr := 0x401204 }) (some (.nobitsInFile ".bss"))
  trivial

/-- `.bss` at `0x401204`, inside `.data`: the sections overlap, which the
reader refuses before copying any section's bytes (PR 18's third
review). -/
theorem elf_section_overlap : True := by
  run_tac expectEq (viewErr { bssAddr := 0x401204 }) (some (.sectionsOverlap ".data" ".bss"))
  trivial

/-- The executable with its header's segment count set to `n` (the table
read is the original one): Linux loads a table of one to 73 entries
(4096 bytes; PR 18's third review). -/
def phnumErr (n : Nat) : Option Elf.Error :=
  match Elf.parse (elf {}) with
  | .ok f => match ({ f with header := { f.header with phnum := n } } : Elf.File).toRawImage with
    | .ok _ => none
    | .error e => some e
  | .error e => some e

def phnumMsg : String := "74 program headers: Linux loads a table of at most 4096 bytes (73 entries)"

theorem elf_phnum : True := by
  run_tac expectEq (phnumErr 73) none
  run_tac expectEq (phnumErr 74) (some (.unsupported phnumMsg))
  run_tac expectEq (phnumErr 0) (some (.unsupported "no program headers"))
  trivial

def interpMsg : String := "a program interpreter (PT_INTERP): not a static executable"

theorem elf_interp : True := by
  run_tac expectEq (viewErr { seg0type := 3 }) (some (.unsupported interpMsg))
  trivial

/-- `main` renamed `x`: two global symbols named `x`. -/
theorem elf_dup_global : True := by
  run_tac expectEq (viewErr { mainName := 6 }) (some (.duplicateSymbol "x"))
  trivial

/-- The loader's view alone (`ImageCheck.loaderProblems`, `--loader-only`):
no model and no listing; with a startup contract the entry point
(`0x400100`) must be the startup symbol's: `main`'s, not `x`'s (PR 18's
third review). -/
theorem loader_only : True := by
  run_tac expectEq (ImageCheck.loaderProblems (elf {}) none).length 0
  run_tac expectEq (ImageCheck.loaderProblems (elf {}) (some "main")).length 0
  run_tac expectEq (ImageCheck.loaderProblems (elf {}) (some "x")).length 1
  run_tac expectEq (ImageCheck.loaderProblems (elf { entry := 0x401200 }) none).length 1
  trivial

/-- A writable segment at `0x402800`, past the fixture's read-only data
range `[0x402000, 0x402003)` but on its page, is reported
(`ImageCheck.roSegmentProblems` compares pages; PR 18's third review). -/
theorem ro_segment_page : True := by
  run_tac expectEq (ImageCheck.roSegmentProblems (ImageTests.segsFile [ImageTests.seg 0 5 0x401000 0x20,
    ImageTests.seg 1 6 0x402800 8]) LinkTests.fixtureL) [.segmentInReadOnly 1]
  trivial

/-! ### Relocations -/

/-- One `Elf64_Rela` at offset 0 of the file: `R_X86_64_PC32` at `off`. -/
def relaBytes (off : Nat) : ByteArray := ⟨(le 8 off ++ le 8 2 ++ le 8 (2 ^ 64 - 4)).toArray⟩

def relaSec (target : Nat) : Elf.Section :=
  { ImageTests.sec0 with index := 3, name := ".rela.text", type := 4, size := 24, entsize := 24, info := target }

def debugSec : Elf.Section := { ImageTests.sec0 with index := 2, name := ".debug_x", type := 1, size := 0x10 }

def relocErr (off target : Nat) : Option Elf.Error :=
  match Elf.parseRelocs (relaBytes off) [ImageTests.sec0, ImageTests.textSec, debugSec] 1 (relaSec target) with
  | .error e => some e
  | .ok _ => none

/-- A relocation of an allocated section has its address in it: an
address of `.text` (at `0x401000`, `0x20` bytes; PR 18's first review). -/
theorem reloc_in_section : True := by
  run_tac expectEq (relocErr 0x401001 1) none
  run_tac expectEq (relocErr 0x401020 1) (some (.badReloc 3 0 "address 0x401020 is not in its section .text"))
  trivial

/-- A relocation of `.debug_x` (not allocated, `0x10` bytes at address
0): `ld` writes `r_offset` from the section's `sh_addr`, which need not be
0, so it is not checked (PR 18's third review). -/
theorem reloc_nonalloc : True := by
  run_tac expectEq (relocErr 0x8 2) none
  run_tac expectEq (relocErr 0x401001 2) none
  trivial

/-- A compressed `.debug_x` (`SHF_COMPRESSED`): its `sh_size` is not the
size its relocations address, so the offset is not checked (PR 18's
second review). -/
theorem reloc_compressed : True := by
  run_tac expectEq (match Elf.parseRelocs (relaBytes 0x401001) [ImageTests.sec0, ImageTests.textSec, { debugSec with flags := 0x800 }] 1 (relaSec 2) with | .ok _ => true | .error _ => false) true
  trivial

/-! ### PR 18's fourth review -/

/-- The executable with `e_phnum` set to `PN_XNUM` (`0xffff`) and the real
count (2) in section 0's `sh_info` (at `0x300 + 44`): the reader takes the
count from section 0, but Linux's loader reads `e_phnum` itself, so the
file is refused, also when only the flag is set on a parsed file. -/
def xnumElf : ByteArray := ((elf {}).set! 56 0xff |>.set! 57 0xff |>.set! (0x300 + 44) 2)

def xnumMsg : String := "e_phnum is PN_XNUM (0xffff): Linux applies its program-header limit to e_phnum itself"

def xnumErr : Option Elf.Error := match Elf.parse xnumElf >>= (·.toRawImage) with
  | .error e => some e
  | .ok _ => none

theorem elf_xnum : True := by
  run_tac expectEq ((Elf.parse xnumElf).toOption.map (·.header.phnum)) (some 2)
  run_tac expectEq ((Elf.parse xnumElf).toOption.map (·.header.phXnum)) (some true)
  run_tac expectEq ((Elf.parse (elf {})).toOption.map (·.header.phXnum)) (some false)
  run_tac expectEq ((Elf.parse xnumElf >>= (·.toRawImage)).toOption.isNone) true
  run_tac expectEq xnumErr (some (.unsupported xnumMsg))
  run_tac expectEq (ImageCheck.loaderProblems xnumElf none) [.elf (.unsupported xnumMsg)]
  trivial

/-- Symbols sharing a string-table offset (the names are decoded once per
offset and reused): `main` named by `loc`'s offset 8 is `loc`, and by
offset 9, inside it, `oc`. -/
theorem sym_shared_name : True := by
  run_tac expectEq ((view { mainName := 8 }).toOption.map fun v => v.2.map (·.name)) (some ["loc", "x"])
  run_tac expectEq ((view { mainName := 9 }).toOption.map fun v => v.2.map (·.name)) (some ["oc", "x"])
  run_tac expectEq ((Elf.parse (elf { mainName := 8 })).toOption.map (·.symbols.map (·.name))) (some ["", "loc", "loc", "x"])
  trivial

/-! ### PR 18's fifth review -/

/-- A relocation table of `n` entries at file offset `off`. -/
def relaAt (index off n : Nat) : Elf.Section := { relaSec 1 with index, offset := off, size := 24 * n }

def overlapMsg : String := "its relocation table overlaps that of section 3 in the file"

def overlapErr (ss : List Elf.Section) : Option Elf.Error :=
  match Elf.relocOverlapErrors ss with
  | .error e => some e
  | .ok () => none

/-- Two relocation tables at one range, or overlapping, are refused;
adjacent ones, or an empty one inside another, are not. -/
theorem reloc_overlap : True := by
  run_tac expectEq (overlapErr [relaAt 3 0x100 2, relaAt 4 0x130 1]) none
  run_tac expectEq (overlapErr [relaAt 3 0x100 2, relaAt 4 0x118 0]) none
  run_tac expectEq (overlapErr [relaAt 4 0x118 2, relaAt 3 0x100 2]) (some (.badSection 4 overlapMsg))
  run_tac expectEq (overlapErr [relaAt 3 0x100 2, relaAt 4 0x200 1, relaAt 5 0x100 1]).isSome true
  trivial

end VerifiedCC.Target.ElfTests
