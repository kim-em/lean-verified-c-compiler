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
* Lane D, dynamically linked executables (`dynF`): `dyn_ok`, `dyn_lazy`
  (eager binding required), `dyn_interp`, `dyn_interp_loader` (the
  loader is the mode's: glibc's or musl's interpreter, each refusing the
  other's), `dyn_musl_versions` (version tables and counts refused
  under musl's loader), `dyn_musl_lookup` (musl's lookup against the
  reader's walk), `dyn_musl_lookup_verdict` (its refusal's verdict),
  `dyn_musl_hash` (a lookup table required under
  musl's loader), `dyn_musl_copy` (copy relocations refused under
  musl's loader), `dyn_lazy_musl` (`-z now` as the profile's rule
  under musl's loader), `dyn_interp_mapped_musl` (the mapped name
  compared under musl's loader too), `dyn_tables` (the dynamic
  section's tables are the reader's), `dyn_relocs`, `plt_symbols` and
  `plt_got` (the PLT entries as the library's functions, the GOT's lazy
  stubs), `dyn_meta`, and `dyn_problems` (`ImageCheck.dynamicProblems`).
* PR 21's fifth review: `dyn_reloc_overlap` (overlapping dynamic
  relocation fields), `dyn_preinit` (preinitializers refused),
  `dyn_relro_partial` (`PT_GNU_RELRO`'s end rounded down to a page) and
  `dyn_relro_code` (no code under `PT_GNU_RELRO`).
* PR 21's sixth review: `dyn_reloc_meta` (no dynamic relocation into the
  loader's metadata) and `dyn_relro_unmapped` (every page of
  `PT_GNU_RELRO` mapped by a loadable segment).
* PR 21's seventh review (`lkF`): `dyn_lookup_tags` (the hash and version
  tags name their sections), `dyn_lookup_walk` (the tables are what the
  loader walks), `dyn_lookup_meta` (their ranges are the loader's
  metadata), `dyn_phdr_mapped` (the program headers mapped where
  `AT_PHDR` says) and `dyn_relro_empty` (an empty segment maps no page).
* PR 21's ninth review: `dyn_rela_layout` (the `DT_RELA` and `DT_JMPREL`
  ranges in a layout glibc applies as they are), `dyn_pltrel_tags`
  (`DT_PLTREL`, `DT_JMPREL` and `DT_PLTRELSZ` together), `dyn_interp_mapped`
  (the interpreter's name at `p_vaddr`), `dyn_hash_chains` (every chain a
  `DT_HASH` bucket reaches ends at 0) and `loader_relro_exec` (no
  executable page under `PT_GNU_RELRO`, in the loader's view too).
* PR 21's eleventh review: `dyn_verneed_file` (a version requirement
  names one of the `DT_NEEDED` dependencies).
* Foreign thread-local storage (issue #290, item 2; `tlsF`): `tls_ok`
  (another object's `PT_TLS`: `.tdata` a section of the view, `.tbss`
  and the thread-local symbols left out), `tls_two`, `tls_filesz`,
  `tls_align`, `tls_mapped`, `tls_inside`, `tls_meets` (each malformed
  case refused, naming its header), `tls_sym_value` (no symbol of the
  view labels the initialization image; GNU ld's `__start_S`/`__stop_S`
  bounds left out), `tls_sections` (a thread-local section's type,
  permissions and overlaps) and `tls_tbss_relocs` (a `.tbss` is no
  memory for the dynamic relocations).
* lld's `.relro_padding` (issue #244; `rpF`): `relro_padding_out` (the
  section is left out of the section view, `.got` and `.data` stay, and
  a thread-local symbol's offset is no address in it),
  `relro_padding_kept` (it stays in the view when any one condition of
  `Elf.File.relroPadding` fails: the name, `SHT_NOBITS`, `SHF_WRITE` in
  its header, no symbol of either table in it by raw `st_value` (a
  non-TLS symbol, whatever its section, absolute ones included) or by
  section index (any symbol), ending where
  `PT_GNU_RELRO` ends; and when its segment is executable) and
  `relro_padding_read_first` (a nonempty section meeting them is still refused
  for an overlap, a missing permission, no loading segment, or a range in
  its segment's file-backed part); and `relro_padding_whole` (`rpWhole`,
  `rpLld`: `toRawImage` on modified parsed records, with the padding
  omitted and kept, off a page boundary, in a segment running past it,
  and in lld's order between `.got` and `.data`).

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
  run_tac expectEq (err (header 2 1 62)) (some (.badHeader "e_type (ET_EXEC = 2, or ET_DYN = 3 for a PIE or a shared object)" 1))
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

/-- `withSegOff` at the address `vaddr`. -/
def withSegOffAt (off vaddr filesz memsz : Nat) : List UInt8 :=
  ((header 2 2 62).set 32 64 |>.set 56 1) ++
    le 4 1 ++ le 4 5 ++ le 8 off ++ le 8 vaddr ++ le 8 vaddr ++ le 8 filesz ++ le 8 memsz ++ le 8 0x1000

/-- A segment with no file contents at an address inside a page: the
kernel maps that page from the file (`elf_map` maps `p_filesz` plus the
address's offset in its page), so the page `p_offset` rounds down to
must start in the file (#169's twenty-first review); at a page-aligned
address nothing is mapped from the file. -/
theorem seg_bss_unaligned : True := by
  run_tac expectEq (err (withSegOffAt 0x10010 0x400010 0 0x1000)) (some (.badSegment 0 "no file contents at an address inside a page, whose file page starts beyond the file (120 bytes)"))
  run_tac expectEq (err (withSegOffAt 0x10 0x400010 0 0x1000)) none
  run_tac expectEq (err (withSegOffAt 0x10000 0x400000 0 0x1000)) none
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
  /-- `main`'s `st_other` (its visibility in the low two bits). -/
  mainOther : Nat := 0
  entry : Nat := 0x400100
  seg0memsz : Nat := 0x104
  dataName : Nat := 7
  textFlags : Nat := 6
  dataSize : Nat := 8
  dataType : Nat := 1
  dataAlign : Nat := 1

def pad (bs : List UInt8) (n : Nat) : List UInt8 := bs ++ List.replicate (n - bs.length) 0

def phdr (type flags off vaddr filesz memsz : Nat) : List UInt8 :=
  le 4 type ++ le 4 flags ++ le 8 off ++ le 8 vaddr ++ le 8 vaddr ++ le 8 filesz ++ le 8 memsz ++ le 8 0x1000

def shdr (name type flags addr off size : Nat) (link info entsize : Nat := 0) (align : Nat := 1) : List UInt8 :=
  le 4 name ++ le 4 type ++ le 8 flags ++ le 8 addr ++ le 8 off ++ le 8 size ++ le 4 link ++ le 4 info ++
    le 8 align ++ le 8 entsize

def sym (name info shndx value size : Nat) (other : Nat := 0) : List UInt8 :=
  le 4 name ++ [info.toUInt8, other.toUInt8] ++ le 2 shndx ++ le 8 value ++ le 8 size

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
  let symtab := sym 0 0 0 0 0 ++ sym 8 1 2 0x401204 4 ++ sym sp.mainName 0x12 sp.mainShndx 0x400100 4 sp.mainOther ++ sym 6 0x11 2 0x401200 4
  let strtab := strs ["", "main", "x", "loc"]
  let shdrs := List.replicate 64 0 ++ shdr 1 1 sp.textFlags 0x400100 0x100 4 ++ shdr sp.dataName sp.dataType sp.dataFlags 0x401200 sp.dataOff sp.dataSize (align := sp.dataAlign) ++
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
  [{ name := "main", value := 0x400100, size := 4, func := true, obj := false },
    { name := "x", value := 0x401200, size := 4, func := false, obj := true }]

def okBytes : List (List UInt8) := [[0xc3, 0x90, 0x90, 0x90], [1, 2, 3, 4, 5, 6, 7, 8], []]

def sectionBytes (sp : Spec := {}) : Option (List (List UInt8)) :=
  ((Elf.parse (elf sp) >>= (·.toRawImage)).map fun R => R.sections.map (·.bytes.toList)).toOption

theorem elf_ok_syms : True := by
  run_tac expectEq ((view).toOption.map (·.2)) (some okSyms)
  trivial

theorem elf_ok_bytes : True := by
  run_tac expectEq (sectionBytes) (some okBytes)
  trivial

/-- A symbol's visibility is the low two bits of `st_other` (ELF gABI,
`ELF64_ST_VISIBILITY`; #245): `main` is `STV_DEFAULT` by default,
`STV_HIDDEN` with `st_other` 2 or `0xfe`, `STV_PROTECTED` with 3,
`STV_INTERNAL` with 1 or `0xfd`. -/
def mainVis (sp : Spec := {}) : Option (Option Nat) :=
  (Elf.parse (elf sp)).toOption.map fun f => (f.symbols.find? (·.name == "main")).map (·.vis)

theorem elf_sym_vis : True := by
  run_tac expectEq (mainVis) (some (some 0))
  run_tac expectEq (mainVis { mainOther := 2 }) (some (some 2))
  run_tac expectEq (mainVis { mainOther := 0xfe }) (some (some 2))
  run_tac expectEq (mainVis { mainOther := 3 }) (some (some 3))
  run_tac expectEq (mainVis { mainOther := 1 }) (some (some 1))
  run_tac expectEq (mainVis { mainOther := 0xfd }) (some (some 1))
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

/-- Segment 1, with its `.bss` tail, below segment 0 in memory but after
it in the header table: refused (#169's sixth review). -/
theorem elf_load_order : True := by
  run_tac expectEq (viewErr { seg1vaddr := 0x3ff200, bssAddr := 0x3ff208 }) (some (.unsupported "loadable segment 1 follows segment 0 but has a lower p_vaddr (the loader zero-fills tails in header order)"))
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

def interpMsg : String := "a program interpreter, a dynamic segment, a dynamic section and a dynamic symbol table are needed"

/-- A program interpreter alone (no dynamic section): refused (lane D:
a dynamically linked executable needs all of its dynamic linking
information, `File.dynamicErrors`). -/
theorem elf_interp : True := by
  run_tac expectEq (viewErr { seg0type := 3 }) (some (.dynamic interpMsg))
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

/-! ### Dynamically linked executables (lane D)

`dynF`, a parsed file standing for `gcc -no-pie -Wl,-z,now`'s output (its
file offsets are its addresses less `0x400000`): `.interp` naming the
psABI's interpreter; `.plt` at `0x400040` with `labs`'s entry at
`0x400050` (`jmp *0x400100(%rip)`, then its lazy stub `push $0` at
`0x400056`); `.got` at `0x400100` holding `0x400056`; `labs`'s
`R_X86_64_JUMP_SLOT` there (`.rela.plt`, the `DT_JMPREL` table);
`environ`, a weak object copied to `.dynbss` at `0x400180`
(`R_X86_64_COPY`, `.rela.dyn`); the dynamic section with `DF_BIND_NOW`.
The tests call the reader's dynamic checks on it (`File.dynamicErrors`,
`pltSymbols`, `dynDefSymbols`, `dynMeta`, `versionedDynName`), changed
one thing at a time. -/

def dsec (index : Nat) (name : String) (type flags addr size : Nat) (link info entsize : Nat := 0) : Elf.Section :=
  { index, name, type, flags, addr, offset := addr - 0x400000, size, link, info, entsize }

def dynSections : List Elf.Section :=
  [ImageTests.sec0, dsec 1 ".interp" 1 2 0x400000 28, dsec 2 ".plt" 1 6 0x400040 32, dsec 3 ".got" 1 3 0x400100 8,
    dsec 4 ".dynsym" 11 2 0x400110 72 5 1 24, dsec 5 ".dynstr" 3 2 0x400128 20, dsec 6 ".dynbss" 8 3 0x400180 8,
    dsec 7 ".rela.plt" 4 0x42 0x400140 24 4 3 24, dsec 8 ".rela.dyn" 4 2 0x400160 24 4 0 24,
    dsec 9 ".dynamic" 6 3 0x400190 0x80 5 0 16]

/-- The file's bytes: the interpreter's name, the PLT (`PLT0`, then
`labs`'s entry, its displacement `disp`) and the GOT slot `got`. -/
def dynBytes (interp : String := Elf.Loader.glibc.interp) (disp : Nat := 0xaa) (got : Nat := 0x400056) : ByteArray :=
  let plt := [0xff, 0x35] ++ List.replicate 14 0 ++ [0xff, 0x25] ++ le 4 disp ++ [0x68] ++ le 4 0 ++ [0xe9] ++ le 4 0
  ⟨(pad (pad (pad (interp.toUTF8.toList ++ [0]) 0x40 ++ plt) 0x100 ++ le 8 got) 0x200).toArray⟩

def dynSyms : List Elf.Symbol :=
  [{ index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
    { index := 1, name := "labs", value := 0, size := 0, bind := 1, type := 2, shndx := 0 },
    { index := 2, name := "environ", value := 0x400180, size := 8, bind := 2, type := 1, shndx := 6 }]

def dynTagsOk : List (Nat × Nat) :=
  [(1, 1), (5, 0x400128), (10, 20), (6, 0x400110), (11, 24), (23, 0x400140), (2, 24), (20, 7), (7, 0x400160),
    (8, 24), (9, 24), (30, 8)]

def plt7 : Elf.Reloc := { offset := 0x400100, type := 7, sym := 1, addend := 0 }
def copy5 : Elf.Reloc := { offset := 0x400180, type := 5, sym := 2, addend := 0 }

def dynF (bytes : ByteArray := dynBytes) (tags : List (Nat × Nat) := dynTagsOk) (pltRel : Elf.Reloc := plt7)
    (dynRel : Elf.Reloc := copy5) (interpSz : Nat := 28) (sections : List Elf.Section := dynSections) : Elf.File :=
  { bytes
    header := { type := 2, entry := 0x400050, phoff := 0, shoff := 0, phnum := 3, shnum := 10, shstrndx := 0 }
    segments := [{ index := 0, type := 3, flags := 4, offset := 0, vaddr := 0x400000, filesz := interpSz, memsz := interpSz, align := 1 },
      { index := 1, type := 2, flags := 6, offset := 0x190, vaddr := 0x400190, filesz := 0x80, memsz := 0x80, align := 8 },
      { index := 2, type := 1, flags := 6, offset := 0, vaddr := 0x400000, filesz := 0x210, memsz := 0x210, align := 0x1000 }]
    sections
    symbols := []
    hasSymtab := true
    relocs := []
    dynsyms := dynSyms
    dynRelocs := [{ index := 7, name := ".rela.plt", target := 3, relocs := [pltRel] },
      { index := 8, name := ".rela.dyn", target := 0, relocs := [dynRel] }]
    dynamic := tags }

def dynErr (f : Elf.File) : Option Elf.Error :=
  match f.dynamicErrors with | .ok () => none | .error e => some e

/-- The file passes; its PLT gives `labs` at its entry, and its dynamic
symbols `environ`, a weak object. -/
theorem dyn_ok : True := by
  run_tac expectEq ((dynF).isDynamic) true
  run_tac expectEq (dynErr (dynF)) none
  run_tac expectEq ((dynF).pltSymbols.toOption) (some [{ name := "labs", value := 0x400050, size := 16, func := true, obj := false }])
  run_tac expectEq ((dynF).dynDefSymbols) [{ name := "environ", value := 0x400180, size := 8, func := false, obj := true, weak := true }]
  run_tac expectEq ((dynF).dynTargets) [(0x400100, 0x400108), (0x400180, 0x400188)]
  trivial

/-- Lazy binding: no `DT_BIND_NOW`, `DF_BIND_NOW` or `DF_1_NOW` (the
loader would resolve the slot at the first call, through the lazy stub,
which the reader does not cover). `DF_1_NOW` or `DT_BIND_NOW` alone
suffices. -/
theorem dyn_lazy : True := by
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter (·.1 != 30)))) (some (.dynamic "lazy binding: link with -z now (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW)"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter (·.1 != 30) ++ [(0x6ffffffb, 1)]))) none
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter (·.1 != 30) ++ [(24, 0)]))) none
  trivial

/-- Another interpreter (one byte changed), or the name without its NUL. -/
theorem dyn_interp : True := by
  run_tac expectEq (dynErr (dynF (bytes := dynBytes "/lib64/ld-linux-x86-64.so.3"))) (some (.dynamic "the program interpreter is not /lib64/ld-linux-x86-64.so.2"))
  run_tac expectEq (dynErr (dynF (interpSz := 27))) (some (.dynamic "the program interpreter is not /lib64/ld-linux-x86-64.so.2"))
  trivial

/-- The loader's tables are the reader's: `DT_SYMTAB` elsewhere,
`DT_JMPREL` naming no relocation section, an unknown tag, a text
relocation, a tag twice. -/
theorem dyn_tables : True := by
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.map fun (t, v) => if t == 6 then (t, v + 24) else (t, v)))) (some (.dynamic "DT_SYMTAB is not the dynamic symbol table"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.map fun (t, v) => if t == 23 then (t, v + 8) else (t, v)))) (some (.dynamic "the relocation table at 0x400148 is no dynamic relocation section"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(22, 0)]))) (some (.dynamic "unsupported dynamic tag 0x16"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(30, 4)]))) (some (.dynamic "dynamic tag 0x1e more than once"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.map fun (t, v) => if t == 30 then (t, 12) else (t, v)))) (some (.dynamic "DT_FLAGS 0xc: only DF_ORIGIN and DF_BIND_NOW are supported"))
  trivial

/-- `DT_RELACOUNT`: a nonzero count makes the loader apply the leading
`DT_RELA` entries as relative relocations, which a non-PIE has none of; a
count of 0 asks for nothing (PR 21's fourth review). -/
theorem dyn_relacount : True := by
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(0x6ffffff9, 0)]))) none
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(0x6ffffff9, 1)]))) (some (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)"))
  trivial

/-- `dynSections` with section `i` changed by `g`. -/
def dynSecsWith (i : Nat) (g : Elf.Section → Elf.Section) : List Elf.Section :=
  dynSections.map fun s => if s.index == i then g s else s

/-- The tables the loader reads by address are the bytes the reader
decodes: `DT_SYMTAB`, `DT_STRTAB`, `DT_JMPREL` and `DT_RELA` still match
their sections' addresses, but a section's file offset is not the one its
segment maps (so the reader would decode other bytes than the loader
reads), or it is not allocated, or it has no file contents, or it lies
outside every loadable segment (PR 21's fourth review). -/
theorem dyn_backed : True := by
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 4 fun s => { s with offset := s.offset + 24 }))) (some (.dynamic "the dynamic symbol table is not loaded from its file contents"))
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 4 fun s => { s with flags := 0 }))) (some (.dynamic "the dynamic symbol table is not loaded from its file contents"))
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 5 fun s => { s with offset := s.offset + 1 }))) (some (.dynamic "the dynamic string table is not loaded from its file contents"))
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 5 fun s => { s with type := 8 }))) (some (.dynamic "the dynamic string table is not loaded from its file contents"))
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 7 fun s => { s with offset := s.offset + 24 }))) (some (.dynamic "the relocation table at 0x400140 is not loaded from its file contents"))
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 8 fun s => { s with flags := 0 }))) (some (.dynamic "the relocation table at 0x400160 is not loaded from its file contents"))
  run_tac expectEq (dynErr (dynF (sections := dynSecsWith 9 fun s => { s with offset := s.offset + 16 }))) (some (.dynamic "the dynamic section is not loaded from its file contents"))
  run_tac expectEq (dynErr { dynF with segments := dynF.segments.take 2 }) (some (.dynamic "the dynamic section is not loaded from its file contents"))
  trivial

/-- The dynamic relocations: a `R_X86_64_RELATIVE`, a `R_X86_64_JUMP_SLOT`
outside the `DT_JMPREL` table, a `R_X86_64_COPY` whose field is in
`.plt` (not writable), and a `R_X86_64_GLOB_DAT` field in `.interp`. -/
theorem dyn_relocs : True := by
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 8 }))) (some (.dynReloc 8 0 "type 8 is not R_X86_64_64, _COPY, _GLOB_DAT or _JUMP_SLOT (or _RELATIVE in a PIE)"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 7 }))) (some (.dynReloc 8 0 "R_X86_64_JUMP_SLOT outside the DT_JMPREL table"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with offset := 0x400040 }))) (some (.dynReloc 8 0 "its field at 0x400040 is not inside one writable section that is not executable"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400000 }))) (some (.dynReloc 8 0 "its field at 0x400000 is not inside one writable section that is not executable"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, addend := 8 }))) (some (.dynReloc 8 0 "addend 8, not 0"))
  trivial

/-- Two dynamic relocations writing one field (a `R_X86_64_GLOB_DAT` at
`labs`'s jump slot) are refused: the slot's loaded value would depend on
the loader's order (PR 21's fifth review). -/
theorem dyn_reloc_overlap : True := by
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400100 }))) (some (.dynamic "the dynamic relocations' fields at 0x400100 and 0x400100 overlap"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6 }))) none
  trivial

/-- A dynamic relocation into the loader's metadata (`File.loaderMeta`)
is refused, even where the section is writable (PR 21's sixth review):
a `R_X86_64_GLOB_DAT` into `.dynamic`; into `.dynsym`, `.rela.plt` or
`.dynstr` made writable; into a range only `DT_STRTAB`/`DT_STRSZ` names; into a writable GNU hash
or version table. A field in `.dynbss` or a writable `.data` outside
them is not. -/
theorem dyn_reloc_meta : True := by
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400190 }))) (some (.dynReloc 8 0 "its field at 0x400190 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400118 }) (sections := dynSecsWith 4 fun s => { s with flags := 3 }))) (some (.dynReloc 8 0 "its field at 0x400118 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400140 }) (sections := dynSecsWith 7 fun s => { s with flags := 0x43 }))) (some (.dynReloc 8 0 "its field at 0x400140 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400130 }) (sections := dynSecsWith 5 fun s => { s with flags := 3 }))) (some (.dynReloc 8 0 "its field at 0x400130 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter (·.1 != 1)) (dynRel := { copy5 with type := 6, offset := 0x400130 }) (sections := dynSections.map fun s =>
    if s.index == 4 then { s with size := 24 } else if s.index == 5 then { s with flags := 3, type := 1 } else s))) (some (.dynReloc 8 0 "its field at 0x400130 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400178 }) (sections := dynSections ++ [dsec 10 ".gnu.hash" 0x6ffffff6 3 0x400178 8]))) (some (.dynReloc 8 0 "its field at 0x400178 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400178 }) (sections := dynSections ++ [dsec 10 ".gnu.version" 0x6fffffff 3 0x400178 8]))) (some (.dynReloc 8 0 "its field at 0x400178 meets the dynamic loader's metadata"))
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400178 }) (sections := dynSections ++ [dsec 10 ".data" 1 3 0x400178 8]))) none
  run_tac expectEq (dynErr (dynF (dynRel := { copy5 with type := 6 }))) none
  trivial

/-- The executable's preinitializers (`DT_PREINIT_ARRAY`,
`DT_PREINIT_ARRAYSZ`), which the loader runs before `e_entry`, are
refused; its initializers and finalizers, which run after it, are not
(PR 21's fifth review). -/
theorem dyn_preinit : True := by
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(32, 0x400100)]))) (some (.dynamic "unsupported dynamic tag 0x20"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(33, 8)]))) (some (.dynamic "unsupported dynamic tag 0x21"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(12, 0x400050), (25, 0x400100), (27, 8), (13, 0x400050), (26, 0x400100), (28, 8)]))) none
  trivial

/-- The PLT: a corrupted displacement (the entry jumps through another
field, no `R_X86_64_JUMP_SLOT`'s, so `labs` has no address); the
relocation moved off the slot (likewise); a corrupted GOT slot, which no
longer holds the entry's lazy stub (the consistency check); an `endbr64`
entry (`.plt.sec`'s form) through the same slot. -/
theorem plt_symbols : True := by
  run_tac expectEq ((dynF (bytes := dynBytes (disp := 0xab))).pltSymbols.toOption) (some [])
  run_tac expectEq ((dynF (pltRel := { plt7 with offset := 0x400108 })).pltSymbols.toOption) (some [])
  run_tac expectEq (Elf.File.pltSlot ⟨#[0xf3, 0x0f, 0x1e, 0xfa, 0xff, 0x25, 0xa6, 0, 0, 0]⟩ 0 0x400050) (some 0x400100)
  run_tac expectEq (Elf.File.pltSlot ⟨#[0xf3, 0x0f, 0x1e, 0xfa, 0xf2, 0xff, 0x25, 0xa5, 0, 0, 0]⟩ 0 0x400050) (some 0x400100)
  run_tac expectEq (Elf.File.pltSlot ⟨#[0xff, 0x25, 0xfa, 0xff, 0xff, 0xff]⟩ 0 0x400050) (some 0x400050)
  run_tac expectEq (Elf.File.pltSlot ⟨#[0xff, 0x35, 0xaa, 0, 0, 0]⟩ 0 0x400050) none
  trivial

theorem plt_got : True := by
  run_tac expectEq ((dynF (bytes := dynBytes (got := 0x400057))).pltSymbols.toOption) none
  run_tac expectEq ((dynF (bytes := dynBytes (got := 0x400050))).pltSymbols.toOption) none
  trivial

/-- The dynamic-linking metadata is not part of the program; `.got`,
`.dynbss` and `.dynamic` (writable) and `.plt` are; and a symbol-table
name `environ@GLIBC_2.2.5` at the copied object is `ld`'s versioned name
of it, left out, but not at another address. -/
theorem dyn_meta : True := by
  run_tac expectEq (dynSections.map (dynF).dynMeta) [false, true, false, false, true, true, false, true, true, false]
  run_tac expectEq ((dynF).versionedDynName { index := 9, name := "environ@GLIBC_2.2.5", value := 0x400180, size := 8, bind := 2, type := 1, shndx := 6 }) true
  run_tac expectEq ((dynF).versionedDynName { index := 9, name := "environ@GLIBC_2.2.5", value := 0x400188, size := 8, bind := 2, type := 1, shndx := 6 }) false
  run_tac expectEq ((dynF).versionedDynName { index := 9, name := "environ", value := 0x400180, size := 8, bind := 2, type := 1, shndx := 6 }) false
  trivial

/-- A writable loadable segment mapping `[0x400000, 0x410000)`, so that a
`PT_GNU_RELRO` range there is mapped (`ImageCheck.relroCovered`). -/
def rwAll : Elf.Segment :=
  { index := 2, type := Elf.PT_LOAD, flags := 6, offset := 0, vaddr := 0x400000, filesz := 0x10000, memsz := 0x10000, align := 0x1000 }

/-- The file `dynProblemsOf` checks: `ImageTests.relocFile 1` with one
dynamic relocation `rel`, the dynamic symbol `dsym`, and a `PT_GNU_RELRO`
of `relroSz` bytes at `relro`. -/
def dynFileOf (rel : Elf.Reloc) (dsym : Elf.Symbol) (relro : Nat) (interp : Bool := true)
    (dynAt : Option Nat := none) (relroSz : Nat := 0x10) (loads : List Elf.Segment := [rwAll])
    (type : Nat := 2) : Elf.File :=
  let f := ImageTests.relocFile 1
  { f with
    header := { f.header with type }
    dynsyms := dynSyms.take 1 ++ [dsym]
    dynRelocs := [{ index := 8, name := ".rela.dyn", target := 0, relocs := [rel] }]
    sections := f.sections ++ (dynAt.map fun a => dsec 9 ".dynamic" 6 3 a 0x20 5 0 16).toList
    segments := [{ index := 0, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0, vaddr := relro, filesz := relroSz, memsz := relroSz, align := 1 }] ++
      (if interp then [{ index := 1, type := Elf.PT_INTERP, flags := 4, offset := 0, vaddr := 0x400000, filesz := 28, memsz := 28, align := 1 }] else []) ++
      loads }

/-- The dynamic loader's writes in the image (`ImageCheck.dynamicProblems`)
against the linking fixture (our pieces at `0x401000`, `0x402000`,
`0x403000`, `0x404000`): a relocation field in our `.data`, a dynamic
symbol defined at our `main`, a `PT_GNU_RELRO` over our `.data` (and its
objects) or over our `.rodata` (no object there). -/
def dynProblemsOf (rel : Elf.Reloc) (dsym : Elf.Symbol) (relro : Nat) (interp : Bool := true)
    (dynAt : Option Nat := none) (relroSz : Nat := 0x10) (loads : List Elf.Segment := [rwAll])
    (L : Link.Linked := LinkTests.fixtureL) (type : Nat := 2) : List ImageCheck.Problem :=
  ImageCheck.dynamicProblems (dynFileOf rel dsym relro interp dynAt relroSz loads type) L

def far : Elf.Symbol := { index := 1, name := "far", value := 0x405000, size := 8, bind := 1, type := 1, shndx := 1 }

theorem dyn_problems : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x403004, sym := 1 } far 0x405100) [.dynReloc 0x403004 0x40300c]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } { far with name := "main", value := 0x401000 } 0x405100) [.dynExport "main"]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x403000 (relroSz := 0x1000)) [.relro 0x403000 0x404000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x402ff8) [.relro 0x402000 0x403000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x401ff8) [.relro 0x401000 0x402000]
  trivial

/-- `dynFileOf` with a `PT_GNU_RELRO` page over our `.data`. -/
def relroDataF : Elf.File := dynFileOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x403000 (relroSz := 0x1000)

/-- **A RELRO range over our `.data`** (docs/TRUST.md, *What the
open target semantics assumes of the environment*): the file whose `PT_GNU_RELRO` covers our `.data` page gives the
range `[0x403000, 0x404000)` (`ImageCheck.relroRanges`); `Link.link` drops
it from a foreign component (`Linked.relroKept`,
`LinkTests.relro_over_our_data_dropped`), and `ImageCheck.dynamicProblems`
reports it. -/
theorem dyn_problems_relro_data : True := by
  run_tac expectEq (ImageCheck.relroRanges relroDataF) [(0x403000, 0x404000)]
  run_tac expectEq (LinkTests.relroOf (Link.link [LinkTests.unitA, { LinkTests.libc with relro := ImageCheck.relroRanges relroDataF }] LinkTests.envRetL)) []
  run_tac expectEq (ImageCheck.dynamicProblems relroDataF LinkTests.fixtureL) [.relro 0x403000 0x404000]
  trivial

/-- A foreign `.text` piece at `0x406000`, after the fixture's pieces. -/
def foreignTextL : Link.Linked :=
  { LinkTests.fixtureL with
    pieces := LinkTests.fixtureL.pieces ++ [{ foreign := true, kind := .text, base := 0x406000, dirs := [Link.blank 1] }] }

/-- glibc rounds both ends of `PT_GNU_RELRO` down to pages
(`_dl_protect_relro`), so a trailing partial page stays writable (PR 21's
fifth review): a range inside our `.data`'s page protects nothing; a
range `[0x405000, 0x406010)` protects only the page `0x405000`, not the
foreign code at `0x406000`; one to `0x407000` protects that too. -/
theorem dyn_relro_partial : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x403000) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x1010) (L := foreignTextL)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (L := foreignTextL)) [.relro 0x405000 0x407000]
  trivial

/-- `PROT_READ` takes away execute permission: `PT_GNU_RELRO` over
foreign code (a foreign `.text` piece, or an executable segment) is
refused, as over a non-executable segment it is not (PR 21's fifth
review). -/
theorem dyn_relro_code : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x406000 (relroSz := 0x1000) (L := foreignTextL)) [.relro 0x406000 0x407000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x407000 (relroSz := 0x1000) (L := foreignTextL)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x407000 (relroSz := 0x1000)
    (loads := [{ index := 2, type := Elf.PT_LOAD, flags := 5, offset := 0x7000, vaddr := 0x407000, filesz := 0x10, memsz := 0x10, align := 0x1000 }])) [.relro 0x407000 0x408000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x407000 (relroSz := 0x1000)
    (loads := [{ index := 2, type := Elf.PT_LOAD, flags := 6, offset := 0x7000, vaddr := 0x407000, filesz := 0x10, memsz := 0x10, align := 0x1000 }])) []
  trivial

/-- `PT_GNU_RELRO` is applied by the dynamic loader: in a constructed
`ET_EXEC` file without a program interpreter (the shell test's static
`-nostdlib` link is the real case), nothing applies it, by
the trusted premise on static startup (an `ET_DYN` file without one, a
shared object or a static PIE, is dynamically loaded for the RELRO
helpers, `relro_shared_object`; the reader refuses a static PIE and
reads a shared object since PIC PR 4a, `Elf.File.toRawImage`), and the range may
meet our pieces' objects; in a file with one it may not (PR 21's fourth
review). -/
theorem dyn_relro_static : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x402ff8 (interp := false)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x401ff8 (interp := false)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x402ff8 (interp := true)) [.relro 0x402000 0x403000]
  trivial

/-- The dynamic section, whose `DT_DEBUG` value the loader writes, is
foreign: placed over our `.data` (a custom layout) it is refused; at
`0x405100`, outside our pieces, it is not (PR 21's fourth review). -/
theorem dyn_section_foreign : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (dynAt := some 0x405100)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (dynAt := some 0x403000)) [.dynSection 0x403000 0x403020]
  trivial

/-- A writable loadable segment of `n` bytes at `a`. -/
def seg (i a n : Nat) : Elf.Segment :=
  { index := i, type := Elf.PT_LOAD, flags := 6, offset := 0, vaddr := a, filesz := n, memsz := n, align := 0x1000 }

/-- Every page of `PT_GNU_RELRO` must be mapped (PR 21's sixth review):
glibc `mprotect`s the whole range, which fails on an unmapped page. The
range `[0x405000, 0x407000)` with only the page `0x405000` loaded (the
gap at `0x406000`), or with the pages on both sides of that gap loaded,
or with nothing loaded, is refused; loaded by two
segments, listed in either order (the page-rounded `p_memsz` of a short
one counts), or by one, it is not. -/
theorem dyn_relro_unmapped : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (loads := [seg 2 0x405000 0x1000])) [.relroUnmapped 0x405000 0x407000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x3000) (loads := [seg 2 0x405000 0x1000, seg 3 0x407000 0x1000])) [.relroUnmapped 0x405000 0x408000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (loads := [])) [.relroUnmapped 0x405000 0x407000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (loads := [seg 2 0x406000 0x10, seg 3 0x405000 0x1000])) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (loads := [seg 2 0x405000 0x1000, seg 3 0x406000 0x10])) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405800 (relroSz := 0x1810) (loads := [seg 2 0x405800 0x1001])) []
  trivial

/-! ### PR 21's seventh review -/

/-- The lookup and version tables after `dynBytes` (at `0x400210`):
`.hash` (one bucket, the chain of the three dynamic symbols),
`.gnu.hash` (one bucket, one Bloom word, the chain of `labs` and
`environ`), `.gnu.version` (`labs` at version 2, `environ` global) and
`.gnu.version_r` (one needed file, one version, index 2), each changed
by the arguments. -/
def lkBytes (hash : List Nat := [1, 3, 1, 0, 2, 0]) (gbucket : Nat := 1) (gfirst : Nat := 2) (glast : Nat := 3) (bloomw : Nat := 0xff)
    (gshift : Nat := 6) (versym : List Nat := [0, 2, 1]) (vnNext : Nat := 0) (vnaNext : Nat := 0) (vnaOther : Nat := 2) (vnFile : Nat := 0) (vnaHash : Nat := 0x09691a75) :
    List UInt8 :=
  let h := hash.flatMap (le 4)
  let g := le 4 1 ++ le 4 1 ++ le 4 1 ++ le 4 gshift ++ le 8 bloomw ++ le 4 gbucket ++ le 4 gfirst ++ le 4 glast
  let v := versym.flatMap (le 2)
  let r := le 2 1 ++ le 2 1 ++ le 4 vnFile ++ le 4 16 ++ le 4 vnNext ++
    le 4 vnaHash ++ le 2 0 ++ le 2 vnaOther ++ le 4 0 ++ le 4 vnaNext
  pad (pad (pad h 0x18 ++ g) 0x40 ++ v) 0x48 ++ r

def lkSections (hashSz : Nat := 24) : List Elf.Section :=
  [dsec 10 ".hash" 5 2 0x400210 hashSz 4 0 4, dsec 11 ".gnu.hash" 0x6ffffff6 2 0x400228 36 4 0 0,
    dsec 12 ".gnu.version" 0x6fffffff 2 0x400250 6 4 0 2, dsec 13 ".gnu.version_r" 0x6ffffffe 2 0x400258 32 5 1 0]

def lkTags : List (Nat × Nat) :=
  [(4, 0x400210), (0x6ffffef5, 0x400228), (0x6ffffff0, 0x400250), (0x6ffffffe, 0x400258), (0x6fffffff, 1)]

/-- `dynF` with the lookup and version tables loaded after it. -/
def lkF (bytes : List UInt8 := lkBytes) (tags : List (Nat × Nat) := dynTagsOk ++ lkTags)
    (sections : List Elf.Section := dynSections ++ lkSections) (dynRel : Elf.Reloc := { copy5 with type := 6 }) : Elf.File :=
  let f := dynF (bytes := ⟨(pad (dynBytes).toList 0x210 ++ bytes).toArray⟩) (tags := tags) (sections := sections) (dynRel := dynRel)
  { f with segments := f.segments.map fun g => if g.type == Elf.PT_LOAD then { g with filesz := 0x278, memsz := 0x278 } else g }

def dynErrL (ld : Elf.Loader) (f : Elf.File) : Option Elf.Error :=
  match f.dynamicErrors ld with | .ok () => none | .error e => some e

/-- `dynF` naming musl's interpreter (its name, NUL-terminated, is 25
bytes), with `lkF`'s `DT_HASH` and `DT_GNU_HASH` tables (no version
table: musl's loader refuses them) and `environ`'s `R_X86_64_GLOB_DAT`
for `dynF`'s copy relocation, which musl's loader refuses
(`dyn_musl_copy`). -/
def dynMusl (tags : List (Nat × Nat) := dynTagsOk) (sections : List Elf.Section := dynSections) (dynRel : Elf.Reloc := { copy5 with type := 6 })
    (tables : List UInt8 := lkBytes) : Elf.File :=
  let f := dynF (bytes := ⟨(pad (dynBytes Elf.Loader.musl.interp).toList 0x210 ++ tables).toArray⟩) (interpSz := 25)
    (tags := tags ++ [(4, 0x400210), (0x6ffffef5, 0x400228)]) (sections := sections ++ lkSections.take 2) (dynRel := dynRel)
  { f with segments := f.segments.map fun g => if g.type == Elf.PT_LOAD then { g with filesz := 0x278, memsz := 0x278 } else g }

/-- The loader is the mode's, never the file's (docs/TRUST.md, *musl's
dynamic loader*): under musl's loader the file must name
`/lib/ld-musl-x86_64.so.1`, under glibc's the psABI's interpreter, and
each refuses the other's. The default is glibc's. -/
theorem dyn_interp_loader : True := by
  run_tac expectEq (dynErrL .musl dynMusl) none
  run_tac expectEq (dynErrL .glibc dynMusl) (some (.dynamic "the program interpreter is not /lib64/ld-linux-x86-64.so.2"))
  run_tac expectEq (dynErrL .musl (dynF)) (some (.dynamic "the program interpreter is not /lib/ld-musl-x86_64.so.1"))
  run_tac expectEq (dynErrL .glibc (dynF)) (dynErr (dynF))
  run_tac expectEq (dynErrL .musl (dynF (bytes := dynBytes "/lib/ld-musl-x86_64.so.2") (interpSz := 25))) (some (.dynamic "the program interpreter is not /lib/ld-musl-x86_64.so.1"))
  run_tac expectEq (dynErrL .musl (dynF (bytes := dynBytes Elf.Loader.musl.interp) (interpSz := 24))) (some (.dynamic "the program interpreter is not /lib/ld-musl-x86_64.so.1"))
  trivial

def muslVersionMsg : String :=
  "a version table or count (DT_VERSYM, DT_VERNEED, DT_VERNEEDNUM, DT_VERDEF or DT_VERDEFNUM, or a version section) under musl's loader, which ignores version names"

/-- musl's lookup ignores version names, so under its loader any version
table is refused, by its tag, by its count alone (`DT_VERNEEDNUM` or
`DT_VERDEFNUM` without its table, of count 1 or 0) or by its section
alone (a completeness restriction, docs/COMPLETENESS.md). -/
theorem dyn_musl_versions : True := by
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffff0, 0x400128)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffffe, 0x400128), (0x6fffffff, 1)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffffc, 0x400128), (0x6ffffffd, 1)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (sections := dynSections ++ [dsec 10 ".gnu.version" 0x6fffffff 2 0x400200 6]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (sections := dynSections ++ [dsec 10 ".gnu.version_r" 0x6ffffffe 2 0x400200 16]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (sections := dynSections ++ [dsec 10 ".gnu.version_d" 0x6ffffffd 2 0x400200 16]))) (some (.dynamic muslVersionMsg))
  -- Unallocated version sections too.
  run_tac expectEq (dynErrL .musl (dynMusl (sections := dynSections ++ [dsec 10 ".gnu.version" 0x6fffffff 0 0 6]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (sections := dynSections ++ [dsec 10 ".gnu.version_r" 0x6ffffffe 0 0 16]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (sections := dynSections ++ [dsec 10 ".gnu.version_d" 0x6ffffffd 0 0 16]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6fffffff, 1)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6fffffff, 0)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffffd, 1)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffffd, 0)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffffe, 0x400128)]))) (some (.dynamic muslVersionMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk ++ [(0x6ffffffc, 0x400128)]))) (some (.dynamic muslVersionMsg))
  trivial

/-- Under musl's loader a file needs a lookup table (`DT_GNU_HASH` or
`DT_HASH`): `dynMusl` without both is refused, with either one it
passes. -/
theorem dyn_musl_hash : True := by
  run_tac expectEq (dynErrL .musl { dynMusl with dynamic := dynMusl.dynamic.filter fun (t, _) => t != 4 && t != 0x6ffffef5 }) (some (.dynamic "no DT_GNU_HASH or DT_HASH table under musl's loader, whose lookup reads one unconditionally"))
  run_tac expectEq (dynErrL .musl { dynMusl with dynamic := dynMusl.dynamic.filter fun (t, _) => t != 4 }) none
  run_tac expectEq (dynErrL .musl { dynMusl with dynamic := dynMusl.dynamic.filter fun (t, _) => t != 0x6ffffef5 }) none
  run_tac expectEq (dynErrL .glibc (dynF)) none
  trivial

/-- Under musl's loader an `R_X86_64_COPY` is refused (the musl profile
has none: its provider is not checked, I14); glibc's lane accepts
`dynF`'s. -/
theorem dyn_musl_copy : True := by
  run_tac expectEq (dynErrL .musl (dynMusl (dynRel := copy5))) (some (.dynamic "R_X86_64_COPY under musl's loader (the musl profile refuses copy relocations: the provider musl copies from is not checked, I14)"))
  run_tac expectEq (dynErrL .glibc (dynF)) none
  trivial

/-- Under musl's loader the profile still requires `-z now`, and says so
as the profile's rule (musl's loader binds every relocation at startup);
glibc's message is unchanged. -/
theorem dyn_lazy_musl : True := by
  run_tac expectEq (dynErrL .musl (dynMusl (tags := dynTagsOk.filter (·.1 != 30)))) (some (.dynamic "no -z now (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW): the checker's profile requires it, though musl's loader binds every relocation at startup"))
  run_tac expectEq (dynErrL .glibc (dynF (tags := dynTagsOk.filter (·.1 != 30)))) (some (.dynamic "lazy binding: link with -z now (DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW)"))
  trivial

/-- Under musl's loader, the interpreter's name in the file is
`Loader.musl.interp` but `PT_INTERP`'s `p_vaddr` maps other bytes (the
PLT's, at `0x400040`): the second comparison refuses it. -/
theorem dyn_interp_mapped_musl : True := by
  run_tac expectEq (dynErrL .musl { dynMusl with segments := dynMusl.segments.map fun g => if g.type == Elf.PT_INTERP then { g with vaddr := 0x400040 } else g }) (some (.dynamic "PT_INTERP: the interpreter's name is not mapped from the file, readable, at p_vaddr"))
  trivial

def lkMismatch (nm : String) : Option Elf.Error :=
  some (.dynamic s!"{nm} is not the address of the file's one allocated table of its type")

/-- **The tables the loader reads by tag are the reader's** (PR 21's
seventh review): the four tables pass; each tag naming another address
than its section (or a second section of its type, or none) is refused,
as is a table not loaded from its contents. -/
theorem dyn_lookup_tags : True := by
  run_tac expectEq (lkF.bytes.size) 0x278
  run_tac expectEq (dynErr lkF) none
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6ffffef5 then (t, v + 8) else (t, v)))) (lkMismatch "DT_GNU_HASH")
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 4 then (t, 0x400228) else (t, v)))) (lkMismatch "DT_HASH")
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6ffffff0 then (t, v + 2) else (t, v)))) (lkMismatch "DT_VERSYM")
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6ffffffe then (t, v + 16) else (t, v)))) (lkMismatch "DT_VERNEED")
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags ++ [(0x6ffffffc, 0x400258), (0x6ffffffd, 1)]))) (lkMismatch "DT_VERDEF")
  run_tac expectEq (dynErr (lkF (sections := dynSections ++ lkSections ++ [dsec 14 ".hash2" 5 2 0x400160 24]))) (lkMismatch "DT_HASH")
  run_tac expectEq (dynErr (lkF (sections := dynSections ++ (lkSections.map fun s => if s.index == 11 then { s with offset := s.offset + 4 } else s)))) (some (.dynamic "the table DT_GNU_HASH names is not loaded from its file contents"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags ++ [(4, 0x400210)]))) (some (.dynamic "dynamic tag 0x4 more than once"))
  trivial

/-- **The tables are what the loader walks** (`File.lookupTableErrors`):
a hash table whose `nchain` is not the symbol count, or whose chain
names no symbol; a GNU hash bucket past the chain, or a chain whose
last word continues it; a version index no table defines, a `DT_VERSYM`
of the wrong size or without `DT_VERNEED`; a version-needed chain
longer, or shorter, than `DT_VERNEEDNUM`, or an auxiliary chain longer
than `vn_cnt`; a name outside the string table; a `DT_VERNEEDNUM`
without `DT_VERNEED`. -/
theorem dyn_lookup_walk : True := by
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (hash := [1, 2, 1, 0, 2, 0])))) (some (.dynamic "DT_HASH: the header's counts are not the table's buckets and its dynamic symbols' chain"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (hash := [1, 3, 1, 0, 3, 0])))) (some (.dynamic "DT_HASH: entry 2 is no dynamic symbol"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (gbucket := 3)))) (some (.dynamic "DT_GNU_HASH: bucket 0 is no hashed symbol"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (gbucket := 0)))) none
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (glast := 2)))) (some (.dynamic "DT_GNU_HASH: the last chain word does not end a chain"))
  -- the Bloom shift below 32 (glibc shifts a 32-bit hash; #169's fifth review)
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (gshift := 31)))) none
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (gshift := 32)))) (some (.dynamic "DT_GNU_HASH: the header is not the table's filter, buckets and chain"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (versym := [0, 3, 1])))) (some (.dynamic "DT_VERSYM: symbol 1's version index is not defined"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (versym := [0, 0x8002, 1])))) none
  -- an index no entry defines, though below the largest defined, is
  -- refused (#169's fifth review: glibc looks its symbol up unversioned);
  -- the defined one passes; so does a zero version hash not
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (vnaOther := 3)))) (some (.dynamic "DT_VERSYM: symbol 1's version index is not defined"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (vnaOther := 3) (versym := [0, 3, 1])))) none
  -- A zero version hash is a name's true hash (#169's fourteenth review).
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (vnaHash := 0)))) none
  run_tac expectEq (lkF (bytes := lkBytes (vnaHash := 0))).zeroHashVersions.toList [2]
  run_tac expectEq (dynErr (lkF (sections := dynSections ++ (lkSections.map fun s => if s.index == 12 then { s with size := 4 } else s)))) (some (.dynamic "DT_VERSYM: the table is not one entry per dynamic symbol"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.filter (·.1 < 0x6ffffffe)))) (some (.dynamic "DT_VERSYM without DT_VERNEED or DT_VERDEF"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (vnNext := 16)))) (some (.dynamic "DT_VERNEED: the chain of entries is not DT_VERNEEDNUM long"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6fffffff then (t, 2) else (t, v)))) (some (.dynamic "DT_VERNEED: the chain of entries is not DT_VERNEEDNUM long"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (vnaNext := 16)))) (some (.dynamic "DT_VERNEED: entry 0's auxiliary chain is not its count long"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (vnFile := 20)))) (some (.dynamic "DT_VERNEED: a name that is no string of the dynamic string table"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.filter (·.1 != 0x6fffffff)))) (some (.dynamic "DT_VERNEED without DT_VERNEEDNUM"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ [(0x6ffffffd, 1)]))) (some (.dynamic "DT_VERDEFNUM without DT_VERDEF"))
  trivial

/-- The ranges the lookup tags name, and the program-header table, are
the loader's metadata (`File.loaderMeta`): a relocation into a writable
`.gnu.hash` is refused, and the tag-derived ranges are listed. -/
theorem dyn_lookup_meta : True := by
  run_tac expectEq (dynErr (lkF (dynRel := { copy5 with type := 6, offset := 0x400228 }) (sections := dynSections ++ (lkSections.map fun s => if s.index == 11 then { s with flags := 3 } else s)))) (some (.dynReloc 8 0 "its field at 0x400228 meets the dynamic loader's metadata"))
  run_tac expectEq ((lkF).loaderMeta.drop 14) [(0x400210, 0x400228), (0x400228, 0x40024c), (0x400250, 0x400256), (0x400258, 0x400278), (0x400000, 0x4000a8)]
  trivial

/-- A `PT_PHDR` at `vaddr` of `sz` bytes, from file offset 0. -/
def phdrSeg (vaddr : Nat) (sz : Nat := 0xa8) : Elf.Segment :=
  { index := 3, type := Elf.PT_PHDR, flags := 4, offset := 0, vaddr, filesz := sz, memsz := sz, align := 8 }

/-- **The program headers are mapped** (PR 21's seventh review): the
loader reads them at `AT_PHDR`, so the first loadable segment must map
the whole table from the file; a `PT_PHDR` must be the table there. -/
theorem dyn_phdr_mapped : True := by
  run_tac expectEq (dynErr { dynF with header := { dynF.header with phoff := 0x200 } }) (some (.dynamic "the first loadable segment does not map the program-header table from the file"))
  run_tac expectEq (dynErr { dynF with segments := dynF.segments.map fun g => if g.type == Elf.PT_LOAD then { g with flags := 2 } else g }) (some (.dynamic "the first loadable segment does not map the program-header table from the file"))
  run_tac expectEq (dynErr { dynF with segments := dynF.segments ++ [phdrSeg 0x400000] }) none
  run_tac expectEq (dynErr { dynF with segments := dynF.segments ++ [phdrSeg 0x400040] }) (some (.dynamic "PT_PHDR is not the program-header table where the first loadable segment maps it"))
  run_tac expectEq (dynErr { dynF with segments := dynF.segments ++ [phdrSeg 0x400000 0x70] }) (some (.dynamic "PT_PHDR is not the program-header table where the first loadable segment maps it"))
  trivial

/-- An empty writable loadable segment at `0x406800`. -/
def emptySeg : Elf.Segment := seg 3 0x406800 0

/-- An empty loadable segment (`p_memsz = 0`) maps nothing, so it does
not cover a page of `PT_GNU_RELRO` (PR 21's seventh review), though its
unaligned address would round out to one. -/
theorem dyn_relro_empty : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (loads := [seg 2 0x405000 0x1000, emptySeg])) [.relroUnmapped 0x405000 0x407000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405000 (relroSz := 0x2000) (loads := [seg 2 0x405000 0x1000, { emptySeg with memsz := 1 }])) []
  trivial

/-! ### PR 21's eighth review -/

/-- `dynF`'s bytes with its dynamic string table (`0x400128`, 20 bytes)
all `'a'` but byte `nul`. -/
def strBytes (nul : Nat) : ByteArray :=
  ⟨(dynBytes).toList.toArray.mapIdx fun i b =>
    if 0x128 ≤ i && i < 0x13c then (if i == 0x128 + nul then 0 else 0x61) else b⟩

/-- `dynTagsOk` with its `DT_NEEDED` at offset `v`. -/
def neededAt (v : Nat) : List (Nat × Nat) := dynTagsOk.filter (·.1 != 1) ++ [(1, v)]

/-- **The dependency and search-path names are strings of the dynamic
string table**: `DT_NEEDED` at the table's last byte (a NUL) passes, past
its end it is refused; with the table's only NUL at offset 5, `DT_NEEDED`
at 1 passes and at 6 runs past the table (not NUL-terminated); a
`DT_RPATH` or `DT_RUNPATH` past the table is refused, inside it passes. -/
theorem dyn_name_offsets : True := by
  run_tac expectEq (dynErr (dynF (tags := neededAt 19))) none
  run_tac expectEq (dynErr (dynF (tags := neededAt 20))) (some (.dynamic "dynamic tag 0x1: an offset that names no string of the dynamic string table"))
  run_tac expectEq (dynErr (dynF (bytes := strBytes 5) (tags := neededAt 1))) none
  run_tac expectEq (dynErr (dynF (bytes := strBytes 5) (tags := neededAt 6))) (some (.dynamic "dynamic tag 0x1: an offset that names no string of the dynamic string table"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(15, 3)]))) none
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(15, 0x1000)]))) (some (.dynamic "dynamic tag 0xf: an offset that names no string of the dynamic string table"))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(29, 0)]))) none
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(29, 20)]))) (some (.dynamic "dynamic tag 0x1d: an offset that names no string of the dynamic string table"))
  trivial

/-- **An oversized version count is refused before it is walked**: a
`DT_VERNEEDNUM` of 32 (the table's size) is walked, 33 is larger than
the table, and so are `2 ^ 40` and a `DT_VERDEFNUM` of `2 ^ 48`: these
would exhaust memory or time if the reader built the list of entries
first (the small counts come first, so that a reader without the bound
fails there, not by exhausting memory). -/
theorem dyn_version_count : True := by
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6fffffff then (t, 32) else (t, v)))) (some (.dynamic "DT_VERNEED: the chain of entries is not DT_VERNEEDNUM long"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6fffffff then (t, 33) else (t, v)))) (some (.dynamic "DT_VERNEEDNUM is larger than the table"))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.map fun (t, v) => if t == 0x6fffffff then (t, 2 ^ 40) else (t, v)))) (some (.dynamic "DT_VERNEEDNUM is larger than the table"))
  run_tac (expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.filter (·.1 < 0x6ffffff0) ++ [(0x6ffffffc, 0x400258), (0x6ffffffd, 2 ^ 48)])
    (sections := dynSections ++ (lkSections.filter (·.index < 12)) ++ [dsec 13 ".gnu.version_d" 0x6ffffffd 2 0x400258 32 5 1 0])))
    (some (.dynamic "DT_VERDEFNUM is larger than the table")))
  trivial

/-- `dynF` with `DT_DEBUG` and its loadable segment read-only. -/
def debugRo : Elf.File :=
  { dynF (tags := dynTagsOk ++ [(21, 0)]) with
    segments := (dynF).segments.map fun (g : Elf.Segment) => if g.type == Elf.PT_LOAD then { g with flags := 4 } else g }

/-- **`DT_DEBUG` needs a writable dynamic section**: the loader writes
the debugger's pointer there. `dynF`'s dynamic section is in its
writable loadable segment and passes with `DT_DEBUG`; in a read-only
one it is refused with `DT_DEBUG`, and passes without. -/
theorem dyn_debug_writable : True := by
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(21, 0)]))) none
  run_tac expectEq (dynErr debugRo) (some (.dynamic "DT_DEBUG: the dynamic section is not in a writable loadable segment"))
  run_tac expectEq (dynErr { debugRo with dynamic := dynTagsOk }) none
  trivial

/-- A GNU hash table at `0x400210` with `bloom` Bloom words (one
bucket, `labs` and `environ` hashed), and its section. -/
def ghBytes (bloom : Nat) : List UInt8 :=
  pad (le 4 1 ++ le 4 1 ++ le 4 bloom ++ le 4 6 ++ (List.range bloom).flatMap (fun _ => le 8 0xff) ++
    le 4 1 ++ le 4 2 ++ le 4 3) 0x68

def ghF (bloom : Nat) : Elf.File :=
  lkF (bytes := ghBytes bloom) (tags := dynTagsOk ++ [(0x6ffffef5, 0x400210)])
    (sections := dynSections ++ [dsec 11 ".gnu.hash" 0x6ffffff6 2 0x400210 (28 + 8 * bloom) 4 0 0])

/-- **The GNU hash Bloom word count is a power of two** (glibc's
`_dl_setup_hash` asserts it): 1, 2 and 4 words pass, 3 and 6 are
refused. -/
theorem dyn_gnu_bloom : True := by
  run_tac expectEq (([1, 2, 4, 3, 6] : List Nat).map fun n => dynErr (ghF n)) ([none, none, none, some (.dynamic "DT_GNU_HASH: the Bloom filter's word count is not a power of two"),
      some (.dynamic "DT_GNU_HASH: the Bloom filter's word count is not a power of two")])
  trivial

/-- `ghF` whose header claims `bloom` Bloom words over a table (and its
loadable segment) of that size, the words past the file's bytes read as
0: no chain words, one empty bucket. -/
def ghClaim (bloom : Nat) : Elf.File :=
  let f := ghF 1
  let size := 16 + 8 * bloom + 4
  { f with
    bytes := ⟨((pad (dynBytes).toList 0x210) ++ le 4 1 ++ le 4 0 ++ le 4 bloom ++ le 4 6).toArray⟩
    sections := f.sections.map fun t => if t.name == ".gnu.hash" then { t with size } else t
    segments := f.segments.map fun g => if g.type == Elf.PT_LOAD then { g with filesz := 0x210 + size, memsz := 0x210 + size } else g }

/-- **Not `2^31` Bloom words or more** (#169's nineteenth review):
glibc's `2 * bitmask_nwords`, in 32-bit arithmetic, wraps to 0 there.
`2^30` words pass the count rules; `2^31`, a power of two, is refused. -/
theorem dyn_gnu_bloom_wrap : True := by
  run_tac expectEq (dynErr (ghClaim (2 ^ 30))) none
  run_tac (expectEq (dynErr (ghClaim (2 ^ 31)))
    (some (.dynamic "DT_GNU_HASH: the Bloom filter's word count is 2^31 or more (glibc's 32-bit word arithmetic wraps)")))
  trivial

/-- The linking fixture with one of our `.data` pieces at
`[0x405ff0, 0x406010)`, across the page boundary `0x406000`. -/
def straddleL : Link.Linked :=
  { LinkTests.fixtureL with
    pieces := LinkTests.fixtureL.pieces ++ [{ foreign := false, kind := .data, base := 0x405ff0, dirs := [Link.blank 0x20] }] }

/-- **An empty RELRO range collides with nothing** (PR 21's eighth
review): `[0x406008, 0x406018)` rounds down to the empty
`[0x406000, 0x406000)`, whose endpoint is inside our piece at
`0x405ff0`; glibc calls no `mprotect`, so it passes. A range
`[0x405ff8, 0x406ff8)`, rounded to the page `0x405000` that holds the
piece's start, is refused. -/
theorem dyn_relro_empty_range : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x407000, sym := 1 } far 0x406008 (L := straddleL)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x407000, sym := 1 } far 0x405ff8 (relroSz := 0x1000) (L := straddleL)) [.relro 0x405000 0x406000]
  trivial

/-- `dynF` with a `PT_GNU_RELRO` over `[0x400000, 0x400000 + sz)`. -/
def relroF (sz : Nat) : Elf.File :=
  { dynF with segments := (dynF).segments ++
      [{ index := 3, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0, vaddr := 0x400000, filesz := sz, memsz := sz, align := 1 }] }

/-- **The loader's view checks RELRO's pages** (`--loader-only`; PR 21's
eighth review): `dynF`'s one loadable segment maps the page `0x400000`;
a RELRO range over it passes, one reaching the unmapped page `0x401000`
is refused, by `loaderFileProblems` as by `dynamicProblems`. -/
theorem loader_relro_unmapped : True := by
  run_tac expectEq (ImageCheck.loaderFileProblems (relroF 0x1000) { sections := [], symbols := [] } none) []
  run_tac expectEq (ImageCheck.loaderFileProblems (relroF 0x2000) { sections := [], symbols := [] } none) [.relroUnmapped 0x400000 0x402000]
  run_tac expectEq (ImageCheck.relroMapProblems (relroF 0x2000)) [.relroUnmapped 0x400000 0x402000]
  trivial

/-- `relroF 0x1000` with a second, last `PT_GNU_RELRO` of size 0 (glibc
records it as the last header and protects nothing), which gives an empty range and still
counts. -/
def relroTwoF : Elf.File :=
  { relroF 0x1000 with
    header := { (relroF 0x1000).header with phnum := 5 }
    segments := (relroF 0x1000).segments ++
      [{ index := 4, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0, vaddr := 0x400100, filesz := 0, memsz := 0, align := 1 }] }

/-- `f` without a `PT_INTERP` or `PT_DYNAMIC` header and without an
`SHT_DYNAMIC` or `SHT_DYNSYM` section, so that `Elf.File.isDynamic` is
false. -/
def staticOf (f : Elf.File) : Elf.File :=
  let segs := f.segments.filter fun g => g.type != Elf.PT_INTERP && g.type != Elf.PT_DYNAMIC
  { f with header := { f.header with phnum := segs.length }, segments := segs,
           sections := f.sections.filter fun s => s.type != Elf.SHT_DYNAMIC && s.type != Elf.SHT_DYNSYM }

/-- `relroTwoF` made static (`staticOf`), an `ET_EXEC` file: by the
trusted premise on static startup its two headers are inert (the parsed
static case is tests/link-image.sh's `get-relro2`). -/
def relroTwoStaticF : Elf.File := staticOf relroTwoF

/-- `relroTwoF` of ELF type `ET_DYN`: a PIE (with its `PT_INTERP`), or,
without it, a shared object (`relroRanges`; the helpers only, on a
constructed file). -/
def relroTwoDynF (interp : Bool) : Elf.File :=
  let segs := if interp then relroTwoF.segments else relroTwoF.segments.filter (·.type != Elf.PT_INTERP)
  { relroTwoF with header := { relroTwoF.header with type := Elf.ET_DYN, phnum := segs.length }, segments := segs }

/-- `relroF 0x1000` with a writable loadable segment mapping the page
`0x406000`, away from `LinkTests.fixtureL`'s pieces, and a second
`PT_GNU_RELRO` header protecting that whole page (without the first
header when `first` is false): two distinct, nonempty, mapped, eligible
ranges. -/
def relroDistinctF (first : Bool := true) : Elf.File :=
  let base := if first then (relroF 0x1000).segments else (relroF 0x1000).segments.filter (·.type != Elf.PT_GNU_RELRO)
  let segs := base ++
    [{ index := 4, type := Elf.PT_LOAD, flags := 6, offset := 0x1000, vaddr := 0x406000, filesz := 0x1000, memsz := 0x1000, align := 0x1000 },
      { index := 5, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0x1000, vaddr := 0x406000, filesz := 0x1000, memsz := 0x1000, align := 1 }]
  { relroF 0x1000 with header := { (relroF 0x1000).header with phnum := segs.length }, segments := segs }

/-- `relroTwoF` without its `PT_GNU_RELRO` headers: a dynamically linked
file with none. -/
def relroNoneF : Elf.File :=
  let segs := relroTwoF.segments.filter (·.type != Elf.PT_GNU_RELRO)
  { relroTwoF with header := { relroTwoF.header with phnum := segs.length }, segments := segs }

/-- **At most one `PT_GNU_RELRO` header** (`ImageCheck.relroCountProblems`;
docs/design/CODE-MODELS.md, D5): glibc keeps only the last one, so a file
with two is refused, by the loader's view as by `dynamicProblems`, and
one with none passes (`-z norelro`: a header is optional). A static
file's headers are inert by the trusted premise on static startup (no
dynamic loader applies them, and the startup is assumed to apply none),
so two there pass. A PIE's two are refused, and, for the helpers, a
shared object's; the parsed files are tests/link-image.sh's
`dyndemo-relro2`, `dyn-pie-relro2` and `get-relro2`. -/
theorem relro_multiple : True := by
  run_tac expectEq (ImageCheck.relroCountProblems (relroF 0x1000)) []
  run_tac expectEq (ImageCheck.relroCountProblems relroTwoF) [.relroMultiple 2]
  run_tac expectEq (ImageCheck.relroMapProblems relroTwoF) [.relroMultiple 2]
  run_tac expectEq (ImageCheck.loaderFileProblems relroTwoF { sections := [], symbols := [] } none) [.relroMultiple 2]
  run_tac expectEq ((ImageCheck.dynamicProblems relroTwoF LinkTests.fixtureL).contains (.relroMultiple 2)) true
  run_tac expectEq ((ImageCheck.dynamicProblems (relroF 0x1000) LinkTests.fixtureL).any (match · with | .relroMultiple _ => true | _ => false)) false
  run_tac expectEq (Elf.File.isDynamic relroTwoStaticF) false
  run_tac expectEq (ImageCheck.relroCountProblems relroTwoStaticF) []
  run_tac expectEq (ImageCheck.relroCountProblems (relroTwoDynF true)) [.relroMultiple 2]
  run_tac expectEq (ImageCheck.relroCountProblems (relroTwoDynF false)) [.relroMultiple 2]
  run_tac expectEq ((ImageCheck.dynamicProblems relroTwoStaticF LinkTests.fixtureL).any (match · with | .relroMultiple _ => true | _ => false)) false
  run_tac expectEq (ImageCheck.loaderFileProblems relroTwoStaticF { sections := [], symbols := [] } none) []
  run_tac expectEq ((ImageCheck.dynamicProblems (relroTwoDynF true) LinkTests.fixtureL).contains (.relroMultiple 2)) true
  -- Two distinct nonempty ranges, both mapped and eligible: each alone
  -- passes both paths, and the pair is refused on both for its count
  -- alone.
  run_tac expectEq (ImageCheck.relroRanges (relroDistinctF)) [(0x400000, 0x401000), (0x406000, 0x407000)]
  run_tac expectEq (ImageCheck.dynamicProblems (relroF 0x1000) LinkTests.fixtureL) []
  run_tac expectEq (ImageCheck.dynamicProblems (relroDistinctF (first := false)) LinkTests.fixtureL) []
  run_tac expectEq (ImageCheck.loaderFileProblems (relroDistinctF (first := false)) { sections := [], symbols := [] } none) []
  run_tac expectEq (ImageCheck.loaderFileProblems (relroDistinctF) { sections := [], symbols := [] } none) [.relroMultiple 2]
  run_tac expectEq (ImageCheck.dynamicProblems (relroDistinctF) LinkTests.fixtureL) [.relroMultiple 2]
  run_tac expectEq (ImageCheck.relroCountProblems relroNoneF) []
  run_tac expectEq (ImageCheck.loaderFileProblems relroNoneF { sections := [], symbols := [] } none) []
  run_tac expectEq ((ImageCheck.dynamicProblems relroNoneF LinkTests.fixtureL).any (match · with | .relroMultiple _ => true | _ => false)) false
  trivial

/-- `relroF 0x1000` of ELF type `type`, without its `PT_INTERP`: for
`ET_DYN`, a constructed shared object (its dynamic metadata kept). -/
def relroNoInterpF (type : Nat) : Elf.File :=
  { relroF 0x1000 with
    header := { (relroF 0x1000).header with type }
    segments := (relroF 0x1000).segments.filter (·.type != Elf.PT_INTERP) }

/-- **A shared object's RELRO applies** (`ImageCheck.relroRanges`, the
helper's classification; the reader reads such a file by the rules of
PIC PR 4a, `shared_reader`):
`ld.so` protects an `ET_DYN` file's `PT_GNU_RELRO` though it has no
`PT_INTERP`; in a supported static `ET_EXEC`, by the trusted premise
on static startup nothing protects it. -/
theorem relro_shared_object : True := by
  run_tac expectEq (ImageCheck.relroRanges (relroNoInterpF Elf.ET_DYN)) [(0x400000, 0x401000)]
  run_tac expectEq (Elf.File.isDynamic (staticOf (relroF 0x1000))) false
  run_tac expectEq (ImageCheck.relroRanges (staticOf (relroF 0x1000))) []
  run_tac expectEq (ImageCheck.relroRanges (relroF 0x1000)) [(0x400000, 0x401000)]
  trivial

/-! ### PR 21's ninth review -/

def layoutMsg : String :=
  "DT_RELA and DT_JMPREL: a layout the loader may merge or skip (a table empty at the end of or inside the other, or the tables overlapping, DT_JMPREL as DT_RELA's tail included)"

/-- `dynF` with `DT_RELA`/`DT_RELASZ` or `DT_JMPREL`/`DT_PLTRELSZ`
replaced. -/
def relaTags (t a sz : Nat) : List (Nat × Nat) :=
  dynTagsOk.map fun (u, v) => if u == t then (u, a) else if u == (if t == 7 then 8 else 2) then (u, sz) else (u, v)

/-- **The relocation ranges are applied as they are** (PR 21's ninth
review): glibc takes `DT_PLTRELSZ` off `DT_RELASZ` when the ranges end
together, so an empty `DT_RELA` at the end of `.rela.plt`
(`[0x400140, 0x400158)`) would make the PLT's relocations an empty range;
it is refused, as is an empty `DT_RELA` inside it, or an empty
`DT_JMPREL` at the end of `.rela.dyn` (`[0x400160, 0x400178)`). The
decision (`relaLayoutOk`) accepts disjoint nonempty ranges (adjacent in
either order) and an empty range at the other's start or outside it; it
refuses overlaps, `DT_JMPREL` as `DT_RELA`'s tail included (PR 21's
tenth review; `dyn_rela_tail`). -/
theorem dyn_rela_layout : True := by
  run_tac expectEq (dynErr (dynF (tags := relaTags 7 0x400158 0))) (some (.dynamic layoutMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tags := relaTags 7 0x400158 0))) (some (.dynamic "DT_RELA and DT_JMPREL: a layout the checker's profile refuses (a table empty at the end of or inside the other, or the tables overlapping, DT_JMPREL as DT_RELA's tail included; glibc's loader may merge or skip such tables, musl's applies the two ranges apart)"))
  run_tac expectEq (dynErr (dynF (tags := relaTags 7 0x400148 0))) (some (.dynamic layoutMsg))
  run_tac expectEq (dynErr (dynF (tags := relaTags 23 0x400178 0))) (some (.dynamic layoutMsg))
  run_tac expectEq ([(0x158, 0, 0x140, 24), (0x148, 0, 0x140, 24), (0x160, 24, 0x178, 0), (0x160, 24, 0x168, 0),
      (0x140, 48, 0x148, 24), (0x140, 24, 0x148, 24), (0x148, 24, 0x140, 24), (0x140, 48, 0x158, 24)].map fun (r, rs, j, js) =>
      Elf.File.relaLayoutOk r rs j js) [false, false, false, false, false, false, false, false]
  run_tac expectEq ([(0x160, 24, 0x140, 24), (0x158, 24, 0x140, 24), (0x140, 24, 0x158, 24),
      (0x140, 0, 0x140, 24), (0x160, 24, 0x160, 0), (0x100, 0, 0x140, 24), (0x160, 24, 0x200, 0)].map fun (r, rs, j, js) =>
      Elf.File.relaLayoutOk r rs j js) [true, true, true, true, true, true, true]
  trivial

def pltTagsMsg : String := "DT_PLTREL, DT_JMPREL and DT_PLTRELSZ: all three or none"

/-- **The PLT's tags come together** (PR 21's ninth review): glibc enters
the PLT's relocations on `DT_PLTREL` and reads `DT_JMPREL` and
`DT_PLTRELSZ`. `DT_PLTREL` alone, or `DT_JMPREL` and `DT_PLTRELSZ`
without it, is refused. -/
theorem dyn_pltrel_tags : True := by
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter fun (t, _) => t != 23 && t != 2))) (some (.dynamic pltTagsMsg))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter fun (t, _) => t != 20))) (some (.dynamic pltTagsMsg))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk.filter fun (t, _) => t != 2))) (some (.dynamic pltTagsMsg))
  trivial

/-- `dynF` with `PT_INTERP`'s `p_vaddr` at `v`. -/
def interpAt (v : Nat) : Elf.File :=
  { dynF with segments := dynF.segments.map fun g => if g.type == Elf.PT_INTERP then { g with vaddr := v } else g }

/-- A loadable segment at `0x600000` mapping the interpreter's name from
the file, but not readable (`PF_W` alone). -/
def unreadable : Elf.Segment :=
  { index := 3, type := Elf.PT_LOAD, flags := 2, offset := 0, vaddr := 0x600000, filesz := 0x40, memsz := 0x40, align := 0x1000 }

/-- **The interpreter's name is mapped at `p_vaddr`** (PR 21's ninth
review): glibc records that address as the name. `dynF`'s `PT_INTERP`
at `0x400000` is in its readable loadable segment, with the name's
bytes; at `0x500000` (unmapped) or `0x400040` (other bytes) it is
refused, as at `0x600000` in a segment that maps the name but is not
readable. -/
theorem dyn_interp_mapped : True := by
  run_tac expectEq (dynErr (interpAt 0x400000)) none
  run_tac expectEq (dynErr (interpAt 0x500000)) (some (.dynamic "PT_INTERP: the interpreter's name is not mapped from the file, readable, at p_vaddr"))
  run_tac expectEq (dynErr (interpAt 0x400040)) (some (.dynamic "PT_INTERP: the interpreter's name is not mapped from the file, readable, at p_vaddr"))
  -- (The program headers at file offset 0x100, so that `unreadable`'s
  -- file range does not contain `e_phoff`; PR 21's tenth review.)
  run_tac (expectEq (dynErr { interpAt 0x600000 with
      header := { dynF.header with phoff := 0x100 }
      segments := (interpAt 0x600000).segments ++ [unreadable] })
    (some (.dynamic "PT_INTERP: the interpreter's name is not mapped from the file, readable, at p_vaddr")))
  trivial

/-- **The SysV hash chains end** (PR 21's ninth review): glibc follows a
bucket's chain until index 0, so a cycle it reaches (`labs` → `environ`
→ `labs`, or `labs` → `labs`) is refused; a cycle no bucket reaches
(the bucket empty) is not walked, and passes. -/
theorem dyn_hash_chains : True := by
  run_tac expectEq (dynErr (lkF)) none
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (hash := [1, 3, 1, 0, 2, 1])))) (some (.dynamic "DT_HASH: the chain from bucket 0 does not end at index 0"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (hash := [1, 3, 1, 0, 1, 0])))) (some (.dynamic "DT_HASH: the chain from bucket 0 does not end at index 0"))
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (hash := [1, 3, 2, 0, 0, 0])))) none
  run_tac expectEq (dynErr (lkF (bytes := lkBytes (hash := [1, 3, 0, 0, 2, 1])))) none
  trivial

/-- `relroF sz` with its loadable segment executable (`R E`, holding the
entry point `0x400050`). -/
def relroExecF (sz : Nat) : Elf.File :=
  { relroF sz with segments := (relroF sz).segments.map fun g => if g.type == Elf.PT_LOAD then { g with flags := 5 } else g }

/-- **RELRO over the entry point, in the loader's view** (PR 21's ninth
review): glibc's `mprotect(PROT_READ)` would take execute permission from
the page of `_start`. `--loader-only` refuses it with the test
`dynamicProblems` applies (`relroMeetsExec`); a range rounded to nothing
(`[0x400000, 0x400800)`) protects nothing and passes, as does RELRO over
the non-executable segment. -/
theorem loader_relro_exec : True := by
  run_tac expectEq (ImageCheck.loaderFileProblems (relroExecF 0x1000) { sections := [], symbols := [] } none) [.relro 0x400000 0x401000]
  run_tac expectEq (ImageCheck.relroExecProblems (relroExecF 0x1000)) [.relro 0x400000 0x401000]
  run_tac expectEq (ImageCheck.loaderFileProblems (relroExecF 0x800) { sections := [], symbols := [] } none) []
  run_tac expectEq (ImageCheck.loaderFileProblems (relroF 0x1000) { sections := [], symbols := [] } none) []
  trivial


/-! ### PR 21's tenth review -/

/-- `dynF` with a second loadable segment, `filesz` bytes from file
offset `off` at `0x500000 + off`: away from the first in memory. -/
def twoLoadF (off filesz : Nat) (extra : List Elf.Segment := []) : Elf.File :=
  let g : Elf.Segment :=
    { index := 3, type := Elf.PT_LOAD, flags := 4, offset := off, vaddr := 0x500000 + off, filesz, memsz := filesz, align := 0x1000 }
  { dynF with
    header := { dynF.header with phnum := 4 + extra.length }
    segments := dynF.segments ++ [g] ++ extra }

/-- **`AT_PHDR` is the one mapping of `e_phoff`** (PR 21's tenth
review): Linux passes `e_phoff` in the last loadable segment whose file
range contains it, so a second segment mapping the table's bytes
elsewhere is refused (with or without a `PT_PHDR` at either address),
and `phdrAddr` is then undefined; a second segment of other file bytes
passes, and `AT_PHDR` stays the first's mapping. (A second segment
mapping only part of the table, from `e_phoff`, counts too.) -/
theorem dyn_phdr_unique : True := by
  run_tac expectEq (dynErr (twoLoadF 0 0x210)) (some (.dynamic "more than one loadable segment maps e_phoff from the file (Linux passes the last one's address as AT_PHDR)"))
  run_tac expectEq (dynErr (twoLoadF 0 0x10 [{ phdrSeg 0x400000 (56 * 5) with index := 4 }])) (some (.dynamic "more than one loadable segment maps e_phoff from the file (Linux passes the last one's address as AT_PHDR)"))
  run_tac expectEq (dynErr (twoLoadF 0 0x210 [{ phdrSeg 0x500000 (56 * 5) with index := 4 }])) (some (.dynamic "more than one loadable segment maps e_phoff from the file (Linux passes the last one's address as AT_PHDR)"))
  run_tac expectEq ((twoLoadF 0 0x210).phdrAddr) none
  run_tac expectEq (dynErr (twoLoadF 0x100 0x110)) none
  run_tac expectEq ((twoLoadF 0x100 0x110).phdrAddr) (some 0x400000)
  trivial

/-- `lkF` with a version-definition table (one entry, index `vdNdx`, 2 by
default, one auxiliary entry) in place of the version-needed one, and the
symbols' version indices `versym`. -/
def verdefF (vdHash : Nat := 0x1234) (vdFlags : Nat := 0) (vdNdx : Nat := 2) (versym : List Nat := [0, 2, 1]) : Elf.File :=
  let d := le 2 1 ++ le 2 vdFlags ++ le 2 vdNdx ++ le 2 1 ++ le 4 vdHash ++ le 4 20 ++ le 4 0 ++ le 4 0 ++ le 4 0
  lkF (bytes := pad ((lkBytes (versym := versym)).take 0x48 ++ d) 0x68)
    (sections := dynSections ++ lkSections.filter (·.index != 13) ++ [dsec 13 ".gnu.version_d" 0x6ffffffd 2 0x400258 28 5 1 0])
    (tags := dynTagsOk ++ lkTags.filter (·.1 < 0x6ffffffe) ++ [(0x6ffffffc, 0x400258), (0x6ffffffd, 1)])

/-- **`DT_VERSYM` with a version table, and only then** (PR 21's tenth
review): glibc's `_dl_check_map_versions` reads `DT_VERSYM` once
`DT_VERNEED` or `DT_VERDEF` defines a version, so either without it is
refused (`DT_VERNEED` alone, or with a `DT_VERDEF` too); a `DT_VERSYM`
needs one of them; with none of the three the file passes. -/
theorem dyn_versym_needed : True := by
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.filter (·.1 != 0x6ffffff0)))) (some (.dynamic "DT_VERNEED or DT_VERDEF without DT_VERSYM"))
  run_tac expectEq (dynErr verdefF) none
  run_tac expectEq (dynErr (verdefF (vdHash := 0))) none
  run_tac expectEq (verdefF (vdHash := 0)).zeroHashVersions.toList [2]
  run_tac expectEq (verdefF (vdHash := 0) (vdFlags := 1)).zeroHashVersions.toList []
  run_tac expectEq verdefF.zeroHashVersions.toList []
  -- Flagged `VER_FLG_BASE`, the entry defines no index (#169's sixth review).
  run_tac expectEq (dynErr (verdefF (vdFlags := 1))) (some (.dynamic "DT_VERSYM: symbol 1's version index is not defined"))
  run_tac expectEq (dynErr (verdefF (vdFlags := 2))) none
  -- `DT_VERSYM` needs glibc's version array, which some entry's index
  -- above 0 makes it allocate, a `VER_FLG_BASE` one too (#169's seventh
  -- and eighth reviews), whatever the symbols' indices.
  run_tac expectEq (dynErr (verdefF (vdNdx := 0) (versym := [0, 1, 1]))) (some (.dynamic "DT_VERSYM, but no version entry names an index above 0 (glibc then allocates no version array, which its relocation loop indexes)"))
  run_tac expectEq (dynErr (verdefF (vdNdx := 0) (versym := [0, 0, 0]))) (some (.dynamic "DT_VERSYM, but no version entry names an index above 0 (glibc then allocates no version array, which its relocation loop indexes)"))
  run_tac expectEq (dynErr (verdefF (vdFlags := 1) (vdNdx := 1) (versym := [0, 1, 1]))) none
  -- A base entry's hash is never read: 0 is accepted (#169's tenth review).
  run_tac expectEq (dynErr (verdefF (vdHash := 0) (vdFlags := 1) (vdNdx := 1) (versym := [0, 1, 1]))) none
  run_tac expectEq (dynErr (verdefF (versym := [0, 1, 1]))) none
  run_tac (expectEq (dynErr { (verdefF) with dynamic := (verdefF).dynamic.filter (·.1 != 0x6ffffff0) })
    (some (.dynamic "DT_VERNEED or DT_VERDEF without DT_VERSYM")))
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.filter fun t => t.1 < 0x6ffffff0))) none
  run_tac expectEq (dynErr (lkF (tags := dynTagsOk ++ lkTags.filter (·.1 < 0x6ffffffe)))) (some (.dynamic "DT_VERSYM without DT_VERNEED or DT_VERDEF"))
  run_tac expectEq (dynErr lkF) none
  trivial

/-- `dynF` with `.rela.dyn` at `0x400140` and `.rela.plt` right after it,
at `0x400158`, with `DT_RELASZ` `relaSz`. -/
def tailF (relaSz : Nat) : Elf.File :=
  dynF (sections := dynSections.map (fun s => if s.index == 7 then { s with addr := 0x400158, offset := 0x158 }
      else if s.index == 8 then { s with addr := 0x400140, offset := 0x140 } else s))
    (tags := dynTagsOk.map fun (t, v) => if t == 7 then (t, 0x400140) else if t == 8 then (t, relaSz)
      else if t == 23 then (t, 0x400158) else (t, v))

/-- **`DT_JMPREL` as `DT_RELA`'s tail is refused by the reader** (PR 21's
tenth review): with `.rela.dyn` and `.rela.plt` adjacent, a `DT_RELASZ`
over both (the tail form) is refused for its layout, as GNU ld never
emits it; `DT_RELASZ` over `.rela.dyn` alone (GNU ld's form) passes. -/
theorem dyn_rela_tail : True := by
  run_tac expectEq (dynErr (tailF 24)) none
  run_tac expectEq (dynErr (tailF 48)) (some (.dynamic layoutMsg))
  trivial

/-- A `DT_HASH` table of `n` buckets and `n` chain entries, at file
offset 0: bucket `b` is `bucket b`, chain entry `i` is `chain i`. -/
def bigHash (n : Nat) (bucket chain : Nat → Nat) : Elf.File × Elf.Section :=
  let ws := [n, n] ++ (List.range n).map bucket ++ (List.range n).map chain
  ({ dynF with bytes := ⟨(ws.flatMap (le 4)).toArray⟩ }, { ImageTests.sec0 with offset := 0, size := 4 * ws.length })

def bigUnended (n : Nat) (bucket chain : Nat → Nat) : Option Nat :=
  let (f, s) := bigHash n bucket chain
  f.hashUnendedBucket s n n

/-- **The SysV hash walk on many buckets and symbols** (PR 21's tenth
review): 3000 buckets over one chain `i → i - 1 → … → 0`, reached
first from its far end (bucket 0 at 2999) or from every index; then the
same with a cycle (`1 → 2999`), found from the first bucket that reaches
it, and a cycle no bucket reaches; a self-loop (`3 → 3`) reached from
bucket 7, or from the last bucket only. The walks are linear
(`hashBuckets`: each index is passed by at most one walk that ends);
the test checks the results, not the time. -/
theorem dyn_hash_many : True := by
  run_tac expectEq (bigUnended 3000 (fun b => if b == 0 then 2999 else b) (fun i => i - 1)) none
  run_tac expectEq (bigUnended 3000 (fun b => b) (fun i => i - 1)) none
  run_tac expectEq (bigUnended 3000 (fun b => if b < 5 then 0 else b) (fun i => if i == 1 then 2999 else i - 1)) (some 5)
  run_tac expectEq (bigUnended 3000 (fun _ => 0) (fun i => if i == 1 then 2999 else i - 1)) none
  run_tac expectEq (bigUnended 3000 (fun b => if b == 7 then 3 else 0) (fun i => if i == 3 then 3 else 0)) (some 7)
  run_tac expectEq (bigUnended 3000 (fun b => if b == 2999 then 3 else 0) (fun i => if i == 3 then 3 else 0)) (some 2999)
  trivial

/-- `relroF 0x2000` with a second read-only loadable segment mapping the
page `0x401000`, and an executable loadable segment of `n` bytes at
`0x401000`, the boundary of the two. -/
def relroEmptyExecF (n : Nat) : Elf.File :=
  let f := relroF 0x2000
  let ro : Elf.Segment := { index := 4, type := Elf.PT_LOAD, flags := 4, offset := 0, vaddr := 0x401000, filesz := 0x10, memsz := 0x1000, align := 0x1000 }
  let x : Elf.Segment := { index := 5, type := Elf.PT_LOAD, flags := 5, offset := 0, vaddr := 0x401000, filesz := 0, memsz := n, align := 0x1000 }
  { f with segments := f.segments ++ [ro, x] }

/-- **An empty executable segment maps nothing** (PR 21's tenth review):
a zero-sized executable `PT_LOAD` strictly inside `PT_GNU_RELRO` loses
no execute permission to it, so `--loader-only` (and `relroMeetsExec`)
pass it, as `relroCovered` ignores empty segments; one of a byte is
refused. -/
theorem loader_relro_empty_exec : True := by
  run_tac expectEq (ImageCheck.relroExecProblems (relroEmptyExecF 0)) []
  run_tac expectEq (ImageCheck.loaderFileProblems (relroEmptyExecF 0) { sections := [], symbols := [] } none) []
  run_tac expectEq (ImageCheck.relroExecProblems (relroEmptyExecF 1)) [.relro 0x400000 0x402000]
  trivial

/-! ### PR 21's eleventh review -/

/-- `lkF` with names in `.dynstr` (`0x400128`, 20 bytes): `liba` at
offsets 1 and 6 (the same name twice) and `libx` at 11; `DT_NEEDED` entries at the offsets `needed`,
and the version requirement's `vn_file` at `vnFile`. -/
def vnF (needed : List Nat) (vnFile : Nat) : Elf.File :=
  let f := lkF (bytes := lkBytes (vnFile := vnFile))
    (tags := (dynTagsOk.filter (·.1 != 1)) ++ needed.map (1, ·) ++ lkTags)
  let strs := [0] ++ "liba".toUTF8.toList ++ [0] ++ "liba".toUTF8.toList ++ [0] ++ "$LIB".toUTF8.toList ++ [0] ++
    "$A".toUTF8.toList ++ [0]
  let b := f.bytes.toList
  { f with bytes := ⟨(b.take 0x128 ++ strs ++ b.drop (0x128 + strs.length)).toArray⟩ }

/-- **A version requirement names a dependency** (PR 21's eleventh
review): glibc's `_dl_check_map_versions` stops before `e_entry` when the
object a `DT_VERNEED` entry's `vn_file` names is not loaded. `vn_file`
naming `liba`, the one `DT_NEEDED`, passes, also at another offset of the
same name (names are compared, not offsets; PR #43's first review);
naming `$A` (a string of the table, but no dependency) or the empty
string is refused, and passes once `$A` is a `DT_NEEDED` entry too (a
literal `$`; PR #43's fourth review). A name with a dynamic string token
(`$LIB`, at offset 11) is refused even as a `DT_NEEDED` entry (PR #43's
second review: the loader knows the object by the expansion, and
compares `vn_file` unexpanded). -/
theorem dyn_verneed_file : True := by
  run_tac expectEq (dynErr (vnF [1] 1)) none
  run_tac expectEq (dynErr (vnF [1] 6)) none
  run_tac expectEq (dynErr (vnF [6] 1)) none
  run_tac expectEq (dynErr (vnF [1] 16)) (some (.dynamic "DT_VERNEED: entry 0's file is not one of the DT_NEEDED dependencies"))
  run_tac expectEq (dynErr (vnF [1] 0)) (some (.dynamic "DT_VERNEED: entry 0's file is not one of the DT_NEEDED dependencies"))
  run_tac expectEq (dynErr (vnF [1, 16] 16)) none
  run_tac expectEq (dynErr (vnF [] 1)) (some (.dynamic "DT_VERNEED: entry 0's file is not one of the DT_NEEDED dependencies"))
  run_tac expectEq (dynErr (vnF [1, 11] 11)) (some (.dynamic "DT_VERNEED: entry 0's file has a dynamic string token ($ORIGIN, $LIB, $PLATFORM), which the loader expands in DT_NEEDED but compares unexpanded in a version requirement"))
  run_tac expectEq (dynErr (vnF [11] 1)) (some (.dynamic "DT_VERNEED: entry 0's file is not one of the DT_NEEDED dependencies"))
  trivial

/-- PR #43's fourth review: the dynamic string tokens glibc expands
(`Elf.hasDst`): `$ORIGIN`, `${ORIGIN}`, `$LIB`, `${PLATFORM}`, anywhere in
the name; not `$debug`, `$ORIGINAL`, `$ORIGIN_x`, an unclosed `${ORIGIN`,
nor a lone `$`. -/
theorem dst_tokens : True := by
  run_tac expectEq (["$ORIGIN/x", "${ORIGIN}/x", "$LIB", "${PLATFORM}", "a/$ORIGIN"].map Elf.hasDst) [true, true, true, true, true]
  run_tac expectEq (["libvcc$debug.so", "$ORIGINAL", "$ORIGIN_x", "${ORIGIN", "$", "lib$"].map Elf.hasDst) [false, false, false, false, false, false]
  trivial

/-! ### Position-independent executables (milestone 6)

docs/design/CODE-MODELS.md, sections 4 and 5. The reader's PIE parts on
the hand-built dynamic file (`dynF` as an `ET_DYN` with `DF_1_PIE`), and
the check's three rules on the linking fixture (`LinkTests.fixtureL`: an
address word `msg` at `0x403000` of our `.data`, `msg` at `0x402000`). -/

/-- `DT_FLAGS_1` with `DF_1_NOW` and `DF_1_PIE`. -/
def pieTags : List (Nat × Nat) := dynTagsOk ++ [(0x6ffffffb, 0x08000001)]

/-- `dynF` as a PIE: `ET_DYN`, with the tags `tags`, and a `PT_PHDR`
first (`phdr := false`: none); its `.dynbss` has file contents unless
`nobits`, so that a bias relocation may relocate it. -/
def pieF (tags : List (Nat × Nat) := pieTags) (dynRel : Elf.Reloc := copy5) (type : Nat := 3)
    (phdr : Bool := true) (nobits : Bool := false) : Elf.File :=
  let f := dynF (tags := tags) (dynRel := dynRel)
    (sections := dynSections.map fun s => if s.name == ".dynbss" && !nobits then { s with type := 1 } else s)
  { f with header := { f.header with type, phnum := if phdr then 4 else 3 },
           segments := if phdr then phdrSeg 0x400000 224 :: f.segments else f.segments }

/-- A relative relocation of `.dynbss`. -/
def rel8 : Elf.Reloc := { offset := 0x400180, type := 8, sym := 0, addend := 0x1234 }

/-- The reader: an `ET_DYN` with `DF_1_PIE` passes; one with a program
interpreter without it is refused, as is `DF_1_PIE` in an `ET_EXEC` (a
shared object, without an interpreter, is `shared_reader`'s). A relative
relocation passes in a PIE, not with a symbol, and not in a non-PIE. -/
theorem pie_reader : True := by
  run_tac expectEq (dynErr (pieF)) none
  run_tac expectEq ((pieF).isPie) true
  run_tac expectEq (dynErr (pieF (tags := dynTagsOk ++ [(0x6ffffffb, 1)]))) (some (.dynamic "an ET_DYN file without DF_1_PIE (the marker GNU ld gives a PIE, which the reader requires; a shared library has none) is not supported"))
  run_tac expectEq (dynErr (pieF (type := 2))) (some (.dynamic "DF_1_PIE in an ET_EXEC file (GNU ld's PIE linked at a fixed address, as -Ttext-segment gives, is not supported: link it with -no-pie)"))
  -- A PIE linked at a fixed address also has a nonzero DT_RELACOUNT,
  -- which a non-PIE may not: the marker's diagnostic is the one given
  -- (#169's twentieth review); without the marker, DT_RELACOUNT's.
  run_tac (expectEq (dynErr (pieF (type := 2) (dynRel := rel8) (tags := pieTags ++ [(0x6ffffff9, 1)])))
    (some (.dynamic "DF_1_PIE in an ET_EXEC file (GNU ld's PIE linked at a fixed address, as -Ttext-segment gives, is not supported: link it with -no-pie)")))
  run_tac (expectEq (dynErr (pieF (type := 2) (dynRel := rel8) (tags := (pieTags.filter (·.1 != 0x6ffffffb)) ++ [(0x6ffffffb, 1), (0x6ffffff9, 1)])))
    (some (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)")))
  run_tac expectEq (dynErr (pieF (dynRel := rel8))) none
  run_tac expectEq ((pieF (dynRel := rel8)).biasRelocs) [(0x400180, 0x1234)]
  run_tac expectEq (dynErr (pieF (dynRel := { rel8 with sym := 2 }))) (some (.dynReloc 8 0 "R_X86_64_RELATIVE with a symbol"))
  run_tac expectEq (dynErr (pieF (dynRel := rel8) (nobits := true))) (some (.dynReloc 8 0 "a bias relocation's field at 0x400180 in a @nobits section"))
  run_tac expectEq (dynErr (pieF (nobits := true))) none
  -- An empty @nobits section within the field holds none of its bytes.
  run_tac expectEq (dynErr (let f := pieF (dynRel := rel8)
    { f with sections := f.sections ++ (f.sections.filter (·.name == ".dynbss")).map fun s =>
        { s with index := f.sections.length, name := ".empty", type := 8, addr := 0x400184, size := 0 } })) none
  run_tac expectEq (dynErr (dynF (dynRel := rel8))) (some (.dynReloc 8 0 "type 8 is not R_X86_64_64, _COPY, _GLOB_DAT or _JUMP_SLOT (or _RELATIVE in a PIE)"))
  trivial

/-! ### Shared objects (milestone 6, PIC PR 4a)

docs/design/CODE-MODELS.md, section 10: `pieF` without its program
interpreter and its `PT_PHDR`, and without `DF_1_PIE`; `rel8` (a
relative relocation) replaces the `.rela.dyn` COPY, and `plt7` stays in
`.rela.plt`, since the checker's shared-object
profile refuses `R_X86_64_COPY` (PIC PR 4b). -/

/-- `DT_FLAGS_1` with `DF_1_NOW` alone. -/
def sharedTags : List (Nat × Nat) := dynTagsOk ++ [(0x6ffffffb, 1)]

def sharedF (tags : List (Nat × Nat) := sharedTags) (type : Nat := 3) (dynRel : Elf.Reloc := rel8) : Elf.File :=
  let f := pieF (tags := tags) (phdr := false) (type := type) (dynRel := dynRel)
  let segments := f.segments.filter (·.type != Elf.PT_INTERP)
  { f with segments, header := { f.header with phnum := segments.length } }

/-- The reader: an `ET_DYN` without a program interpreter and without
`DF_1_PIE` is a shared object, read with no `PT_PHDR` first; with
`DF_1_PIE` it is a static PIE; `DT_SONAME` once, naming a string, only in
a shared object; a dynamically linked `ET_EXEC` missing its interpreter
is refused (a static `ET_EXEC`, with no dynamic linking information, is
supported). -/
theorem shared_reader : True := by
  run_tac expectEq ((sharedF).isShared, (sharedF).isPie, (pieF).isShared, (dynF).isShared) (true, true, false, false)
  run_tac expectEq (dynErr (sharedF)) none
  -- Without DT_FLAGS_1: DT_FLAGS's DF_BIND_NOW still binds eagerly.
  run_tac expectEq (dynErr (sharedF (tags := dynTagsOk))) none
  run_tac expectEq (dynErr (sharedF (tags := pieTags))) (some (.dynamic "DF_1_PIE in an ET_DYN file without a program interpreter (a static PIE) is not supported"))
  run_tac expectEq (dynErr (sharedF (tags := sharedTags ++ [(14, 1)]))) none
  run_tac expectEq (dynErr (pieF (tags := pieTags ++ [(14, 1)]))) (some (.dynamic "unsupported dynamic tag 0xe"))
  run_tac expectEq (dynErr (sharedF (tags := sharedTags ++ [(14, 1), (14, 1)]))) (some (.dynamic "dynamic tag 0xe more than once"))
  run_tac expectEq (dynErr (sharedF (tags := sharedTags ++ [(14, 100)]))) (some (.dynamic "dynamic tag 0xe: an offset that names no string of the dynamic string table"))
  run_tac expectEq (dynErr (sharedF (type := 2))) (some (.dynamic "a program interpreter, a dynamic segment, a dynamic section and a dynamic symbol table are needed"))
  trivial

/-- `dynF`'s bytes with its dynamic string table NUL at 5 (ending
`DT_NEEDED`'s string at 1) and at 12, and byte 10 `0xe9` (not UTF-8). -/
def strBytesNotUtf8 : ByteArray :=
  ⟨(strBytes 5).toList.toArray.mapIdx fun i b => if i == 0x132 then 0xe9 else if i == 0x134 then 0 else b⟩

/-- `sharedF` with `dynF`'s bytes `bytes` and further segments `more`. -/
def sharedWith (bytes : ByteArray) (tags : List (Nat × Nat) := sharedTags ++ [(14, 1)])
    (more : List Elf.Segment := []) : Elf.File :=
  let f := sharedF (tags := tags)
  { f with bytes, segments := f.segments ++ more,
           header := { f.header with phnum := f.segments.length + more.length } }

/-- **`DT_SONAME`'s string and file kind**: one at offset 1 of a table
whose only NUL is at 5 passes, at 6 runs past `DT_STRSZ` (not
NUL-terminated within it) and is refused, and a terminated one that is
not UTF-8 is refused (the checker's restriction; the string after that
byte passes); a dynamically linked
`ET_EXEC` with one is refused as a PIE is. -/
theorem shared_soname : True := by
  run_tac expectEq (dynErr (sharedWith (strBytes 5))) none
  run_tac (expectEq (dynErr (sharedWith (strBytes 5) (sharedTags ++ [(14, 6)])))
    (some (.dynamic "dynamic tag 0xe: an offset that names no string of the dynamic string table")))
  run_tac expectEq (dynErr (sharedWith strBytesNotUtf8 (sharedTags ++ [(14, 11)]))) none
  run_tac (expectEq (dynErr (sharedWith strBytesNotUtf8 (sharedTags ++ [(14, 10)])))
    (some (.dynamic "dynamic tag 0xe: an offset that names no string of the dynamic string table")))
  run_tac expectEq (dynErr (dynF (tags := dynTagsOk ++ [(14, 1)]))) (some (.dynamic "unsupported dynamic tag 0xe"))
  trivial

/-- `dynF` with a second `PT_INTERP`, its header counting it. -/
def twoInterpF : Elf.File :=
  let segments := (dynF).segments ++
    [{ index := 5, type := 3, flags := 4, offset := 0x100, vaddr := 0x400100, filesz := 28, memsz := 28, align := 1 }]
  { dynF with segments, header := { (dynF).header with phnum := segments.length } }

/-- **One `PT_DYNAMIC`, at most one `PT_INTERP`**: a shared object with a
second `PT_DYNAMIC` elsewhere, and an executable with a second
`PT_INTERP`, are refused by the count before either table or name is
read. -/
theorem shared_phdr_counts : True := by
  run_tac (expectEq (dynErr (sharedWith (dynBytes) (tags := sharedTags)
      (more := [{ index := 5, type := 2, flags := 6, offset := 0x100, vaddr := 0x400100, filesz := 0x10, memsz := 0x10, align := 8 }])))
    (some (.dynamic "more than one PT_INTERP or PT_DYNAMIC")))
  run_tac (expectEq (dynErr twoInterpF) (some (.dynamic "more than one PT_INTERP or PT_DYNAMIC")))
  trivial

def sharedLayoutErr (f : Elf.File) : Option Elf.Error :=
  match f.sharedLayoutErrors with | .ok () => none | .error e => some e

/-- A shared object's loadable segments have a `p_align` that is a
positive multiple of the page: not 1, not 0 (a PIE's may be 1). -/
def withLoadAlign (f : Elf.File) (a : Nat) : Elf.File :=
  { f with segments := f.segments.map fun g => if g.type == Elf.PT_LOAD then { g with align := a } else g }

theorem shared_layout : True := by
  run_tac expectEq (sharedLayoutErr (sharedF)) none
  run_tac expectEq (sharedLayoutErr (withLoadAlign (sharedF) 1)) (some (.unsupported "a shared object whose loadable segment 2 has p_align 1, not a positive multiple of the page size (4096)"))
  run_tac expectEq (sharedLayoutErr (withLoadAlign (sharedF) 0)) (some (.unsupported "a shared object whose loadable segment 2 has p_align 0, not a positive multiple of the page size (4096)"))
  run_tac expectEq (sharedLayoutErr (withLoadAlign (sharedF) 0x2000)) none
  run_tac expectEq (sharedLayoutErr (withLoadAlign (pieF) 1)) none
  trivial

/-- A hand-made file with the symbol table `syms` (entry 0 first) and
dynamic symbol table `dyn`, a shared object unless `shared` is false, its section 1 an allocated, executable `.text` at `0x1000`
of `0x100` bytes. -/
def localsF (syms : List Elf.Symbol) (shared : Bool := true) (dyn : List Elf.Symbol := []) : Elf.File :=
  let header : Elf.Header :=
    { type := if shared then 3 else 2, entry := 0, phoff := 0, shoff := 0, phnum := 0, shnum := 0, shstrndx := 0 }
  { bytes := ByteArray.empty, header := header, segments := [],
    sections := [ImageTests.sec0, { ImageTests.textSec with addr := 0x1000, size := 0x100 }], symbols := syms,
    hasSymtab := true, relocs := [], dynsyms := dyn }

/-- Symbol `index`, at `0x1000 + 8 * index` in section `shndx` (1, the
`.text` of `localsF`). -/
def locSym (index : Nat) (name : String) (bind size : Nat) (type : Nat := 2) (shndx : Nat := 1)
    (value : Nat := 0x1000 + 8 * index) : Elf.Symbol :=
  { index, name, value, size, bind, type, shndx }

/-- Kept: the global `g`, the local function `hid` and object `obj`.
Left out: a local of a global's name (`g`), two locals of one name
(`dup`), a local of size 0 (`zero`) or of no type (`label`), an absolute
one (`abs`), one past its section's end (`past`) and one starting
before it (`below`), and a local of a name another local has whatever
its type or size (`twofold`, an `STT_NOTYPE` of size 0 beside it; section
and file symbols are not counted, so `meta`, beside a file symbol of its
name, and `sect`, beside a section symbol of its name, are kept), a GNU-unique symbol has (`uniq`), an undefined global has (`ext`, an
import), or a dynamic symbol has, global or local (`dyn` and `ldyn`, `locDyn`). -/
def localsSyms : List Elf.Symbol :=
  [{ index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
   locSym 1 "g" 1 4, locSym 2 "hid" 0 4, locSym 3 "dup" 0 4, locSym 4 "dup" 0 4, locSym 5 "zero" 0 0,
   locSym 6 "obj" 0 8 (type := 1), locSym 7 "g" 0 4, locSym 8 "label" 0 4 (type := 0),
   locSym 9 "abs" 0 4 (shndx := 0xfff1), locSym 10 "past" 0 4 (value := 0x10fe),
   locSym 11 "twofold" 0 4, locSym 12 "twofold" 0 0 (type := 0), locSym 13 "ext" 0 4,
   locSym 14 "ext" 1 0 (shndx := 0) (value := 0), locSym 15 "dyn" 0 4, locSym 16 "below" 0 4 (value := 0xfff),
   locSym 17 "uniq" 10 4, locSym 18 "uniq" 0 4, locSym 19 "meta" 0 0 (type := 4) (shndx := 0xfff1),
   locSym 20 "meta" 0 4, locSym 21 "ldyn" 0 4, locSym 22 "sect" 0 0 (type := 3), locSym 23 "sect" 0 4]

def locDyn : List Elf.Symbol :=
  [{ index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
   { index := 1, name := "dyn", value := 0, size := 0, bind := 1, type := 2, shndx := 0 },
   { index := 2, name := "ldyn", value := 0x10a8, size := 4, bind := 0, type := 2, shndx := 1 }]

/-- `localsF` as a dynamically linked executable (`ET_EXEC` with a
program interpreter), or a position-independent one (`ET_DYN` with it). -/
def localsExe (syms : List Elf.Symbol) (pie : Bool) (dyn : List Elf.Symbol := []) : Elf.File :=
  let f := localsF syms (shared := pie) (dyn := dyn)
  let interp : Elf.Segment :=
    { index := 0, type := Elf.PT_INTERP, flags := 4, offset := 0, vaddr := 0, filesz := 0, memsz := 0, align := 1 }
  { f with segments := [interp] }

/-- **The local definitions of a shared object or a dynamically linked
executable** (GNU ld's and lld's hidden ones, #245): its loader view's
symbols (PLT entries and dynamic definitions aside) are the global ones and each local function or object of nonzero
size inside its allocated section (`Elf.File.localCandidate` has the full
rule) whose name no other local, no
non-local symbol and no dynamic symbol has (`localsSyms`); a static
executable's are the global ones alone. -/
theorem shared_locals : True := by
  run_tac (expectEq ((localsF localsSyms (dyn := locDyn)).rawSymbols).toOption
    (some [{ name := "g", value := 0x1008, size := 4, func := true, obj := false },
           { name := "hid", value := 0x1010, size := 4, func := true, obj := false },
           { name := "obj", value := 0x1030, size := 8, func := false, obj := true },
           { name := "meta", value := 0x10a0, size := 4, func := true, obj := false },
           { name := "sect", value := 0x10b8, size := 4, func := true, obj := false }]))
  run_tac (expectEq ((localsF localsSyms (shared := false)).rawSymbols).toOption
    (some [{ name := "g", value := 0x1008, size := 4, func := true, obj := false }]))
  run_tac (expectEq (((localsExe localsSyms false (dyn := locDyn)).rawSymbols).toOption,
      ((localsExe localsSyms true (dyn := locDyn)).rawSymbols).toOption)
    (((localsF localsSyms (dyn := locDyn)).rawSymbols).toOption, ((localsF localsSyms (dyn := locDyn)).rawSymbols).toOption))
  -- `dyn` and `ldyn` are taken by the dynamic symbol table alone.
  run_tac expectEq ((((localsF localsSyms).rawSymbols).toOption).map (·.map (·.name))) (some ["g", "hid", "obj", "dyn", "meta", "ldyn", "sect"])
  trivial

/-- A local `STT_COMMON` (`lc`, first: locals precede the global and weak
symbols), a global `STT_COMMON` (`gc`) and `STT_NOTYPE` (`gn`) in `.text`,
and, in `commonDyn`, a dynamic `STT_COMMON`
(`dc`), `STT_NOTYPE` (`dn`) and processor-specific type 13 (`dx`). -/
def commonSyms : List Elf.Symbol :=
  [{ index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
   locSym 1 "lc" 0 4 (type := 5), locSym 2 "gc" 1 4 (type := 5), locSym 3 "gn" 1 4 (type := 0)]

def commonDyn : List Elf.Symbol :=
  [{ index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 },
   { index := 1, name := "dc", value := 0x1040, size := 4, bind := 1, type := 5, shndx := 1 },
   { index := 2, name := "dn", value := 0x1048, size := 4, bind := 1, type := 0, shndx := 1 },
   { index := 3, name := "dx", value := 0x1050, size := 4, bind := 1, type := 13, shndx := 1 }]

/-- **An allocated `STT_COMMON` is an object on every path of the
reader** (#1068; the ELF gABI's *Symbol Table*: an allocated common
symbol keeps its type): the global, localised and dynamic common rows
are objects (`obj`) and not of no type, even in an executable section,
so no contract makes them functions (`ImageCheck.modelWith`); only the
`STT_NOTYPE` rows are `notype`, and a row of another type (`dx`) is
none of the three. -/
theorem common_is_object : True := by
  run_tac (expectEq ((localsF commonSyms (dyn := commonDyn)).rawSymbols).toOption
    (some [{ name := "gc", value := 0x1010, size := 4, func := false, obj := true },
           { name := "gn", value := 0x1018, size := 4, func := false, obj := false, notype := true },
           { name := "lc", value := 0x1008, size := 4, func := false, obj := true },
           { name := "dc", value := 0x1040, size := 4, func := false, obj := true },
           { name := "dn", value := 0x1048, size := 4, func := false, obj := false, notype := true },
           { name := "dx", value := 0x1050, size := 4, func := false, obj := false }]))
  trivial

/-- `localsSyms` with `hid` moved down by one byte, its extent still in
`.text` (`tests/link-image.sh`'s `hidemoved.so`). -/
def movedSyms : List Elf.Symbol :=
  localsSyms.map fun s => if s.name == "hid" then { s with value := s.value - 1 } else s

/-- `symOkWith` of a model `hid` of size 4 at `0x1010` against `syms`'
loader view. -/
def hidOk (syms : List Elf.Symbol) : Option Bool :=
  ((localsF syms).rawSymbols).toOption.map fun rs =>
    symOkWith (fun n => rs.find? (·.name == n)) (fun n => if n == "hid" then some 0x1010 else none) (fun _ => false)
      { name := "hid", size := 4 }

/-- **A moved local definition is kept, and refused by the model's
comparison**: the reader keeps the moved `hid` at its new address, so the
refusal is the address comparison's, not a missing symbol's; at its
checked address it passes. -/
theorem shared_local_moved : True := by
  run_tac (expectEq ((((localsF movedSyms).rawSymbols).toOption).map (·.find? (·.name == "hid")))
    (some (some { name := "hid", value := 0x100f, size := 4, func := true, obj := false })))
  run_tac expectEq (hidOk movedSyms, hidOk localsSyms) (some false, some true)
  trivial

/-- `symOkWith` of a model definition `d` at `a` against the loader view
of the executable (`localsExe`, PIE or not) with `syms`. -/
def exeOk (syms : List Elf.Symbol) (pie : Bool) (a : Int64) (d : Link.SymDef) : Option Bool :=
  ((localsExe syms pie).rawSymbols).toOption.map fun rs =>
    symOkWith (fun n => rs.find? (·.name == n)) (fun n => if n == d.name then some a else none) (fun _ => false) d

/-- **An executable's localised definitions are compared as a shared
object's are** (#245): the moved `hid` is refused at its checked address,
and the localised object `obj` (8 bytes at `0x1030`) passes as itself and
is refused with another address, size or kind. -/
theorem exe_local_compared : True := by
  run_tac (expectEq ([false, true].map fun pie => (exeOk movedSyms pie 0x1010 { name := "hid", size := 4 },
      exeOk localsSyms pie 0x1010 { name := "hid", size := 4 }))
    [(some false, some true), (some false, some true)])
  run_tac (expectEq ([false, true].map fun pie =>
      [exeOk localsSyms pie 0x1030 { name := "obj", size := 8, func := false },
       exeOk localsSyms pie 0x1038 { name := "obj", size := 8, func := false },
       exeOk localsSyms pie 0x1030 { name := "obj", size := 4, func := false },
       exeOk localsSyms pie 0x1030 { name := "obj", size := 8, func := true }])
    [[some true, some false, some false, some false], [some true, some false, some false, some false]])
  trivial

/-- Sections for `localCandidate`: `.text` at `0x1000` (index 1), one not
allocated at `0x2000` (2), an allocated thread-local one at `0x3000` (3). -/
def locSecs : Array Elf.Section :=
  #[ImageTests.sec0, { ImageTests.textSec with addr := 0x1000, size := 0x100 },
    { ImageTests.textSec with index := 2, flags := 0, addr := 0x2000, size := 0x100 },
    { ImageTests.textSec with index := 3, flags := 0x403, addr := 0x3000, size := 0x100 }]

/-- A section table with allocated sections at the last ordinary index
`0xfeff` and at `0xfff1`, the number of `SHN_ABS`. -/
def locSecsWide : Array Elf.Section :=
  ((Array.replicate 0xfff2 ImageTests.sec0).set! 0xfeff { ImageTests.textSec with index := 0xfeff, addr := 0x1000, size := 0x100 }).set!
    0xfff1 { ImageTests.textSec with index := 0xfff1, addr := 0x1000, size := 0x100 }

/-- **A local candidate's section** (`localCandidate`): an allocated,
non-thread-local section at an ordinary index holding all of it; not one
not allocated, not a thread-local one, and not a reserved index
(`SHN_ABS`) even when a section of that number exists. -/
theorem shared_local_sections : True := by
  run_tac (expectEq ([(1, 0x1000), (2, 0x2000), (3, 0x3000)].map fun (i, v) =>
      Elf.File.localCandidate locSecs (locSym 1 "f" 0 4 (shndx := i) (value := v))) [true, false, false])
  run_tac (expectEq ([0xfeff, 0xfff1].map fun i =>
      Elf.File.localCandidate locSecsWide (locSym 1 "f" 0 4 (shndx := i) (value := 0x1000))) [true, false])
  trivial

/-- An `R_X86_64_64` naming a global object the executable defines in a
section (`environ`, made global, at `.dynbss`: a copied object) is a bias
relocation of a PIE, with its symbol's value plus its addend; not one
naming a weak object (as `environ` is), an absolute one, or an
undefined symbol, not one in a PIE without a lookup table, and none in a
non-PIE. -/
def abs64Self : Elf.Reloc := { offset := 0x400180, type := 1, sym := 2, addend := 4 }

/-- `environ`'s `DT_GNU_HASH` hash, and a Bloom word (the fixture's shift
is 6) with both of its bits set. -/
def envHash : Nat := Elf.gnuHash "environ"
def envBloom : Nat := (1 <<< (envHash % 64)) ||| (1 <<< ((envHash >>> 6) % 64))

/-- The lookup tables with `environ` (symbol 2) findable by glibc's walk:
its chain word is its hash, ending the chain, and the Bloom filter has
its bits. -/
def lkFind (glast : Nat := envHash ||| 1) (bloomw : Nat := envBloom) (hash : List Nat := [1, 3, 1, 0, 2, 0])
    (gfirst : Nat := 2) (gbucket : Nat := 1) : List UInt8 :=
  lkBytes (gfirst := gfirst) (glast := glast) (bloomw := bloomw) (hash := hash) (gbucket := gbucket)

/-- `lkF` (`dynF` with its lookup tables) as `pieF` makes a PIE, with
`environ` an object of binding `bind` (global), defined in section
`shndx` at `value`, and the lookup tables `bytes`. -/
def pieG (dynRel : Elf.Reloc := abs64Self) (shndx : Nat := 6) (bind : Nat := 1) (value : Nat := 0x400180)
    (bytes : List UInt8 := lkFind) : Elf.File :=
  let f := lkF (bytes := bytes) (tags := dynTagsOk ++ lkTags ++ [(0x6ffffffb, 0x08000001)]) (dynRel := dynRel)
    (sections := (dynSections.map fun s => if s.name == ".dynbss" then { s with type := 1 } else s) ++ lkSections)
  { f with
    header := { f.header with type := 3, phnum := 4 }
    segments := phdrSeg 0x400000 224 :: f.segments
    dynsyms := dynSyms.map fun d => if d.index == 2 then { d with bind := bind, shndx := shndx, value } else d }

/-- `pieG` with symbol 1 (first on both chains) renamed `environ`, with
`st_value` `value` and type `type`, and the GNU chain word `gfirst` for
it; with only `DT_HASH` when `sysv`. -/
def pieTwin (value type : Nat) (sysv : Bool) (gfirst : Nat := envHash - envHash % 2) (shndx : Nat := 6)
    (gbucket : Nat := 1) : Elf.File :=
  let f := pieG (bytes := lkFind (gfirst := gfirst) (gbucket := gbucket))
  { f with
    dynsyms := f.dynsyms.map fun d => if d.index == 1 then { d with name := "environ", value, type, shndx } else d
    dynamic := if sysv then f.dynamic.filter (·.1 != 0x6ffffef5) else f.dynamic }

/-- **The bias relocations of each section, in one sweep** (#169's
eleventh review): `relocsBySection` gives each section, listed out of
address order, the relocations whose 8-byte field lies in it, as the
filter of the section would, sorted; a field running past its section's
end (`0x100c`) or outside every section (`0x500`, `0x4000`) is no
section's. -/
theorem relocs_by_section : True := by
  run_tac (expectEq
    (Elf.File.relocsBySection [{ name := "b", addr := 0x2000, size := 0x20 }, { name := "a", addr := 0x1000, size := 0x10 },
        { name := "c", addr := 0x3000, size := 8 }, { name := "e", addr := 0x2000, size := 0 }]
      [(0x2018, 1), (0x1000, 2), (0x3000, 3), (0x1008, 4), (0x2000, 5), (0x500, 6), (0x100c, 7), (0x4000, 8)]).toList
    [[(0x2000, 5), (0x2018, 1)], [(0x1000, 2), (0x1008, 4)], [(0x3000, 3)], []])
  run_tac expectEq (Elf.File.relocsBySection [] [(0x1000, 1)]).toList []
  trivial

/-- `pieG` without its lookup tags (`DT_HASH`, `DT_GNU_HASH`). -/
def pieGNoLookup : Elf.File :=
  { pieG with dynamic := (pieG).dynamic.filter fun (t, _) => t != 4 && t != 0x6ffffef5 }

/-- The two hashes on known values (#169's fifth review): `printf`'s
are `0x156b2bb8` (`dl_new_hash`) and `0x077905a6` (`_dl_elf_hash`); the
empty name's are 5381 and 0. -/
theorem lookup_hashes : True := by
  run_tac (expectEq (["printf", "environ", "optind", ""].map Elf.gnuHash) [0x156b2bb8, 0x6ba3dda6, 0x12f7c433, 0x1505])
  run_tac (expectEq (["printf", "environ", "optind", ""].map Elf.elfHash) [0x077905a6, 0x0c5d093e, 0x0767b044, 0])
  trivial

/-- `pieG` with only `DT_HASH`, a table of three buckets at `0x400300`
(`words`: the counts, the buckets, the chain). `environ`'s SysV hash is
2 modulo 3, so glibc's walk starts at bucket 2 (#169's sixth review). -/
def pieSysv3 (words : List Nat) : Elf.File :=
  { pieG with
    bytes := ⟨(pad (pieG).bytes.toList 0x300 ++ words.flatMap (le 4)).toArray⟩
    sections := (pieG).sections.map fun s => if s.name == ".hash" then { s with addr := 0x400300, offset := 0x300, size := 4 * words.length } else s
    dynamic := (pieG).dynamic.filterMap fun (t, v) =>
      if t == 0x6ffffef5 then none else if t == 4 then some (t, 0x400300) else some (t, v) }

/-- `pieG` with only a `DT_GNU_HASH` table of the 32-bit `words` (the
header, the Bloom filter's two halves, the buckets, the chain), at
`0x400300`. -/
def pieGnuW (words : List Nat) : Elf.File :=
  { pieG with
    bytes := ⟨(pad (pieG).bytes.toList 0x300 ++ words.flatMap (le 4)).toArray⟩
    sections := (pieG).sections.map fun s => if s.name == ".gnu.hash" then { s with addr := 0x400300, offset := 0x300, size := 4 * words.length } else s
    dynamic := (pieG).dynamic.filterMap fun (t, v) =>
      if t == 4 then none else if t == 0x6ffffef5 then some (t, 0x400300) else some (t, v) }

/-- The lookup and version tables' errors alone (`lookupTableErrors`,
with the file's `.dynstr`). -/
def lkErr (f : Elf.File) : Option Elf.Error :=
  match f.sections.find? (·.name == ".dynstr") with
  | some strs => match f.lookupTableErrors strs with | .ok () => none | .error e => some e
  | none => some (.dynamic "no .dynstr")

/-- In a PIE, no entry is on two buckets' chains (#169's thirteenth
review): `DT_HASH` buckets 0 and 2 both reaching symbol 2, or a
`DT_GNU_HASH` bucket starting inside another's chain, is refused; the
same tables with disjoint chains pass, and an `ET_EXEC` file keeps
accepting shared `DT_HASH` chains. -/
theorem lookup_chains_disjoint : True := by
  run_tac expectEq (lkErr (pieSysv3 [3, 3, 0, 0, 2, 0, 0, 0])) none
  run_tac (expectEq (lkErr (pieSysv3 [3, 3, 2, 0, 2, 0, 0, 0]))
    (some (.dynamic "DT_HASH: entry 2 is on the chain of bucket 2 and of an earlier one (refused in a PIE)")))
  run_tac (expectEq (lkErr (pieSysv3 [3, 3, 1, 2, 0, 0, 2, 0]))
    (some (.dynamic "DT_HASH: entry 2 is on the chain of bucket 1 and of an earlier one (refused in a PIE)")))
  run_tac expectEq (lkErr (pieGnuW [2, 1, 1, 6, 0xffffffff, 0xffffffff, 1, 2, 1, 1])) none
  run_tac (expectEq (lkErr (pieGnuW [2, 1, 1, 6, 0xffffffff, 0xffffffff, 1, 2, 0, 1]))
    (some (.dynamic "DT_GNU_HASH: symbol 2 is on the chain of bucket 1 and of an earlier one (refused in a PIE)")))
  run_tac (expectEq (lkErr (pieGnuW [2, 1, 1, 6, 0xffffffff, 0xffffffff, 1, 1, 1, 1]))
    (some (.dynamic "DT_GNU_HASH: symbol 1 is on the chain of bucket 1 and of an earlier one (refused in a PIE)")))
  run_tac (expectEq (lkErr { pieSysv3 [3, 3, 2, 0, 2, 0, 0, 0] with
    header := { (pieG).header with type := 2 } }) none)
  trivial

/-- A `.gnu.hash` table at file offset 0 with four Bloom words, `bloom`,
one bucket and `environ`'s chain word: `environ`'s hash selects word 2
(`(h / 64) % 4`). -/
def gnu4 (bloom : List Nat) : Elf.File :=
  { pieG with bytes := ⟨(le 4 1 ++ le 4 1 ++ le 4 4 ++ le 4 6 ++ bloom.flatMap (le 8) ++ le 4 1 ++
      le 4 (envHash ||| 1)).toArray⟩ }

def gnu4Sec : Elf.Section :=
  { index := 11, name := ".gnu.hash", type := 0x6ffffff6, flags := 2, addr := 0x400228, offset := 0, size := 56,
    link := 4, info := 0, entsize := 0 }

/-- **The Bloom word a lookup reads** (#169's nineteenth review): with
four words, `environ` is found through word 2 holding its bits, and not
when only word 0 holds them. -/
theorem lookup_bloom_word : True := by
  run_tac expectEq ((envHash / 64) % 4) 2
  run_tac expectEq ((gnu4 [0, 0, envBloom, 0]).lookupStart (some (true, gnu4Sec)) "environ") (some (envHash % 1, envHash >>> 1))
  run_tac expectEq ((gnu4 [envBloom, 0, 0, 0]).lookupStart (some (true, gnu4Sec)) "environ") none
  trivial

def muslUndefMsg : String :=
  "dynamic symbol environ: its first entry of that name is undefined with a nonzero value, which musl's lookup (find_sym2) accepts for some relocations when its other tests pass (the shape is refused under musl's loader until I3/MUSL-SH-5 models musl's lookup)"

/-- **musl's lookup against the reader's walk** (MUSL-SH-3), as
`File.muslLookupDiffers` reports it: `pieG`'s names are found alike (the
control), and so is a first `environ` entry both accept (an object, a
`STT_NOTYPE` or `STT_COMMON` entry, a `STB_GNU_UNIQUE` one). A first
entry the reader's type-and-value filter passes over and musl's walk
stops at in this file (`st_value` 0, a section symbol), an absolute one
of value 0 (the filter takes it, musl's `find_sym2` does not), an
indirect function (likewise) and a local one (the filter, which ignores
binding, takes it; musl's `OK_BINDS` does not) each make a difference.
An undefined first entry of nonzero value is reported as such (`true`),
even a section symbol, at which musl's walk stops and which
`find_sym2` rejects. The GNU table is the one walked
when both are there: with `DT_GNU_HASH`'s bucket past an ineligible twin
that `DT_HASH`'s chain reaches first, the walks agree, and without
`DT_GNU_HASH` they differ; with an empty `DT_GNU_HASH` bucket (a miss,
no retry in the SysV table) they agree too. (`pieG` has version tables, so the verdict,
`dynamicErrors .musl`, is `dyn_musl_lookup_verdict`'s, on `dynMusl`.) -/
theorem dyn_musl_lookup : True := by
  -- A local first entry the reader's filter takes and musl's `OK_BINDS`
  -- does not.
  run_tac expectEq (Elf.File.muslLookupDiffers { pieTwin 0x400100 1 true with dynsyms := (pieTwin 0x400100 1 true).dynsyms.map fun (d : Elf.Symbol) => if d.index == 1 then { d with bind := 0 } else d }) (some ("environ", false))
  -- An undefined first entry of nonzero value (a section symbol: the
  -- reader's filter passes over it, musl's walk stops at it and
  -- `find_sym2` rejects it), with no later match: refused for its own
  -- reason.
  run_tac expectEq (Elf.File.muslLookupDiffers { pieTwin 0x400100 3 true with dynsyms := (pieTwin 0x400100 3 true).dynsyms.map fun (d : Elf.Symbol) => if d.index == 1 then { d with shndx := 0 } else if d.index == 2 then { d with name := "other" } else d }) (some ("environ", true))
  run_tac expectEq (pieG).muslLookupDiffers none
  run_tac expectEq (pieTwin 0x400100 1 true).muslLookupDiffers none
  run_tac expectEq (pieTwin 0x400100 1 false).muslLookupDiffers none
  run_tac expectEq (pieSysv3 [3, 3, 0, 0, 2, 0, 0, 0]).muslLookupDiffers none
  run_tac expectEq (pieTwin 0 1 true).muslLookupDiffers (some ("environ", false))
  run_tac expectEq (pieTwin 0 1 false).muslLookupDiffers (some ("environ", false))
  run_tac expectEq (pieTwin 0x400100 3 true).muslLookupDiffers (some ("environ", false))
  run_tac expectEq (pieTwin 0 1 true (shndx := 0xfff1)).muslLookupDiffers (some ("environ", false))
  run_tac expectEq (Elf.File.muslLookupDiffers { pieG with dynsyms := (pieG).dynsyms.map fun (d : Elf.Symbol) => if d.index == 2 then { d with type := 10 } else d }) (some ("environ", false))
  run_tac expectEq (Elf.File.muslLookupDiffers { pieTwin 0x400100 1 true with dynsyms := (pieTwin 0x400100 1 true).dynsyms.map fun (d : Elf.Symbol) => if d.index == 1 then { d with shndx := 0 } else d }) (some ("environ", true))
  -- GNU preferred: its bucket starts at the eligible entry, past the twin
  -- of value 0 that the SysV chain reaches first.
  run_tac expectEq (pieTwin 0 1 false (gbucket := 2)).muslLookupDiffers none
  run_tac expectEq (pieTwin 0 1 true (gbucket := 2)).muslLookupDiffers (some ("environ", false))
  -- A GNU miss (an empty bucket) is not retried in the SysV table.
  run_tac expectEq (pieTwin 0 1 false (gbucket := 0)).muslLookupDiffers none
  run_tac expectEq (pieTwin 0 1 true (gbucket := 0)).muslLookupDiffers (some ("environ", false))
  -- Eligible first entries of the other types and bindings both accept.
  run_tac expectEq (pieTwin 0x400100 0 true).muslLookupDiffers none
  run_tac expectEq (pieTwin 0x400100 5 true).muslLookupDiffers none
  run_tac expectEq (Elf.File.muslLookupDiffers { pieTwin 0x400100 1 true with dynsyms := (pieTwin 0x400100 1 true).dynsyms.map fun (d : Elf.Symbol) => if d.index == 1 then { d with bind := 10 } else d }) none
  trivial

/-- `dynMusl` with `pieTwin`'s tables, whose chains reach entry 1 and
then `environ` (entry 2), with entry 1 an undefined `environ` of value
`0x400300` and type `type`. -/
def dynMuslUndef (type : Nat) : Elf.File :=
  let f := dynMusl (tables := lkFind (gfirst := envHash - envHash % 2))
  { f with dynsyms := f.dynsyms.map fun d => if d.index == 1 then { d with name := "environ", value := 0x400300, type } else d }

/-- The verdict under musl's loader (`dynamicErrors .musl`) on `dynMusl`,
which has no version table: a first `environ` entry, undefined, with a
nonzero value as a canonical PLT address would have, is refused for that
reason, and so is the same entry as a section symbol (which musl's
`OK_TYPES` never accepts: the refusal is of the shape); `dynMusl` with
the same tables and no such entry passes. -/
theorem dyn_musl_lookup_verdict : True := by
  run_tac expectEq (dynErrL .musl (dynMuslUndef 2)) (some (.dynamic muslUndefMsg))
  run_tac expectEq (dynErrL .musl (dynMuslUndef 3)) (some (.dynamic muslUndefMsg))
  run_tac expectEq (dynErrL .musl (dynMusl (tables := lkFind (gfirst := envHash - envHash % 2)))) none
  trivial

/-- `selfObjects`, which walks each bucket once for all its names
(#169's twelfth review), agrees with `selfObjectIn` of each relocation
alone, which walks for its own name (`lookupFinds`). -/
def selvesAgree (f : Elf.File) : Bool :=
  let syms := f.dynsyms.toArray
  (f.dynRelocs.flatMap (·.relocs)).all fun r =>
    (Elf.File.selfObjectAt f.selfObjects r).map (·.index) == (f.selfObjectIn syms r).map (·.index)

theorem pie_bias_relocs : True := by
  run_tac expectEq (dynErr (pieG)) none
  run_tac expectEq ((pieG).biasRelocs) [(0x400180, 0x400184)]
  run_tac expectEq ((pieG).symbolicTargets) [(0x400100, 0x400108)]
  run_tac expectEq ((pieG (shndx := 0xfff1)).biasRelocs) []
  run_tac expectEq ((pieG (bind := 2)).biasRelocs) []
  run_tac expectEq (pieGNoLookup.biasRelocs) []
  -- glibc's lookup must find the definition (#169's fourth review): not
  -- when the chain word's hash is another's, nor when the Bloom filter
  -- lacks its bits; by DT_HASH alone, when its chain reaches it, not when
  -- the bucket is empty; and not for an st_value of 0, which glibc skips.
  run_tac expectEq ((pieG (bytes := lkFind (glast := 3))).biasRelocs) []
  run_tac expectEq ((pieG (bytes := lkFind (bloomw := 0xff))).biasRelocs) []
  run_tac expectEq ({ pieG with dynamic := (pieG).dynamic.filter (·.1 != 0x6ffffef5) }.biasRelocs) [(0x400180, 0x400184)]
  run_tac expectEq ({ pieG (bytes := lkFind (hash := [1, 3, 0, 0, 2, 0])) with
    dynamic := (pieG).dynamic.filter (·.1 != 0x6ffffef5) }.biasRelocs) []
  -- An entry of the name that glibc skips whatever the version (an
  -- st_value of 0, or a section symbol) is passed over by both walks;
  -- another one ends them (#169's ninth review).
  run_tac expectEq ((pieTwin 0 1 true).biasRelocs) [(0x400180, 0x400184)]
  run_tac expectEq ((pieTwin 0 1 false).biasRelocs) [(0x400180, 0x400184)]
  run_tac expectEq ((pieTwin 0x400100 3 true).biasRelocs) [(0x400180, 0x400184)]
  run_tac expectEq ((pieTwin 0x400100 1 true).biasRelocs) []
  run_tac expectEq ((pieTwin 0x400100 1 false).biasRelocs) []
  run_tac expectEq ((pieTwin 0x400100 1 false (gfirst := 2)).biasRelocs) [(0x400180, 0x400184)]
  -- An absolute entry of value 0 is a match for glibc (#169's tenth review).
  run_tac expectEq ((pieTwin 0 1 true (shndx := 0xfff1)).biasRelocs) []
  run_tac expectEq ((pieTwin 0 1 false (shndx := 0xfff1)).biasRelocs) []
  run_tac expectEq (Elf.elfHash "environ" % 3) 2
  run_tac expectEq ((pieSysv3 [3, 3, 0, 0, 2, 0, 0, 0]).biasRelocs) [(0x400180, 0x400184)]
  run_tac expectEq ((pieSysv3 [3, 3, 2, 0, 0, 0, 0, 0]).biasRelocs) []
  run_tac expectEq ((pieG (value := 0)).biasRelocs) []
  run_tac expectEq (pieGNoLookup.symbolicTargets) [(0x400100, 0x400108), (0x400180, 0x400188)]
  run_tac expectEq ((pieF (dynRel := abs64Self)).biasRelocs) []
  run_tac expectEq ((pieF (dynRel := abs64Self)).symbolicTargets) [(0x400100, 0x400108), (0x400180, 0x400188)]
  run_tac expectEq ((pieG (dynRel := { abs64Self with sym := 1 })).biasRelocs) []
  run_tac expectEq ({ dynF (dynRel := abs64Self) with dynsyms := (pieG).dynsyms }.biasRelocs) []
  run_tac expectEq ((dynF (dynRel := rel8)).biasRelocs) []
  run_tac expectEq ((dynF (dynRel := abs64Self)).biasRelocs) []
  run_tac expectEq ((dynF (dynRel := abs64Self)).symbolicTargets) [(0x400100, 0x400108), (0x400180, 0x400188)]
  -- One walk per bucket gives each name its first entry (#169's twelfth
  -- review); an ET_EXEC file is not walked.
  run_tac expectEq ([pieG, pieG (bytes := lkFind (glast := 3)), pieG (bytes := lkFind (bloomw := 0xff)),
      pieTwin 0 1 true, pieTwin 0 1 false, pieTwin 0x400100 1 true, pieTwin 0x400100 1 false,
      pieTwin 0x400100 1 false (gfirst := 2), pieSysv3 [3, 3, 0, 0, 2, 0, 0, 0], pieSysv3 [3, 3, 2, 0, 0, 0, 0, 0],
      pieTwin 0 1 true (shndx := 0xfff1)].map selvesAgree) (List.replicate 11 true)
  run_tac expectEq ((pieG).selfObjects.size) 1
  -- An object whose version has a zero hash, which glibc looks up
  -- unversioned, binds no bias relocation (#169's fourteenth review).
  run_tac (expectEq ((pieG (bytes := lkBytes (glast := envHash ||| 1) (bloomw := envBloom) (versym := [0, 1, 2]))).biasRelocs)
    [(0x400180, 0x400184)])
  run_tac (expectEq ((pieG (bytes := lkBytes (glast := envHash ||| 1) (bloomw := envBloom) (versym := [0, 1, 2])
    (vnaHash := 0))).biasRelocs) [])
  run_tac expectEq ((dynF (dynRel := abs64Self)).selfObjects.size) 0
  trivial

/-- The loader's demands of a PIE (docs/design/CODE-MODELS.md, section
4): its first program header is its `PT_PHDR` (none, or one after the
others, is refused); its dynamic section is writable; and
`DT_RELACOUNT` is given once. -/
theorem pie_loader : True := by
  run_tac expectEq (dynErr (pieF (phdr := false))) (some (.dynamic "a PIE whose first program header is not its PT_PHDR"))
  run_tac expectEq (dynErr { pieF (phdr := false) with segments := dynF.segments ++ [phdrSeg 0x400000 224], header := { (pieF).header with phnum := 4 } }) (some (.dynamic "a PIE whose first program header is not its PT_PHDR"))
  run_tac expectEq (dynErr { pieF with segments := (pieF).segments.map fun g => if g.type == 1 then { g with flags := 5 } else g }) (some (.dynamic "a PIE whose dynamic section is not in a writable loadable segment"))
  run_tac expectEq (dynErr (pieF (tags := pieTags ++ [(0x6ffffff9, 1), (0x6ffffff9, 1)]) (dynRel := rel8))) (some (.dynamic "dynamic tag 0x6ffffff9 more than once"))
  run_tac expectEq (dynErr { pieF with segments := (pieF).segments.map fun g => if g.type == Elf.PT_DYNAMIC then { g with flags := 4 } else g }) (some (.dynamic "a PIE whose PT_DYNAMIC is not PF_W"))
  run_tac expectEq (dynErr (pieF (tags := pieTags.map fun (t, v) => if t == 7 then (t, 0) else (t, v)))) (some (.dynamic "a PIE whose dynamic tag 0x7 is address 0 (a table pointer the reader requires nonzero)"))
  run_tac expectEq (dynErr (pieF (tags := pieTags ++ [(3, 0)]))) (some (.dynamic "a PIE whose dynamic tag 0x3 is address 0 (a table pointer the reader requires nonzero)"))
  trivial

/-- `DT_RELACOUNT` in a PIE: at most the leading relative relocations of
`DT_RELA` (here one: `rel8`); more, or counting `copy5`, is refused. -/
theorem pie_relacount : True := by
  run_tac expectEq (dynErr (pieF (tags := pieTags ++ [(0x6ffffff9, 1)]) (dynRel := rel8))) none
  run_tac expectEq (dynErr (pieF (tags := pieTags ++ [(0x6ffffff9, 2)]) (dynRel := rel8))) (some (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)"))
  run_tac expectEq (dynErr (pieF (tags := pieTags ++ [(0x6ffffff9, 1)]))) (some (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)"))
  trivial

/-- `elf`, the small static executable, made an `ET_DYN` file laid out
from 0 (every address `0x400000` lower): no program interpreter and no
dynamic linking information, otherwise a file the reader's other rules
accept. -/
def staticDynAt0 : Option Elf.File :=
  match Elf.parse (elf) with
  | .ok f =>
    let d := 0x400000
    some { f with header := { f.header with type := 3, entry := f.header.entry - d },
                  segments := f.segments.map fun g => { g with vaddr := g.vaddr - d },
                  sections := f.sections.map fun t => if t.alloc then { t with addr := t.addr - d } else t,
                  symbols := f.symbols.map fun y => if y.shndx != 0 && y.shndx < Elf.SHN_LORESERVE then { y with value := y.value - d } else y }
  | .error _ => none

def okR {α : Type} (r : Elf.R α) : Bool := match r with | .ok _ => true | .error _ => false

/-- An `ET_DYN` file without a program interpreter is refused when it has
no dynamic linking information at all (a shared object has some), on a
file the reader's other rules accept (`staticDynAt0`), and as a static PIE
(which relocates itself) when it has `DF_1_PIE`. -/
theorem pie_static : True := by
  run_tac (expectEq (staticDynAt0.map fun f =>
      (okR f.staticErrors, okR f.tlsErrors, okR f.pieLayoutErrors, okR f.sharedLayoutErrors, okR f.rawSections,
        okR f.rawSymbols, f.isShared, f.isDynamic))
    (some (true, true, true, true, true, true, true, false)))
  run_tac (expectEq (staticDynAt0.map fun f => match f.toRawImage with | .ok _ => none | .error e => some e)
    (some (some (.unsupported "an ET_DYN file without a program interpreter or dynamic linking information"))))
  run_tac expectEq (match (pieF).toRawImage with | .ok _ => none | .error e => some e) (some (.unsupported "a PIE whose first loadable segment's p_vaddr 0x400000 is not 0"))
  -- With `PT_DYNAMIC` and `.dynamic` but no `PT_INTERP`, as `-static-pie`
  -- links (#169's twenty-third review).
  run_tac expectEq (match ({ pieF with segments := (pieF).segments.filter (·.type != Elf.PT_INTERP) } : Elf.File).toRawImage with | .ok _ => none | .error e => some e) (some (.unsupported "an ET_DYN file without a program interpreter, with DF_1_PIE (a static PIE)"))
  trivial

/-- `pieF` laid out from 0, with a further loadable segment of `0x1000`
bytes at `far`. -/
def pieAt0 (far : Nat) : Elf.File :=
  { pieF with segments := (pieF).segments.map (fun g => if g.type == Elf.PT_LOAD then { g with vaddr := 0 } else g) ++
      [{ index := 4, type := 1, flags := 6, offset := 0, vaddr := far, filesz := 0, memsz := 0x1000, align := 0x1000 }] }

def layoutErr (f : Elf.File) : Option Elf.Error :=
  match f.pieLayoutErrors with | .ok _ => none | .error e => some e

/-- `pieAt0` with its further segment at `0x40000000`, aligned to `al`. -/
def alignedAt (al : Nat) : Elf.File :=
  { pieAt0 0x40000000 with segments := (pieAt0 0x40000000).segments.map fun g =>
      if g.index == 4 then { g with align := al } else g }

/-- **A PIE's span** (#169's third review): a loadable segment ending by
`2 ^ 44` passes; one ending past it (here at `0x400000000000`, which
Linux's PIE base puts above the user address space) is refused. So is
a `p_align` above `2 ^ 30` (#169's fourth review). -/
theorem pie_span : True := by
  run_tac expectEq (layoutErr (pieAt0 (2 ^ 44 - 0x1000))) none
  run_tac expectEq (layoutErr (pieAt0 (2 ^ 44 - 0xfff))) (some (.unsupported "a PIE whose loadable segment 4 ends beyond 0x100000000000, which the kernel's PIE base may not leave room for"))
  run_tac expectEq (layoutErr (pieAt0 0x400000000000)) (some (.unsupported "a PIE whose loadable segment 4 ends beyond 0x100000000000, which the kernel's PIE base may not leave room for"))
  run_tac expectEq (layoutErr { pieAt0 0x400000000000 with header := { (pieF).header with type := 2 } }) none
  -- the alignment (#169's fourth review): up to 2^30 passes, 2^47 not
  run_tac expectEq (layoutErr (alignedAt (2 ^ 30))) none
  run_tac expectEq (layoutErr (alignedAt (2 ^ 47))) (some (.unsupported "a PIE whose loadable segments' alignment 0x800000000000 is above 0x40000000, which may round the kernel's PIE base down to 0"))
  trivial

/-- `ImageTests.relocFile` as a PIE with the relative relocations `rels`. -/
def pieRelFile (rels : List Elf.Reloc) : Elf.File :=
  let f := ImageTests.relocFile 2
  { f with header := { f.header with type := 3 }, dynRelocs := [{ index := 8, name := ".rela.dyn", target := 0, relocs := rels }] }

def relAt (o : Nat) (add : Int) : Elf.Reloc := { offset := o, type := 8, sym := 0, addend := add }

/-- Rule 4: the fixture's pieces end inside its loadable segment; with
no loadable segment, every piece is refused. -/
def fixtureLoad : Elf.Segment := { index := 0, type := 1, flags := 6, offset := 0, vaddr := 0x400000, filesz := 0x10000, memsz := 0x10000, align := 0x1000 }

theorem pie_beyond_loads : True := by
  run_tac expectEq (ImageCheck.beyondLoadsProblems { pieRelFile [] with segments := [fixtureLoad] } LinkTests.fixtureL) []
  run_tac expectEq ((ImageCheck.beyondLoadsProblems { pieRelFile [] with segments := [{ fixtureLoad with memsz := 0x4000 }] } LinkTests.fixtureL).length) 1
  run_tac expectEq ((ImageCheck.beyondLoadsProblems (pieRelFile []) LinkTests.fixtureL).length) LinkTests.fixtureL.pieces.length
  trivial

/-- The fixture with its address word at `0x403000` narrowed to 4 bytes
(`.long msg`). -/
def narrowWord : Link.Linked :=
  { LinkTests.fixtureL with pieces := LinkTests.fixtureL.pieces.map fun p =>
      if p.kind == .data && !p.foreign then
        { p with dirs := [⟨.label "counter", 0⟩, ⟨.word 4 (.label "msg"), 4⟩, Link.blank 4] } else p }

/-- **Rule 2**: the fixture's address word at `0x403000` (`msg`, at
`0x402000`) passes with its relative relocation; with another addend,
without one, with two, or with a relative relocation elsewhere in our
pieces (`.bss`), it is refused. A relative relocation outside our pieces
is not ours. A 4-byte address word is refused even with a matching
relative relocation: the loader writes 8 bytes. -/
theorem pie_relative : True := by
  run_tac expectEq ((ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402000]) narrowWord).length) 1
  run_tac expectEq (ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402000]) LinkTests.fixtureL) []
  run_tac expectEq ((ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402008]) LinkTests.fixtureL).length) 1
  run_tac expectEq ((ImageCheck.relativeProblems (pieRelFile []) LinkTests.fixtureL).length) 1
  run_tac expectEq ((ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402000, relAt 0x403000 0x402000]) LinkTests.fixtureL).length) 1
  run_tac expectEq ((ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402000, relAt 0x404000 1]) LinkTests.fixtureL).length) 1
  run_tac expectEq (ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402000, relAt 0x405000 1]) LinkTests.fixtureL) []
  run_tac expectEq ((ImageCheck.relativeProblems (pieRelFile [relAt 0x403000 0x402000, relAt 0x403004 0]) LinkTests.fixtureL).length) 2
  trivial

def fastOk (rs : List Elf.Reloc) (L : Link.Linked := LinkTests.fixtureL) : Bool :=
  ImageCheck.relativeFastOk (ImageCheck.modelOfMap (ImageCheck.labelMap L)) (pieRelFile rs) L

/-- `relativeProblemsFast`'s problems (from `relativeDiag`) are
`relativeProblems`'s, and some. -/
def diagSame (rs : List Elf.Reloc) (L : Link.Linked) : Bool :=
  let fast := ImageCheck.relativeProblemsFast (ImageCheck.labelMap L) (pieRelFile rs) L
  let diag := ImageCheck.relativeDiag (ImageCheck.modelOfMap (ImageCheck.labelMap L)) (pieRelFile rs) L
  !diag.isEmpty && reprStr fast == reprStr (ImageCheck.relativeProblems (pieRelFile rs) L)

def diagCases : List (List Elf.Reloc × Link.Linked) :=
  [([relAt 0x403000 0x402008], LinkTests.fixtureL), ([], LinkTests.fixtureL),
   ([relAt 0x403000 0x402000, relAt 0x403000 0x402000], LinkTests.fixtureL),
   ([relAt 0x403000 0x402000, relAt 0x404000 1], LinkTests.fixtureL),
   ([relAt 0x403000 0x402000, relAt 0x403004 0], LinkTests.fixtureL),
   ([relAt 0x403000 0x402000, relAt 0x403ffc 1], LinkTests.fixtureL),
   ([relAt 0x403000 0x402000], narrowWord)]

/-- **Rule 2 in one pass** (`relativeFastOk`): it holds for the
fixture's word with its relative relocation, so the check takes the fast
path, and fails in each refused case of `pie_relative`, where
`relativeProblemsFast` reports `relativeProblems`'s problems from the
indexes (`relativeDiag`); a bias relocation meets `.bss` from the page
before it as from its own. -/
theorem pie_relative_fast : True := by
  run_tac expectEq (fastOk [relAt 0x403000 0x402000]) true
  run_tac expectEq (fastOk [relAt 0x403000 0x402008]) false
  run_tac expectEq (fastOk []) false
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x403000 0x402000]) false
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x404000 1]) false
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x405000 1]) true
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x403004 0]) false
  run_tac expectEq (fastOk [relAt 0x403000 0x402000] narrowWord) false
  -- by block (`pageMeets`): a field from the page before `.bss`
  -- (`0x404000`) that reaches into it, one at its end, and ones just
  -- clear of it
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x403ffc 1]) false
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x40400c 1]) false
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x403ff8 1]) true
  run_tac expectEq (fastOk [relAt 0x403000 0x402000, relAt 0x404010 1]) true
  run_tac expectEq ((ImageCheck.relativeProblemsFast (ImageCheck.labelMap LinkTests.fixtureL) (pieRelFile [relAt 0x403000 0x402000, relAt 0x403004 0]) LinkTests.fixtureL).length) 2
  -- the indexed diagnostics (`relativeDiag`, #169's fourth review) are
  -- `relativeProblems`'s in each refused case
  run_tac expectEq (diagCases.map fun (rs, L) => diagSame rs L) (diagCases.map fun _ => true)
  trivial

/-- `mov rax, imm32 msg` (an absolute `R_X86_64_32S`) in our code. -/
def absMovI : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.label "msg"))) false

/-- The fixture with `d` appended to our `.text` piece. -/
def withText (d : Link.SDir) : Link.Linked :=
  { LinkTests.fixtureL with pieces := LinkTests.fixtureL.pieces.map fun p =>
      if p.kind == .text && !p.foreign then { p with dirs := p.dirs ++ [d] } else p }

/-- **Rule 1**: the fixture's code (a call and a `rip`-relative load) is
position-independent; an absolute reference in our code, or an address
word in our `.text`, is refused. -/
theorem pie_abs_code : True := by
  run_tac expectEq (ImageCheck.absCodeProblems LinkTests.fixtureL) []
  run_tac expectEq (ImageCheck.absCodeProblems (withText ⟨.instr absMovI, 7⟩)) [.absCode 0x40100d]
  run_tac expectEq (ImageCheck.absCodeProblems (withText ⟨.word 8 (.label "msg"), 8⟩)) [.absCode 0x40100d]
  run_tac expectEq (ImageCheck.absCodeProblems (withText ⟨.word 4 (.sub (.label "msg") (.label "main")), 4⟩)) []
  trivial

def alignU (al : Nat) : ImageCheck.CompiledUnit := { name := "u", pieces := [{ kind := .data, dirs := [], align := al }], defs := [] }
def alignF : Open.Iface := { extNames := [], objs := [("o", 4, 8192)], objAligns := [], vols := [] }
/-- An array of unknown size declared elsewhere with `_Alignas(8192)`:
only in `objAligns` (#169's fourth review). -/
def alignAF : Open.Iface := { extNames := [], objs := [], objAligns := [("a", 8192)], vols := [] }
def align8F : Elf.File :=
  { ImageTests.relocFile 2 with
    segments := [{ index := 0, type := Elf.PT_LOAD, flags := 6, offset := 0, vaddr := 0, filesz := 0, memsz := 0, align := 8192 }] }

/-- **Rule 3**: pieces aligned to at most the largest `p_align` (4096
without segments) pass; one aligned to 8192 is refused, as is a declared
object aligned to 8192, of known size (`objs`) or not (`objAligns`);
with a segment aligned to 8192, they pass. -/
theorem pie_bias_align : True := by
  run_tac expectEq (ImageCheck.biasAlignProblems (ImageTests.relocFile 2) [alignU 16] none) []
  run_tac expectEq ((ImageCheck.biasAlignProblems (ImageTests.relocFile 2) [alignU 8192] none).length) 1
  run_tac expectEq ((ImageCheck.biasAlignProblems (ImageTests.relocFile 2) [alignU 16] (some alignF)).length) 1
  run_tac expectEq (ImageCheck.biasAlignProblems align8F [alignU 8192] (some alignF)) []
  run_tac expectEq ((ImageCheck.biasAlignProblems (ImageTests.relocFile 2) [alignU 16] (some alignAF)).length) 1
  run_tac expectEq (ImageCheck.biasAlignProblems align8F [alignU 16] (some alignAF)) []
  trivial

/-- An interpreted `ET_DYN` file (a PIE) with one load segment aligned to
`a`. -/
def pieAlignF (a : Nat) : Elf.File :=
  { ImageTests.relocFile 2 with
    header := { (ImageTests.relocFile 2).header with type := Elf.ET_DYN }
    segments := [{ index := 0, type := Elf.PT_INTERP, flags := 4, offset := 0, vaddr := 0x400000, filesz := 28, memsz := 28, align := 1 },
      { index := 1, type := Elf.PT_LOAD, flags := 6, offset := 0, vaddr := 0, filesz := 0, memsz := 0, align := a }] }

/-- **Rule 3, for the winning common alignments** (docs/design/COMMONS.md,
section 5): an allocation aligned to 16 passes under `loadAlign` 4096;
one aligned to 8192 is refused, and passes with a segment aligned to
8192; the same in a PIE (`ET_DYN` with a program interpreter). -/
theorem pie_bias_align_commons : True := by
  run_tac expectEq (ImageCheck.biasAlignProblems (pieAlignF 4096) [] none [("x", 16)]) []
  run_tac (expectEq (ImageCheck.biasAlignProblems (pieAlignF 4096) [] none [("x", 8192)])
    [.biasAlign "the common allocation x" 8192])
  run_tac expectEq (ImageCheck.biasAlignProblems (pieAlignF 8192) [] none [("x", 8192)]) []
  run_tac expectEq (ImageCheck.biasAlignProblems (ImageTests.relocFile 2) [] none [("x", 16)]) []
  run_tac (expectEq (ImageCheck.biasAlignProblems (ImageTests.relocFile 2) [] none [("x", 8192)])
    [.biasAlign "the common allocation x" 8192])
  run_tac expectEq (ImageCheck.biasAlignProblems align8F [] none [("x", 8192)]) []
  trivial

/-- A PIE's view is its memory at bias 0 (`RawSection.withBias`): a bias
relocation's field holds its link-time value, little-endian; a field
outside the section, or a `@nobits` section, is left alone. -/
def zeroSec : RawSection := { name := ".data", addr := 0x1000, size := 16, write := true, bytes := ⟨Array.replicate 16 0⟩ }

theorem raw_with_bias : True := by
  run_tac expectEq ((zeroSec.withBias [(0x1008, 0x1234)]).bytes.toList) [0, 0, 0, 0, 0, 0, 0, 0, 0x34, 0x12, 0, 0, 0, 0, 0, 0]
  run_tac expectEq ((zeroSec.withBias [(0x100c, 0x1234)]).bytes.toList) (List.replicate 16 0)
  run_tac expectEq (({ zeroSec with nobits := true }.withBias [(0x1008, 0x1234)]).bytes.toList) (List.replicate 16 0)
  trivial

/-- The fixture with a foreign object `far` of size `n` at `base`
(`0x405100` by default), in a foreign piece of `max n 8` bytes. The
piece follows `.bss`, out of `SecKind.rank` order, so this is a
predicate fixture of `dynamicProblems`, not a link; the whole-reader
cases are tests/link-image.sh's foreign RELRO ones. -/
def farL (n : Nat) (base : Nat := 0x405100) : Link.Linked :=
  { LinkTests.fixtureL with
    symbols := LinkTests.fixtureL.symbols ++ [{ name := "far", func := false, size := n }]
    pieces := LinkTests.fixtureL.pieces ++ [Link.opaquePiece .data base (max n 8) [("far", 0)]] }

/-- The fixture with a foreign object `far` of size 0 at `base`, whose
address our `.data` word holds: our units mention it. -/
def farLUsed (base : Nat) : Link.Linked :=
  { LinkTests.fixtureL with
    symbols := LinkTests.fixtureL.symbols ++ [{ name := "far", func := false, size := 0 }]
    pieces := (LinkTests.fixtureL.pieces.map fun p =>
      if p.kind == .data && !p.foreign then { p with dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "far"), 8⟩] } else p) ++
      [Link.opaquePiece .data base 8 [("far", 0)]] }

/-- An object of modeled size 0 our units mention (a definition whose
symbol records no size, as an assembly one without `.size`) has an
unknown extent: refused when it starts below the end `hi` of the
nonempty protected range (the header's span page-rounded, here
`[0x405000, 0x406000)` for a header at `0x405100`), at the range's
start, its last byte, or below it, in `ET_EXEC` and `ET_DYN` alike, but
not at `hi` or above (#169's first review). -/
theorem relro_unknown_extent : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLUsed 0x405000)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLUsed 0x405fff)) [.relro 0x405000 0x406000]
  -- Below the range in a PIE and in a shared object (`ET_DYN`) too.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLUsed 0x404f00) (type := 3)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (interp := false) (relroSz := 0x1000) (L := farLUsed 0x404f00) (type := 3)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLUsed 0x405100)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLUsed 0x404f00)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLUsed 0x406000)) []
  trivial

/-- The fixture with a foreign object `__dso_handle` at `0x405100`, of
the 8 bytes the check reads for it (`Elf.File.dsoHandleSize`). -/
def dsoL : Link.Linked :=
  { LinkTests.fixtureL with
    symbols := LinkTests.fixtureL.symbols ++ [{ name := "__dso_handle", func := false, size := 8 }]
    pieces := LinkTests.fixtureL.pieces ++ [Link.opaquePiece .data 0x405100 8 [("__dso_handle", 0)]] }

/-- `dsoL` with our `.data` word holding `__dso_handle`'s address. -/
def dsoLUsed : Link.Linked :=
  { dsoL with
    pieces := dsoL.pieces.map fun p =>
      if p.kind == .data && !p.foreign then { p with dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "__dso_handle"), 8⟩] } else p }

/-- `__dso_handle`'s extent as the check reads it (`Elf.File.dsoHandleSize`):
its 8 bytes when its symbol says 0 and they lie in one allocated
section that is not thread-local (not a `.tbss` or a `.tdata`); any other symbol, or one whose 8 bytes leave the section, or
one outside every allocated section, keeps its size (#169's nineteenth
review). -/
def dsoF (flags : Nat := 2) : Elf.File := { pieG with sections := [dsec 1 ".data.rel.ro" 1 flags 0x1000 16 0 0 0] }

def dsoSym (name : String) (value size : Nat) : Elf.Symbol :=
  { index := 1, name, value, size, bind := 1, type := 1, shndx := 1 }

theorem dso_handle_size : True := by
  run_tac expectEq ((dsoF).dsoHandleSize (dsoSym "__dso_handle" 0x1008 0)) 8
  run_tac expectEq ((dsoF).dsoHandleSize (dsoSym "__dso_handle" 0x100c 0)) 0
  run_tac expectEq ((dsoF).dsoHandleSize (dsoSym "far" 0x1008 0)) 0
  run_tac expectEq ((dsoF).dsoHandleSize (dsoSym "__dso_handle" 0x1000 4)) 4
  run_tac expectEq ((dsoF 0).dsoHandleSize (dsoSym "__dso_handle" 0x1008 0)) 0
  -- A `.tbss`.
  run_tac expectEq ({ dsoF with sections := [dsec 1 ".tbss" 8 0x403 0x1000 16 0 0 0] }.dsoHandleSize (dsoSym "__dso_handle" 0x1008 0)) 0
  -- A `.tdata`.
  run_tac expectEq ({ dsoF with sections := [dsec 1 ".tdata" 1 0x403 0x1000 16 0 0 0] }.dsoHandleSize (dsoSym "__dso_handle" 0x1008 0)) 0
  trivial

/-- `farL n base` with our `.data` word holding `far`'s address: our
units mention it. -/
def farLMentioned (n : Nat) (base : Nat := 0x405100) : Link.Linked :=
  { farL n base with
    pieces := (farL n base).pieces.map fun p =>
      if p.kind == .data && !p.foreign then { p with dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "far"), 8⟩] } else p }

/-- `farL n base` with our `.data` holding the word `w` of `sz` bytes in
place of its own; the callers pass a `w` naming `far`, its sole mention
(a label plus an addend, a 4-byte word; #550's fourth review). -/
def farLWord (n base sz : Nat) (w : ConstExpr) : Link.Linked :=
  { farL n base with
    pieces := (farL n base).pieces.map fun p =>
      if p.kind == .data && !p.foreign then { p with dirs := [⟨.label "counter", 0⟩, ⟨.word sz w, sz⟩] } else p }

/-- `farL n base` with our `.rodata`, outside the range, holding an
absolute word naming `far`, its sole mention (#550's fifth review). -/
def farLRoWord (n base : Nat) : Link.Linked :=
  { farL n base with
    pieces := (farL n base).pieces.map fun p =>
      if p.kind == .rodata && !p.foreign then { p with dirs := p.dirs ++ [⟨.word 8 (.label "far"), 8⟩] } else p }

/-- `farL n base` with a word `w` in our `.text`, after our code's `ret`
(the call dropped, so the piece still ends before the foreign one at
`0x401010`), its sole mention of `far` (#550's sixth review). -/
def farLTextWord (n base : Nat) (w : ConstExpr) : Link.Linked :=
  { farL n base with
    pieces := (farL n base).pieces.map fun p =>
      if p.kind == .text && !p.foreign then
        { p with dirs := [⟨.label "main", 0⟩, ⟨.instr LinkTests.loadI, 7⟩, ⟨.instr LinkTests.retI, 1⟩, ⟨.word 4 w, 4⟩] }
      else p }

/-- `farL n base` with a second name `far_alias` for `far` (a global
alias, same address and size), our `.data` word naming `far_alias` when
`mention`: a reference by the alias alone is detected (#550's eighth
review). -/
def farLAlias (n base : Nat) (mention : Bool) : Link.Linked :=
  let L := farL n base
  { L with
    symbols := L.symbols ++ [{ name := "far_alias", func := false, size := n }]
    pieces := L.pieces.map fun p =>
      if p.foreign && p.base == base then Link.opaquePiece .data base (max n 8) [("far", 0), ("far_alias", 0)]
      else if mention && p.kind == .data && !p.foreign then
        { p with dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "far_alias"), 8⟩] }
      else p }

/-- `farL 8 0x405000` with our `.data` moved to `0x404ff8`, after our
`.bss` in the piece list so that the pieces stay in address order,
holding the `sz`-byte word `far - .` (8, which fits), its sole mention
of `far` (#550's eighth and ninth reviews). -/
def farLNarrow (sz : Nat) : Link.Linked :=
  { farL 8 0x405000 with
    pieces := (farL 8 0x405000).pieces.flatMap fun p =>
      if p.kind == .data && !p.foreign then []
      else if p.kind == .bss && !p.foreign then
        [p, { foreign := false, kind := .data, base := 0x404ff8,
              dirs := [⟨.label "counter", 0⟩, ⟨.word sz (.sub (.label "far") .before_current_instruction), sz⟩] }]
      else [p] }

/-- The RIP-relative operand naming `far`. -/
def farRip : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label "far") .after_current_instruction, seg := none }

/-- `farL n` with our code's load replaced by `i`, of `sz` bytes, its
sole mention of `far`: an SSE operand or a symbolic immediate (#550's
seventh review). -/
def farLInstr (n : Nat) (i : type_of% LinkTests.loadI) (sz : Nat) : Link.Linked :=
  { farL n with
    pieces := (farL n).pieces.map fun p =>
      if p.kind == .text && !p.foreign then
        { p with dirs := [⟨.label "main", 0⟩, ⟨.instr LinkTests.callI, 5⟩, ⟨.instr i, sz⟩, ⟨.instr LinkTests.retI, 1⟩] }
      else p }

/-- `farLMentioned n` with `far` a weak definition (the image's winner,
`STB_WEAK`; #550's sixth review). -/
def farLWeak (n : Nat) : Link.Linked :=
  { farLMentioned n with
    symbols := (farLMentioned n).symbols.map fun d => if d.name == "far" then { d with weak := true } else d }

/-- `farL n` with `helper`, which our code calls, recorded with size 0
(an assembly function without `.size`): functions are not objects
(#550's fifth review). -/
def farLHelper0 (n : Nat) : Link.Linked :=
  { farL n with
    symbols := (farL n).symbols.map fun d => if d.name == "helper" then { d with size := 0 } else d }

/-- `LinkTests.loadI` reading `far` instead of `counter`, RIP-relative. -/
def loadFarI : type_of% LinkTests.loadI := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label "far") .after_current_instruction, seg := none }))) false

/-- `farL n` with our code's load reading `far` (`loadFarI`) and no data
word naming it: our units mention it by an instruction alone (#550's
first review). -/
def farLLoaded (n : Nat) (base : Nat := 0x405100) : Link.Linked :=
  { farL n base with
    pieces := (farL n base).pieces.map fun p =>
      if p.kind == .text && !p.foreign then
        { p with dirs := [⟨.label "main", 0⟩, ⟨.instr LinkTests.callI, 5⟩, ⟨.instr loadFarI, 7⟩, ⟨.instr LinkTests.retI, 1⟩] }
      else p }

/-- **Foreign objects under `PT_GNU_RELRO`** (issue #244, the
foreign-RELRO PR; docs/TRUST.md, *The dynamic loader*): a foreign object
our units do not mention may lie in a kept range, whatever its name and
size and whether the file is a PIE (a PIE's or a non-PIE's
`__dso_handle`, an object of size 0 or 8, as the Lean runtime's C++
typeinfo and vtables do), the argument that nothing of ours writes it
being docs/TRUST.md's (*The dynamic loader*). One our units mention, by
a data word or by an instruction alone (`farLLoaded`), is refused (a
PIE's `__dso_handle` too, #169's twenty-fourth review) when its extent
meets the range, not merely its start (one straddling the range's start
is refused, one ending at it or starting at its end is not), as is one
of size 0 our units mention, whose extent is unknown
(`relro_unknown_extent`). When the link otherwise succeeds (a writable
extent in `.rodata` is refused first, `readOnlyObject`), a resolved
writable extent of a unit's non-`const` declaration that meets the range
drops it from the model,
which the check refuses (the model's drop: `LinkTests`, D5; the
check's `Problem.relroDropped`: `ImageTests.model_relro_only`). -/
theorem relro_foreign_objects : True := by
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := dsoL) (type := 3)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := dsoL)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farL 0) (type := 3)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farL 8) (type := 3)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farL 40)) []
  -- Unmentioned at the lower boundary: one straddling the range's start,
  -- and one of size 0 below it, pass too.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farL 9 0x404ff8)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farL 0 0x404f00)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farL 0 0x405000)) []
  -- A shared object (`ET_DYN`, no program interpreter): the same rule.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (interp := false) (relroSz := 0x1000) (L := farL 8) (type := 3)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (interp := false) (relroSz := 0x1000) (L := farLMentioned 8) (type := 3)) [.relro 0x405000 0x406000]
  -- Mentioned by our units: refused.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := dsoLUsed) (type := 3)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 8) (type := 3)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 40)) [.relro 0x405000 0x406000]
  -- Mentioned by an instruction alone.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLLoaded 8)) [.relro 0x405000 0x406000]
  -- Of size 0 below the range, mentioned by an instruction alone.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLLoaded 0 0x404f00)) [.relro 0x405000 0x406000]
  -- Mentioned only by a word in our `.rodata`.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLRoWord 8 0x405100)) [.relro 0x405000 0x406000]
  -- Mentioned only by a PC-relative word in our `.text` (`.long far - .`)
  -- or in our `.data` (`.long far + 4 - .`), or as a weak definition.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLTextWord 8 0x405100 (.sub (.label "far") .before_current_instruction))) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWord 8 0x405100 4 (.sub (.add (.label "far") (.int64 4)) .before_current_instruction))) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWeak 8)) [.relro 0x405000 0x406000]
  -- An SSE load (`addsd far(%rip), %xmm0`), a symbolic immediate
  -- (`movq $far, %rax`), and 1- and 2-byte PC-relative words.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLInstr 8 (.avx .W64 .W128 (.addsd (.xmm .mm0) (.mem farRip))) 8)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLInstr 8 (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.label "far"))) false) 7)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLNarrow 1)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLNarrow 2)) [.relro 0x405000 0x406000]
  -- `far` as the first operand of a binary instruction (`cmpq $1,
  -- far(%rip)`), and as the right operand of a label difference
  -- (`.long counter - far`, a predicate-level expression: GNU `as`
  -- refuses it with `far` undefined in the unit).
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLInstr 8 (.regular .W64 .W64 (.cmp (.mem farRip) (.imm (.int64 1))) false) 8)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWord 8 0x405100 4 (.sub (.label "counter") (.label "far")))) [.relro 0x405000 0x406000]
  -- An object enclosing the whole range, and one straddling its end.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 0x1010 0x404ff8)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 2 0x405fff)) [.relro 0x405000 0x406000]
  -- Aliases: the one our units mention is refused; unmentioned, both pass.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLAlias 8 0x405100 true)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLAlias 8 0x405100 false)) []
  -- A function of size 0 our code calls is no object.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLHelper0 8)) []
  -- By its extent, not its start: one straddling the range's start is
  -- refused; one ending at the start, or starting at the end, is not.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 9 0x404ff8)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 8 0x404ff8)) []
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 8 0x406000)) []
  -- The last protected byte, and a one-byte object ending at the start.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 1 0x405fff)) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLMentioned 1 0x404fff)) []
  -- Mentioned only by a label plus an addend, or by a 4-byte word.
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWord 8 0x405100 8 (.add (.label "far") (.int64 4)))) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWord 8 0x405100 4 (.label "far"))) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWord 8 0x405108 8 (.sub (.label "far") (.int64 4)))) [.relro 0x405000 0x406000]
  run_tac expectEq (dynProblemsOf { copy5 with type := 6, offset := 0x405000, sym := 1 } far 0x405100 (relroSz := 0x1000) (L := farLWord 8 0x405100 4 (.add (.label "far") (.int64 4)))) [.relro 0x405000 0x406000]
  trivial

def biasSec : RawSection where
  name := ".data"
  addr := 0x403000
  size := 16
  write := true
  bytes := ⟨#[0, 0x20, 0x40, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0]⟩

def biasR : RawImage := { sections := [biasSec], symbols := [] }
def biasB : Nat := 0x555555554000

/-- **The loader's memory at a bias** (`Elf.dataByteAt`): at `β +
0x403000` the 8 bytes of `β + 0x402000` (the relative relocation's
field), at `β + 0x403008` the file's byte, nothing below `β`. -/
theorem pie_data_at_bias : True := by
  run_tac expectEq ((List.range 8).map fun i => Elf.dataByteAt biasR [(0x403000, 0x402000)] biasB (biasB + 0x403000 + i)) ((X86Asm.Encode.leBytes 8 (biasB + 0x402000)).map fun b => some b.toBitVec)
  run_tac expectEq (Elf.dataByteAt biasR [(0x403000, 0x402000)] biasB (biasB + 0x403008)) (some 7)
  run_tac expectEq (Elf.dataByteAt biasR [(0x403000, 0x402000)] biasB 0x403008) none
  run_tac expectEq (Elf.dataByteAt biasR [(0x403000, 0x402000)] 0 0x403001) (some 0x20)
  trivial

/-! ### Shared objects (PIC PR 4b): the relocation rules

docs/design/CODE-MODELS.md, section 10. -/

/-- `pieG` as a shared object: without its `PT_INTERP` and `PT_PHDR`, and
`DT_FLAGS_1` `DF_1_NOW` alone. -/
def sharedG : Elf.File :=
  let f := pieG
  let segments := f.segments.filter fun g => g.type != Elf.PT_INTERP && g.type != Elf.PT_PHDR
  { f with segments, header := { f.header with phnum := segments.length },
           dynamic := f.dynamic.map fun (t, v) => if t == 0x6ffffffb then (t, 1) else (t, v) }

/-- `dynSyms` with `labs` (the `R_X86_64_JUMP_SLOT`'s symbol) defined at
`0x400050`, in section 2, which holds it. -/
def defSlotSyms : List Elf.Symbol :=
  dynSyms.map fun d => if d.index == 1 then { d with shndx := 2, value := 0x400050 } else d

/-- `dynSyms` with its third entry (index 2, `environ`, which
`sharedF`'s relative relocation does not use) a second, defined `labs`:
the slot's own symbol stays undefined, and the table keeps the three
entries its 72 bytes hold. -/
def twinSlotSyms : List Elf.Symbol :=
  dynSyms.map fun d => if d.index == 2 then { d with name := "labs", value := 0x400050, size := 0, bind := 1, type := 2, shndx := 2 } else d

/-- `dynSyms` with its third entry a defined `twice`, which a second
`R_X86_64_JUMP_SLOT` names (`laterSlotRelocs`). -/
def laterSlotSyms : List Elf.Symbol :=
  dynSyms.map fun d => if d.index == 2 then { d with name := "twice", value := 0x400050, size := 0, bind := 1, type := 2, shndx := 2 } else d

/-- `sharedF`'s relocations with a second slot, for `twice`: a focused
test of the relocation loop (`dynamicErrors`), whose table size tags
still describe one slot. -/
def laterSlotRelocs : List Elf.RelocSection :=
  [{ index := 7, name := ".rela.plt", target := 3, relocs := [plt7, { plt7 with offset := 0x400108, sym := 2 }] },
   { index := 8, name := ".rela.dyn", target := 0, relocs := [rel8] }]

/-- An `R_X86_64_GLOB_DAT` for `environ`, which `dynSyms` defines. -/
def glob6 : Elf.Reloc := { offset := 0x400180, type := 6, sym := 2, addend := 0 }

/-- **A shared object's relocations**: an `R_X86_64_64` naming an object
the library defines is not a bias relocation (the executable's object
can preempt it), where in a PIE naming `pieG`'s qualifying global it is; an `R_X86_64_COPY` is refused,
where a PIE's passes; an `R_X86_64_JUMP_SLOT` for a name the library
defines is refused, where a PIE's is the PLT check's; and an initialiser
or finaliser tag may occur once, where an executable's may repeat.
The slot rule is by name: another `.dynsym` entry defining the slot's
name is refused too. -/
theorem shared_relocs : True := by
  run_tac expectEq ((sharedG).isShared, (sharedG).biasRelocs, (pieG).biasRelocs) (true, [], [(0x400180, 0x400184)])
  run_tac expectEq ((sharedG).selfObjects.size, (pieG).selfObjects.size) (0, 1)
  -- It is symbolic instead: the dynamic checks (`dynamicErrors`) accept
  -- it, and its field is a symbolic target (which the image check keeps off our pieces).
  run_tac expectEq (dynErr sharedG) none
  run_tac expectEq (((sharedG).symbolicTargets.contains (0x400180, 0x400188)), ((pieG).symbolicTargets.contains (0x400180, 0x400188))) (true, false)
  -- A protected (`STV_PROTECTED`) definition too.
  run_tac (expectEq (let g : Elf.File := { sharedG with dynsyms := (sharedG).dynsyms.map fun d => if d.index == 2 then { d with other := 3 } else d }
      (g.biasRelocs, g.symbolicTargets.contains (0x400180, 0x400188))) ([], true))
  run_tac expectEq (dynErr (sharedF (dynRel := copy5))) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
  run_tac (expectEq (dynErr (sharedF (dynRel := { copy5 with type := 16 })))
    (some (.dynReloc 8 0 "type 16 is not R_X86_64_64, _GLOB_DAT, _JUMP_SLOT or _RELATIVE (in a shared object)")))
  run_tac expectEq (dynErr (pieF)) none
  run_tac (expectEq (dynErr { sharedF with dynsyms := defSlotSyms })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac expectEq (dynErr { pieF with dynsyms := defSlotSyms }) none
  -- A later slot is checked too: the first (`labs`) is allowed, the
  -- second names `twice`, which the library defines. (Its field at
  -- `0x400108` is past `.got`: the name refusal comes first.)
  run_tac (expectEq (dynErr { sharedF with dynsyms := laterSlotSyms, dynRelocs := laterSlotRelocs })
    (some (.dynReloc 7 1 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- A twin of type `STT_NOTYPE`, and a slot whose own symbol is a
  -- defined local, count too.
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with type := 0 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedF with dynsyms := defSlotSyms.map fun d => if d.index == 1 then { d with bind := 0 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- `DT_RELACOUNT` in a shared object: over the relative relocation it
  -- passes; over a symbolic record, or past the table, it is refused.
  run_tac expectEq (dynErr (sharedF (tags := sharedTags ++ [(0x6ffffff9, 1)]))) none
  run_tac (expectEq (dynErr (sharedF (dynRel := glob6) (tags := sharedTags ++ [(0x6ffffff9, 1)])))
    (some (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)")))
  run_tac (expectEq (dynErr (sharedF (tags := sharedTags ++ [(0x6ffffff9, 2)])))
    (some (.dynamic "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE (or is not 0 in a non-PIE)")))
  -- A COPY first in its table, before another record; a COPY of a
  -- `STT_NOTYPE` symbol of 4 bytes.
  run_tac (expectEq (dynErr { sharedF with dynRelocs := (sharedF).dynRelocs.map fun rs =>
      if rs.index == 8 then { rs with relocs := [copy5, rel8] } else rs })
    (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object")))
  run_tac (expectEq (dynErr { sharedF (dynRel := copy5) with dynsyms := dynSyms.map fun d => if d.index == 2 then { d with type := 0, size := 4 } else d })
    (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object")))
  -- A defined slot first in its table, an undefined one after it.
  run_tac (expectEq (dynErr { sharedF with dynsyms := laterSlotSyms, dynRelocs := laterSlotRelocs.map fun rs => { rs with relocs := rs.relocs.reverse } })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- A COPY of a strong definition, its table before `DT_JMPREL`'s.
  run_tac do
    let g := sharedF (dynRel := copy5)
    let g : Elf.File := { g with dynsyms := g.dynsyms.map (fun d => if d.index == 2 then { d with bind := 1 } else d) }
    let g : Elf.File := { g with dynRelocs := g.dynRelocs.reverse }
    expectEq (dynErr g) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
  -- The slot's own defined symbol an object, or hidden.
  run_tac (expectEq (dynErr { sharedF with dynsyms := defSlotSyms.map fun d => if d.index == 1 then { d with type := 1 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedF with dynsyms := defSlotSyms.map fun d => if d.index == 1 then { d with other := 2 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- A repeated tag in a library with no relocation table.
  run_tac do
    let g := sharedF (tags := (sharedTags.filter fun (t, _) => ![2, 7, 8, 9, 20, 23].contains t) ++ [(12, 0x400050), (12, 0x400058)])
    let g : Elf.File := { g with dynRelocs := [] }
    expectEq (dynErr g) (some (.dynamic s!"dynamic tag {Elf.hex 12} more than once"))
  -- A COPY into a section of type `SHT_NOBITS`: the section type alone
  -- (the destination stays in the file-backed part of its load, which
  -- the reader's `rawSection` refuses as `nobitsInFile`).
  run_tac do
    let g := sharedF (dynRel := copy5)
    let g : Elf.File := { g with sections := g.sections.map fun x => if x.name == ".dynbss" then { x with type := 8 } else x }
    expectEq (dynErr g) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
  run_tac do
    -- Relocation and dynamic sections by their tags and type, not their
    -- names (the decoded table's and the section header's).
    let ren (f : Elf.File) : Elf.File :=
      { f with dynRelocs := f.dynRelocs.map fun rs => { rs with name := ".rela.foreign" },
               sections := f.sections.map fun x => if x.type == 4 then { x with name := ".rela.foreign" } else x }
    expectEq (dynErr (ren (sharedF (dynRel := copy5)))) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
    expectEq (dynErr (ren { sharedF with dynsyms := defSlotSyms }))
      (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
    let g := sharedF (tags := sharedTags ++ [(12, 0x400050), (12, 0x400058)])
    let g : Elf.File := { g with sections := g.sections.map fun x => if x.type == 6 then { x with name := ".dyn2" } else x }
    expectEq (dynErr g) (some (.dynamic s!"dynamic tag {Elf.hex 12} more than once"))
  -- The defined names from `SHT_DYNSYM` under another name; a COPY in a
  -- table whose `sh_info` names a section, a defined slot in one whose
  -- `sh_info` is 0; a COPY with no `DT_JMPREL` table, a defined slot with
  -- no `DT_RELA` table.
  run_tac do
    let g : Elf.File := { sharedF with dynsyms := defSlotSyms }
    let g : Elf.File := { g with sections := g.sections.map fun x => if x.type == 11 then { x with name := ".dsym" } else x }
    expectEq (dynErr g) (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
    let g := sharedF (dynRel := copy5)
    let g : Elf.File := { g with dynRelocs := g.dynRelocs.map fun rs => if rs.index == 8 then { rs with target := 6 } else rs }
    expectEq (dynErr g) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
    let g : Elf.File := { sharedF with dynsyms := defSlotSyms }
    let g : Elf.File := { g with dynRelocs := g.dynRelocs.map fun rs => if rs.index == 7 then { rs with target := 0 } else rs }
    expectEq (dynErr g) (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
    let g := sharedF (dynRel := copy5) (tags := sharedTags.filter fun (t, _) => ![2, 20, 23].contains t)
    let g : Elf.File := { g with dynRelocs := g.dynRelocs.filter (·.index == 8) }
    expectEq (dynErr g) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
    let g := sharedF (tags := sharedTags.filter fun (t, _) => ![7, 8, 9].contains t)
    let g : Elf.File := { g with dynsyms := defSlotSyms, dynRelocs := g.dynRelocs.filter (·.index == 7) }
    expectEq (dynErr g) (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
  -- Middles: a COPY between two records; a defined slot between two
  -- undefined ones; a table between two empty relocation sections (on the null section); the
  -- slot's name defined between two other definitions; a 16-byte COPY.
  run_tac do
    let g : Elf.File := { sharedF with dynRelocs := (sharedF).dynRelocs.map fun rs => if rs.index == 8 then { rs with relocs := [rel8, copy5, glob6] } else rs }
    expectEq (dynErr g) (some (.dynReloc 8 1 "R_X86_64_COPY in a shared object"))
    let three := [plt7, { plt7 with offset := 0x400108, sym := 2 }, { plt7 with offset := 0x400110 }]
    let g : Elf.File := { sharedF with dynsyms := laterSlotSyms, dynRelocs := (sharedF).dynRelocs.map fun rs => if rs.index == 7 then { rs with relocs := three } else rs }
    expectEq (dynErr g) (some (.dynReloc 7 1 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
    let pad (f : Elf.File) : Elf.File :=
      { f with dynRelocs := [{ index := 0, name := ".rela.a", target := 0, relocs := [] }] ++ f.dynRelocs ++ [{ index := 0, name := ".rela.b", target := 0, relocs := [] }] }
    expectEq (dynErr (pad (sharedF (dynRel := copy5)))) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
    expectEq (dynErr (pad { sharedF with dynsyms := defSlotSyms }))
      (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
    let defd (i : Nat) (n : String) : Elf.Symbol := { index := i, name := n, value := 0x400050, size := 0, bind := 1, type := 2, shndx := 2 }
    let g : Elf.File := { sharedF with dynsyms := dynSyms.take 2 ++ [defd 2 "a", defd 3 "labs", defd 4 "b"] }
    expectEq (dynErr g) (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
    let g : Elf.File := { sharedF (dynRel := copy5) with dynsyms := dynSyms.map fun d => if d.index == 2 then { d with size := 16 } else d }
    expectEq (dynErr g) (some (.dynReloc 8 0 "R_X86_64_COPY in a shared object"))
  -- A versioned definition (version index 2) of the slot's name.
  run_tac do
    let f := pieG (bytes := lkBytes (glast := envHash ||| 1) (bloomw := envBloom) (versym := [0, 1, 2]))
    let segments := f.segments.filter fun g => g.type != Elf.PT_INTERP && g.type != Elf.PT_PHDR
    let g : Elf.File := { f with segments, header := { f.header with phnum := segments.length } }
    let g : Elf.File := { g with dynamic := g.dynamic.map fun (t, v) => if t == 0x6ffffffb then (t, 1) else (t, v) }
    let g : Elf.File := { g with dynsyms := g.dynsyms.map fun d => if d.index == 2 then { d with name := "labs" } else d }
    expectEq (dynErr g) (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines"))
  -- An `ET_EXEC`'s defined slot is not this rule's.
  run_tac expectEq (dynErr { dynF with dynsyms := defSlotSyms }) none
  -- A COPY after a relative relocation is refused at its index (its
  -- field at `0x400188` is past `.dynbss`: the COPY refusal comes first).
  run_tac (expectEq (dynErr { sharedF with dynRelocs := (sharedF).dynRelocs.map fun rs =>
      if rs.index == 8 then { rs with relocs := [rel8, { copy5 with offset := 0x400188 }] } else rs })
    (some (.dynReloc 8 1 "R_X86_64_COPY in a shared object")))
  -- An object twin, and an absolute one, count too.
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with type := 1 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with shndx := Elf.SHN_ABS, value := 0 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- An `STT_COMMON` twin, and a `STB_GNU_UNIQUE` object twin, count too.
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with type := 5 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with type := 1, bind := Elf.STB_GNU_UNIQUE } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- A weak, and a hidden, definition of the name count too.
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with bind := 2 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with other := 2 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- An `R_X86_64_GLOB_DAT` naming a definition of the library passes,
  -- its field symbolic.
  run_tac expectEq (dynErr (sharedF (dynRel := glob6))) none
  run_tac expectEq ((sharedF (dynRel := glob6)).symbolicTargets.contains (0x400180, 0x400188)) true
  -- Name-wide: another entry of `.dynsym` defining the slot's name.
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- Whatever the slot's own symbol's type or binding (`STT_NOTYPE`, weak).
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 1 then { d with type := 0 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 1 then { d with bind := 2 } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- The definition before the undefined entry the slot names.
  run_tac (expectEq (dynErr { sharedF with
      dynsyms := dynSyms.map (fun d => if d.index == 1 then { d with shndx := 2, value := 0x400050 }
        else if d.index == 2 then { d with name := "labs", value := 0, size := 0, bind := 1, type := 2, shndx := 0 } else d),
      dynRelocs := (sharedF).dynRelocs.map fun rs => { rs with relocs := rs.relocs.map fun r => if r.type == 7 then { r with sym := 2 } else r } })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  -- Two undefined entries of the name pass.
  run_tac expectEq (dynErr { sharedF with dynsyms := twinSlotSyms.map fun d => if d.index == 2 then { d with shndx := 0, value := 0 } else d }) none
  -- Across versions: in `sharedG`, the slot's `labs` has version index
  -- 2 (a needed version) and a defined twin index 1.
  run_tac (expectEq (dynErr { sharedG with dynsyms := (sharedG).dynsyms.map fun d => if d.index == 2 then { d with name := "labs" } else d })
    (some (.dynReloc 7 0 "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines")))
  run_tac (expectEq (dynErr { sharedG with dynsyms := (sharedG).dynsyms.map fun d => if d.index == 2 then { d with name := "labs", shndx := 0, value := 0 } else d })
    none)
  -- Each of the six tags, repeated with two different values and with
  -- the same value.
  run_tac do
    for t in [12, 13, 25, 26, 27, 28] do
      for v in [0x400058, 0x400050, 0] do
        expectEq (dynErr (sharedF (tags := sharedTags ++ [(t, 0x400050), (t, v)])))
          (some (.dynamic s!"dynamic tag {Elf.hex t} more than once"))
        -- The first occurrence the table's first record.
        expectEq (dynErr (sharedF (tags := [(t, 0x400050)] ++ sharedTags ++ [(t, v)])))
          (some (.dynamic s!"dynamic tag {Elf.hex t} more than once"))
        -- A first value 0.
        expectEq (dynErr (sharedF (tags := sharedTags ++ [(t, 0), (t, v)])))
          (some (.dynamic s!"dynamic tag {Elf.hex t} more than once"))
        -- Not adjacent: another of the six between the repetitions.
        expectEq (dynErr (sharedF (tags := sharedTags ++ [(t, 0x400050), (if t == 12 then 13 else 12, 0x400060), (t, v)])))
          (some (.dynamic s!"dynamic tag {Elf.hex t} more than once"))
        -- Three times.
        expectEq (dynErr (sharedF (tags := sharedTags ++ [(t, 0x400050), (t, v), (t, v)])))
          (some (.dynamic s!"dynamic tag {Elf.hex t} more than once"))
  run_tac expectEq (dynErr (sharedF (tags := sharedTags ++ [(12, 0x400050), (13, 0x400050)]))) none
  -- An executable's may repeat, each of the six, in a PIE and in a
  -- dynamically linked `ET_EXEC`.
  run_tac do
    for t in [12, 13, 25, 26, 27, 28] do
      for v in [0x400058, 0x400050] do
        expectEq (dynErr (pieF (tags := pieTags ++ [(t, 0x400050), (t, v)]))) none
        expectEq (dynErr (dynF (tags := dynTagsOk ++ [(t, 0x400050), (t, v)]))) none
  trivial

/-! ### Foreign thread-local storage

`tlsF`: the small static executable (`elf`) as a link with another
object's TLS: `.data` is `.tdata` (`SHF_TLS`), the initialization image
of a `PT_TLS` (program header 2, `[0x401200, 0x401208)` from file offset
`0x200`, `p_memsz` 16, `p_align` 8); `.tbss` (section 7, 8 bytes) at
`0x401208` in its zero-filled tail, where `ld` also puts the next
section, here `.bss`; `x` is a thread-local symbol of `.tbss` (its value
8, an offset in the TLS block), and `.data`'s symbols thread-local
symbols of `.tdata`. -/

def tlsSeg : Elf.Segment :=
  { index := 2, type := 7, flags := 4, offset := 0x200, vaddr := 0x401200, filesz := 8, memsz := 16, align := 8 }

def tbssSec : Elf.Section :=
  { ImageTests.sec0 with index := 7, name := ".tbss", type := 8, flags := 0x403, addr := 0x401208, offset := 0x208, size := 8 }

def tlsF (g : Elf.Segment := tlsSeg) (tdataFlags : Nat := 0x403) (extra : List Elf.Segment := [])
    (tbss : Elf.Section → Elf.Section := id) (sp : Spec := {}) (xAt : Option Nat := some 8)
    (withTbss : Bool := true) : Elf.File :=
  match Elf.parse (elf sp) with
  | .ok f =>
    { f with
      header := { f.header with phnum := 3 + extra.length }
      segments := f.segments ++ [g] ++ extra
      sections := f.sections.map (fun s => if s.index == 2 then { s with name := ".tdata", flags := tdataFlags } else s) ++
        (if withTbss then [tbss tbssSec] else [])
      symbols := (f.symbols.filter fun y => y.name != "x" || xAt.isSome).map fun y =>
        if y.name == "x" then { y with type := 6, value := xAt.getD 8, shndx := 7 }
        else if y.shndx == 2 && tdataFlags &&& 0x400 != 0 then { y with type := 6, value := y.value - 0x401200 } else y }
  | .error _ => dynF

def tlsView (f : Elf.File) : Except Elf.Error (List (String × Nat × Nat × Bool × Bool × Bool) × List RawSym) := do
  let R ← f.toRawImage
  pure (R.sections.map (fun s => (s.name, s.addr, s.size, s.write, s.exec, s.nobits)), R.symbols)

def tlsErr (f : Elf.File) : Option Elf.Error :=
  match tlsView f with | .error e => some e | .ok _ => none

/-- `tlsF` with `x` at the reserved index `SHN_ABS` (`0xfff1`), and a
thread-local section at that position of the section table. -/
def tlsAbsF : Elf.File :=
  let f := tlsF
  let pad := (List.range (0xfff1 - 8)).map fun i => ({ ImageTests.sec0 with index := 8 + i } : Elf.Section)
  { f with
    symbols := f.symbols.map (fun y => if y.name == "x" then { y with shndx := 0xfff1 } else y)
    sections := f.sections ++ pad ++ [{ tbssSec with index := 0xfff1, size := 0 }] }

/-- `tlsF` with its `.tdata` named `my_tls` (`sec`, to keep another
name) and `x`
the `STT_NOTYPE` symbol `n` of size 0 at `v` in it (or in section
`idx`). -/
def tlsBoundF (n : String) (v : Nat) (sec : String := "my_tls") (idx : Nat := 2) : Elf.File :=
  { tlsF with
    sections := tlsF.sections.map fun s => if s.index == 2 then { s with name := sec } else s
    symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with name := n, type := 0, shndx := idx, value := v, size := 0 } else y }

/-- `tlsErrors`'s refusal alone (before the rest of `toRawImage`). -/
def tlsOnlyErr (f : Elf.File) : Option Elf.Error :=
  match f.tlsErrors with | .error e => some e | .ok _ => none

/-- `tlsF` with nine program headers from offset 64 (their file bytes reach
the initialization image's; `AT_PHDR`, in the first segment, does not). -/
def tlsPhdrF : Elf.File := { tlsF with header := { tlsF.header with phnum := 9 } }

/-- `tlsF` with its initialization image at file offset `0x10` (in the ELF
header), mapped by the first segment, made read-only; `.data` not
thread-local, `.tbss` in the tail at `0x400018`. -/
def tlsEhdrF : Elf.File :=
  let f := tlsF { tlsSeg with offset := 0x10, vaddr := 0x400010, filesz := 8, memsz := 16 } (tdataFlags := 3)
    (tbss := fun s => { s with addr := 0x400018 })
  { f with segments := f.segments.map fun g => if g.index == 0 then { g with flags := 4 } else g }

/-- An empty initialization image at 0x401204, inside `.data` (not
thread-local), with `loc` across that address. -/
def tlsEmptyLocF : Elf.File :=
  let f := tlsF { tlsSeg with filesz := 0, memsz := 4, vaddr := 0x401204, offset := 0x204, align := 4 } (tdataFlags := 3)
    (tbss := fun s => { s with addr := 0x401204, size := 4 }) (xAt := some 0)
  { f with symbols := f.symbols.map fun y => if y.name == "loc" then { y with value := 0x401202 } else y }

/-- The loader's view of `tlsF`: `.tdata` a section like `.data` was,
`.tbss` left out (so its addresses, `.bss`'s, are no overlap), the
thread-local `x` no symbol (its value is no address). -/
theorem tls_ok : True := by
  run_tac (expectEq ((tlsView (tlsF)).toOption)
    (some ([(".text", 0x400100, 4, false, true, false), (".tdata", 0x401200, 8, true, false, false),
      (".bss", 0x401208, 8, true, false, true)], [{ name := "main", value := 0x400100, size := 4, func := true, obj := false }])))
  -- No thread-local symbol, local ones included, is left for placement.
  run_tac expectEq ((tlsF.symbols.any (·.type == 6)), (tlsF.definedSymbols.any (·.type == 6))) (true, false)
  -- An empty initialization image, and `p_align` 1; one at an address
  -- inside `.tdata` (not thread-local), which it, and `loc` across it,
  -- do not meet. (`x` at offset 0 of the block, which is `.tbss`.)
  run_tac expectEq (tlsErr (tlsF { tlsSeg with filesz := 0, memsz := 8, vaddr := 0x401208, offset := 0x208, align := 1 } (tdataFlags := 3) (xAt := some 0))) none
  run_tac expectEq (tlsErr tlsEmptyLocF) none
  -- An empty one outside every loadable segment (a `.tbss` alone).
  run_tac expectEq (tlsErr (tlsF { tlsSeg with filesz := 0, memsz := 8, vaddr := 0x500000, offset := 0x500000 } (tdataFlags := 3)
    (tbss := fun s => { s with addr := 0x500000 }) (xAt := some 0))) none
  trivial

/-- At most one `PT_TLS`. -/
theorem tls_two : True := by
  run_tac expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3 }]))) (some (.badSegment 3 "a second PT_TLS (the first is program header 2)"))
  trivial

theorem tls_filesz : True := by
  run_tac expectEq (tlsErr (tlsF { tlsSeg with memsz := 4 })) (some (.badSegment 2 "PT_TLS: p_filesz exceeds p_memsz"))
  trivial

/-- `p_align` not a power of two (0 included), or `p_vaddr` and
`p_offset` not congruent modulo it (congruent but not multiples of it,
which the gABI's rule admits, passes, also as the parser reads the
program header from the file). -/
theorem tls_align : True := by
  run_tac expectEq (tlsErr (tlsF { tlsSeg with align := 24 })) (some (.badSegment 2 "PT_TLS: p_align 24 is not a power of two"))
  run_tac expectEq (tlsErr (tlsF { tlsSeg with align := 0 })) (some (.badSegment 2 "PT_TLS: p_align 0 is not a power of two"))
  run_tac expectEq (tlsErr (tlsF { tlsSeg with align := 0x1000 })) none
  -- The same header (residue 0x200 modulo 0x1000) as `parseSegment` reads
  -- it from its 56 bytes.
  run_tac (expectEq ((Elf.parseSegment ⟨(List.replicate 112 0 ++ phdr 7 4 0x200 0x401200 8 16).toArray⟩ { tlsF.header with phoff := 0 } 2).toOption.map
      fun g => (g.align, tlsErr (tlsF g))) (some (0x1000, none)))
  run_tac expectEq (tlsErr (tlsF { tlsSeg with offset := 0x204 })) (some (.badSegment 2 "PT_TLS: p_vaddr 0x401200 and p_offset 0x204 are not congruent modulo p_align 8"))
  run_tac (expectEq (tlsErr (tlsF { tlsSeg with filesz := 0, memsz := 8, vaddr := 0x401208, offset := 0x20c } (tdataFlags := 3)))
    (some (.badSegment 2 "PT_TLS: p_vaddr 0x401208 and p_offset 0x20c are not congruent modulo p_align 8")))
  -- `.tdata`'s `sh_addralign` as the parser reads it from the file (16,
  -- more than `p_align`).
  run_tac expectEq (tlsErr (tlsF (sp := { dataAlign := 16 }))) (some (.badSection 2 "thread-local section .tdata: its alignment 16 is not met in PT_TLS (p_align 8)"))
  -- Above the profile: `p_align` or `p_memsz` beyond `2 ^ 47`.
  run_tac expectEq (tlsErr (tlsF { tlsSeg with align := 2 ^ 48 })) (some (.badSegment 2 "PT_TLS: p_align 0x1000000000000 is above 0x800000000000"))
  run_tac expectEq (tlsErr (tlsF { tlsSeg with memsz := 2 ^ 47 + 16 })) (some (.badSegment 2 "PT_TLS: p_memsz 0x800000000010 is above 0x800000000000"))
  -- The accepted endpoints: `p_memsz` `2 ^ 47`, and `p_filesz = p_memsz`
  -- (no zero-filled tail: an empty `.tbss` at its end, or none).
  run_tac expectEq (tlsErr (tlsF { tlsSeg with memsz := 2 ^ 47 })) none
  run_tac expectEq (tlsErr (tlsF { tlsSeg with memsz := 8 } (tbss := fun s => { s with size := 0 }) (xAt := none))) none
  run_tac expectEq (tlsErr (tlsF { tlsSeg with memsz := 8 } (withTbss := false) (xAt := none))) none
  -- A thread-local section asking for more than `p_align`, or whose
  -- address does not meet its alignment.
  run_tac expectEq (tlsErr (tlsF (tbss := fun s => { s with align := 16 }))) (some (.badSection 7 "thread-local section .tbss: its alignment 16 is not met in PT_TLS (p_align 8)"))
  run_tac expectEq (tlsErr (tlsF (tbss := fun s => { s with addr := 0x40120c, size := 4, align := 8 }))) (some (.badSection 7 "thread-local section .tbss: its alignment 8 is not met in PT_TLS (p_align 8)"))
  run_tac expectEq (tlsErr (tlsF (tbss := fun s => { s with addr := 0x40120c, size := 3, align := 3 }))) (some (.badSection 7 "thread-local section .tbss: sh_addralign 3 is not 0 or a power of two"))
  -- A nonempty initialization image at 0.
  run_tac expectEq (tlsErr (tlsF { tlsSeg with vaddr := 0, offset := 0, filesz := 8, memsz := 8 })) (some (.badSegment 2 "PT_TLS: a nonempty initialization image at address 0"))
  trivial

/-- The initialization image is the file's bytes a readable loadable
segment maps at `p_vaddr`: not at another file offset, nor past the
segment's file part (into `.bss`), nor in an unreadable segment. -/
theorem tls_mapped : True := by
  run_tac expectEq (tlsErr (tlsF { tlsSeg with offset := 0x208 })) (some (.badSegment 2 "PT_TLS: its initialization image [0x401200, 0x401208) is not mapped from the file, readable, at p_vaddr by one loadable segment"))
  run_tac expectEq (tlsErr (tlsF { tlsSeg with filesz := 16 })) (some (.badSegment 2 "PT_TLS: its initialization image [0x401200, 0x401210) is not mapped from the file, readable, at p_vaddr by one loadable segment"))
  run_tac (expectEq (tlsErr (let f := tlsF; { f with segments := f.segments.map fun g => if g.index == 1 then { g with flags := 2 } else g }))
    (some (.badSegment 2 "PT_TLS: its initialization image [0x401200, 0x401208) is not mapped from the file, readable, at p_vaddr by one loadable segment")))
  -- Mapped by an executable segment, `SHF_EXECINSTR` clear.
  run_tac (expectEq (tlsErr (let f := tlsF; { f with segments := f.segments.map fun g => if g.index == 1 then { g with flags := 7 } else g }))
    (some (.badSegment 2 "PT_TLS: its initialization image [0x401200, 0x401208) is in the executable loadable segment 1 (PF_X)")))
  trivial

/-- Every thread-local section inside `PT_TLS`: `.tdata` in the
initialization image, `.tbss` in the zero-filled tail; none without a
`PT_TLS`. -/
theorem tls_inside : True := by
  run_tac expectEq (tlsErr (tlsF { tlsSeg with filesz := 4 })) (some (.badSection 2 "thread-local section .tdata is not inside PT_TLS's initialization image [0x401200, 0x401204)"))
  run_tac expectEq (tlsErr (tlsF { tlsSeg with memsz := 12 })) (some (.badSection 7 "thread-local SHT_NOBITS section .tbss is not inside PT_TLS's zero-filled tail [0x401208, 0x40120c)"))
  run_tac expectEq (tlsErr (tlsF (tbss := fun s => { s with addr := 0x401200 }))) (some (.badSection 7 "thread-local SHT_NOBITS section .tbss is not inside PT_TLS's zero-filled tail [0x401208, 0x401210)"))
  run_tac (expectEq (tlsErr (let f := tlsF; { f with segments := f.segments.filter (·.type != 7), header := { f.header with phnum := 2 } }))
    (some (.badSection 2 "thread-local section .tdata without a PT_TLS segment")))
  -- `.tdata` at another file offset than `PT_TLS` maps to its address.
  run_tac (expectEq (tlsErr { tlsF with sections := tlsF.sections.map fun s => if s.index == 2 then { s with offset := 0x208 } else s })
    (some (.badSection 2 "thread-local section .tdata: its file offset 0x208 is not the one PT_TLS maps to its address")))
  -- A thread-local symbol at `SHN_ABS` (GNU ld's absolute alias, a TLS
  -- offset) passes, and an ordinary one there is not taken for a
  -- symbol of the thread-local section at that position of the table.
  run_tac expectEq (tlsErr tlsAbsF) none
  run_tac (expectEq (({ tlsAbsF with symbols := tlsAbsF.symbols.map fun y => if y.name == "x" then { y with type := 1 } else y } : Elf.File).tlsErrors.toOption)
    (some ()))
  -- An ordinary symbol in a thread-local section, which has no storage
  -- in the image.
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 1 } else y })
    (some (.badSymbol 3 "symbol x is defined in a thread-local section but is not STT_TLS")))
  -- A thread-local symbol defined outside a thread-local section.
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with shndx := 1 } else y })
    (some (.badSymbol 3 "thread-local symbol x is not defined in a thread-local section")))
  run_tac (expectEq (tlsErr { tlsF with dynsyms := [{ index := 1, name := "d", bind := 1, type := 1, shndx := 7, value := 0x401208, size := 8 }] })
    (some (.dynamic "dynamic symbol d (entry 1) is defined in a thread-local section but is not STT_TLS")))
  -- No field the check reads (a GOT slot's lazy stub address) is read
  -- from a thread-local section.
  run_tac expectEq (tlsF.readAddr 0x401200 8) none
  run_tac expectEq ((tlsF (tdataFlags := 3)).readAddr 0x401200 8).isSome true
  -- `SHF_TLS` without `SHF_ALLOC`.
  run_tac expectEq (tlsErr (tlsF (tbss := fun s => { s with flags := 0x401 }))) (some (.badSection 7 "thread-local section .tbss is not allocated (SHF_ALLOC)"))
  trivial

/-- No other section meets the initialization image: `.tdata` without
`SHF_TLS`, or a section without it (`.tbss` with its flag cleared) at
its last 4 bytes. -/
theorem tls_meets : True := by
  -- An empty metadata range (`DT_RELA` with `DT_RELASZ` 0) inside the
  -- image meets nothing.
  run_tac expectEq (tlsErr { tlsF with dynamic := [(7, 0x401204), (8, 0)] }) none
  -- The initialization image over the program-header table, which the
  -- loader reads at `AT_PHDR` (`File.loaderMeta`).
  -- (The first segment made read-only, so that its `PF_X` is not the reason.)
  run_tac (expectEq (tlsErr (let f := tlsF { tlsSeg with vaddr := 0x400040, offset := 0x40, filesz := 8, memsz := 8 }; { f with segments := f.segments.map fun g => if g.index == 0 then { g with flags := 4 } else g }))
    (some (.badSegment 2 "PT_TLS: its initialization image [0x400040, 0x400048) meets the dynamic loader's metadata")))
  -- The interpreter's name over it, read for its `p_filesz` bytes though
  -- `p_memsz` says 0; but not a `p_memsz` tail past the name.
  run_tac (expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3, type := 3, filesz := 8, memsz := 0 }])))
    (some (.badSegment 2 "PT_TLS: its initialization image [0x401200, 0x401208) meets the dynamic loader's metadata")))
  run_tac (expectEq ((tlsF (extra := [{ tlsSeg with index := 3, type := 3, vaddr := 0x4011f8, offset := 0x1f8, filesz := 8, memsz := 16 }])).tlsErrors.toOption)
    (some ()))
  run_tac expectEq (tlsErr (tlsF (tdataFlags := 3))) (some (.badSection 2 "section .tdata meets PT_TLS's initialization image [0x401200, 0x401208)"))
  run_tac expectEq (tlsErr (tlsF (tbss := fun s => { s with flags := 3, addr := 0x401204, size := 4 }))) (some (.badSection 7 "section .tbss meets PT_TLS's initialization image [0x401200, 0x401208)"))
  -- By file offset: the section-header and program-header tables, a
  -- section's contents (unallocated, at another address), and a program
  -- header's bytes (a note), by offset or by address.
  run_tac (expectEq (tlsErr { tlsF with header := { tlsF.header with shoff := 0x204 } })
    (some (.badSegment 2 "PT_TLS: its initialization image's file bytes [0x200, 0x208) meet the file header or a header table")))
  -- The program-header table's file bytes (nine entries from offset 64),
  -- whose address (`AT_PHDR`, in the first segment) is elsewhere.
  run_tac (expectEq (tlsOnlyErr tlsPhdrF)
    (some (.badSegment 2 "PT_TLS: its initialization image's file bytes [0x200, 0x208) meet the file header or a header table")))
  -- The ELF header's: an image at file offset 0x10, in a first segment
  -- made read-only.
  run_tac (expectEq (tlsOnlyErr tlsEhdrF)
    (some (.badSegment 2 "PT_TLS: its initialization image's file bytes [0x10, 0x18) meet the file header or a header table")))
  run_tac (expectEq (tlsErr { tlsF with sections := tlsF.sections ++ [{ ImageTests.sec0 with index := 8, name := ".alias", type := 1, offset := 0x204, size := 4 }] })
    (some (.badSection 8 "section .alias's file bytes meet PT_TLS's initialization image at file offsets [0x200, 0x208)")))
  run_tac (expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3, type := 4, vaddr := 0x500000, offset := 0x204, filesz := 4, memsz := 4 }])))
    (some (.badSegment 3 "its bytes meet PT_TLS's initialization image [0x401200, 0x401208) (program header 2)")))
  run_tac (expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3, type := 0x6474e553, vaddr := 0x401204, offset := 0x900, filesz := 4, memsz := 4 }])))
    (some (.badSegment 3 "its bytes meet PT_TLS's initialization image [0x401200, 0x401208) (program header 2)")))
  -- Empty ranges inside it meet nothing: an allocated section, a note.
  run_tac expectEq (tlsOnlyErr { tlsF with sections := tlsF.sections ++ [{ ImageTests.sec0 with index := 8, name := ".e", type := 1, flags := 2, addr := 0x401204, offset := 0x204, size := 0 }] }) none
  run_tac expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3, type := 4, vaddr := 0x401204, offset := 0x204, filesz := 0, memsz := 0 }]))) none
  -- An allocated `SHT_NULL` entry with contents is no exception.
  run_tac (expectEq (tlsOnlyErr { tlsF with sections := tlsF.sections ++ [{ ImageTests.sec0 with index := 8, name := ".null", type := 0, flags := 2, addr := 0x500000, offset := 0x204, size := 4 }] })
    (some (.badSection 8 "section .null's file bytes meet PT_TLS's initialization image at file offsets [0x200, 0x208)")))
  -- A second loadable segment mapping its file bytes at another address
  -- (where the interpreter's name, read by address, could be).
  run_tac (expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3, type := 1, flags := 4, vaddr := 0x500200, offset := 0x200, filesz := 8, memsz := 8 }])))
    (some (.badSegment 3 "loadable segment 3 maps PT_TLS's initialization image's file bytes [0x200, 0x208) at another address")))
  -- `PT_GNU_RELRO` over it (as `ld` lays it out) reads none of its bytes.
  run_tac expectEq (tlsErr (tlsF (extra := [{ tlsSeg with index := 3, type := 0x6474e552, filesz := 8, memsz := 8 }]))) none
  trivial

/-- No symbol the view keeps labels bytes of the initialization image,
whatever its section index; no ordinary symbol of the dynamic table is in
a thread-local section, a section symbol included. -/
theorem tls_sym_value : True := by
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 1, shndx := 0xfff1, value := 0x401204, size := 4 } else y })
    (some (.badSymbol 3 "symbol x labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  -- Size 0 at its first byte (taken as one byte), in either table.
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 1, shndx := 0xfff1, value := 0x401200, size := 0 } else y })
    (some (.badSymbol 3 "symbol x labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  run_tac (expectEq (tlsErr { tlsF with dynsyms := [{ index := 1, name := "d", bind := 1, type := 1, shndx := 0xfff1, value := 0x401200, size := 0 }] })
    (some (.dynamic "dynamic symbol d (entry 1) labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  -- GNU ld's bounds of a thread-local section, `__start_S` and
  -- `__stop_S`, pass (and are left out of the view); a symbol of that
  -- name elsewhere in the section is an ordinary one.
  run_tac (expectEq ([("__start_my_tls", 0x401200), ("__stop_my_tls", 0x401208)].map fun (n, v) =>
      (tlsView (tlsBoundF n v)).toOption.map (·.2.map (·.name)))
    [some ["main"], some ["main"]])
  run_tac (expectEq (tlsErr (tlsBoundF "__stop_my_tls" 0x401204))
    (some (.badSymbol 3 "symbol __stop_my_tls is defined in a thread-local section but is not STT_TLS")))
  run_tac (expectEq (tlsErr (tlsBoundF "__start_my_tls" 0x401204))
    (some (.badSymbol 3 "symbol __start_my_tls is defined in a thread-local section but is not STT_TLS")))
  -- GNU ld's default script's `__tdata_start`, at `.tdata`'s first
  -- address, passes too; elsewhere in it, it is an ordinary symbol.
  run_tac (expectEq ((tlsView (tlsBoundF "__tdata_start" 0x401200 ".tdata")).toOption.map (·.2.map (·.name)))
    (some ["main"]))
  -- In the dynamic table too (`--export-dynamic-symbol` exports GNU ld's
  -- protected `__start_S`): left out; an ordinary symbol there is refused.
  run_tac (expectEq ((tlsView { tlsBoundF "__start_my_tls" 0x401200 with dynsyms := [{ index := 1, name := "__start_my_tls", bind := 1, type := 0, shndx := 2, value := 0x401200, size := 0 }] }).toOption.map (·.2.map (·.name)))
    (some ["main"]))
  run_tac (expectEq (tlsErr { tlsBoundF "__start_my_tls" 0x401200 with dynsyms := [{ index := 1, name := "__start_my_tls", bind := 1, type := 0, shndx := 2, value := 0x401204, size := 0 }] })
    (some (.dynamic "dynamic symbol __start_my_tls (entry 1) is defined in a thread-local section but is not STT_TLS")))
  run_tac (expectEq (tlsErr (tlsBoundF "__tdata_start" 0x401204 ".tdata"))
    (some (.badSymbol 3 "symbol __tdata_start is defined in a thread-local section but is not STT_TLS")))
  -- Under another section's index: at `p_vaddr` it is the marker,
  -- elsewhere an ordinary symbol.
  run_tac (expectEq ((tlsView (tlsBoundF "__tdata_start" 0x401200 ".tdata" 1)).toOption.map (·.2.map (·.name)))
    (some ["main"]))
  run_tac (expectEq (tlsErr (tlsBoundF "__tdata_start" 0x401204 ".tdata" 1))
    (some (.badSymbol 3 "symbol __tdata_start labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  -- GNU ld's bounds of an empty array outside an output section, with a
  -- thread-local section's index: after a `.tdata`, at a `.tbss`'s start.
  run_tac (expectEq ([(2, 0x401208), (7, 0x401208)].map fun (i, v) =>
      (tlsView (tlsBoundF "__preinit_array_start" v ".tdata" i)).toOption.map (·.2.map (·.name)))
    [some ["main"], some ["main"]])
  run_tac (expectEq (tlsErr (tlsBoundF "__init_array_end" 0x401204 ".tdata"))
    (some (.badSymbol 3 "symbol __init_array_end is defined in a thread-local section but is not STT_TLS")))
  -- A size-0 symbol at the end of its own section where the image
  -- starts (`__stop_S`, `etext`, a zero-length array; here an empty
  -- section's) is a marker; at `p_vaddr` under a section that does not
  -- end there, it labels the image.
  run_tac (expectEq ([0, 1].map fun t =>
      (tlsView { tlsF with
        sections := tlsF.sections ++ [{ ImageTests.sec0 with index := 8, name := ".eh_frame", type := 1, flags := 2, addr := 0x401200, offset := 0x200, size := 0 }]
        symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := t, shndx := 8, value := 0x401200, size := 0 } else y }).toOption.map (·.2.map (·.name)))
    [some ["main"], some ["main"]])
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 0, shndx := 1, value := 0x401200, size := 0 } else y })
    (some (.badSymbol 3 "symbol x labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  -- The bounds of an empty section ld dropped, under a thread-local
  -- section's index at its end; elsewhere in it, ordinary symbols.
  run_tac (expectEq (["__start_before_tls", "__stop_before_tls"].map fun n =>
      ((tlsView (tlsBoundF n 0x401208 ".tdata")).toOption.map (·.2.map (·.name)), tlsErr (tlsBoundF n 0x401204 ".tdata")))
    (["__start_before_tls", "__stop_before_tls"].map fun n =>
      (some ["main"], some (.badSymbol 3 s!"symbol {n} is defined in a thread-local section but is not STT_TLS"))))
  -- A thread-local symbol of size 0 (GCC's zero-length array) in
  -- another section.
  run_tac expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with shndx := 1, size := 0 } else y }) none
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with shndx := 1, size := 4 } else y })
    (some (.badSymbol 3 "thread-local symbol x is not defined in a thread-local section")))
  -- A thread-local dynamic definition's value is an offset: not taken as
  -- an address in the image (`dynamicErrors` refuses it as thread-local).
  run_tac expectEq (tlsOnlyErr { tlsF with dynsyms := [{ index := 1, name := "z", bind := 1, type := 6, shndx := 7, value := 0x401200, size := 4 }] }) none
  -- Entering it from below; ending where it starts (no byte of it).
  run_tac (expectEq (tlsErr { tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 1, shndx := 0xfff1, value := 0x4011fc, size := 8 } else y })
    (some (.badSymbol 3 "symbol x labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  run_tac expectEq (({ tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 1, shndx := 0xfff1, value := 0x4011f8, size := 8 } else y } : Elf.File).tlsErrors.toOption) (some ())
  run_tac (expectEq (tlsErr { tlsF with dynsyms := [{ index := 1, name := "d", bind := 1, type := 1, shndx := 0xfff1, value := 0x4011fc, size := 8 }] })
    (some (.dynamic "dynamic symbol d (entry 1) labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  -- Just past it, size 0: no byte of it.
  run_tac expectEq (({ tlsF with symbols := tlsF.symbols.map fun y => if y.name == "x" then { y with type := 1, shndx := 0xfff1, value := 0x401208, size := 0 } else y } : Elf.File).tlsErrors.toOption) (some ())
  run_tac (expectEq (tlsErr { tlsF with dynsyms := [{ index := 1, name := "d", bind := 1, type := 1, shndx := 0xfff1, value := 0x401200, size := 8 }] })
    (some (.dynamic "dynamic symbol d (entry 1) labels bytes of PT_TLS's initialization image [0x401200, 0x401208)")))
  run_tac (expectEq (tlsErr { tlsF with dynsyms := [{ index := 1, name := "", bind := 1, type := 3, shndx := 2, value := 0x401200, size := 0 }] })
    (some (.dynamic "dynamic symbol  (entry 1) is defined in a thread-local section but is not STT_TLS")))
  trivial

/-- Thread-local sections are data (`SHT_PROGBITS` or `SHT_NOBITS`, not
executable), and no two of them share bytes of the TLS block. -/
theorem tls_sections : True := by
  -- Refused as the parser reads the section headers.
  run_tac (expectEq ([9, 2, 7].map fun t => match Elf.parse (elf { dataType := t, dataFlags := 0x403 }) with | .error e => some e | .ok _ => none)
    ([9, 2, 7].map fun t => some (.badSection 2 s!"thread-local section .data: type {t} is not SHT_PROGBITS or SHT_NOBITS")))
  run_tac expectEq (tlsErr (tlsF (tdataFlags := 0x407))) (some (.badSection 2 "thread-local section .tdata is executable (SHF_EXECINSTR)"))
  run_tac (expectEq (tlsErr { tlsF with sections := tlsF.sections ++ [{ tbssSec with index := 8, name := ".tbss2", addr := 0x40120c, size := 4 }] })
    (some (.badSection 8 "thread-local section .tbss2 meets the thread-local section .tbss (section header 7)")))
  run_tac (expectEq (tlsErr { tlsF with sections := tlsF.sections ++ [{ tbssSec with index := 8, name := ".tdata2", type := 1, addr := 0x401204, offset := 0x204, size := 4 }] })
    (some (.badSection 8 "thread-local section .tdata2 meets the thread-local section .tdata (section header 2)")))
  -- An empty thread-local section inside `.tdata` meets nothing.
  run_tac expectEq (tlsOnlyErr { tlsF with sections := tlsF.sections ++ [{ tbssSec with index := 8, name := ".tdata.e", type := 1, addr := 0x401204, offset := 0x204, size := 0 }] }) none
  -- Adjacent ones do not meet.
  run_tac expectEq (tlsErr (let f := tlsF { tlsSeg with memsz := 20 }; { f with sections := f.sections ++ [{ tbssSec with index := 8, name := ".tbss2", addr := 0x401210, size := 4 }] })) none
  trivial

/-- A `.tbss` is no memory of the image: a dynamic relocation's field
whose only candidate writable section is a `.tbss` is in none
(`File.dynRelocErrors`; one also in a section ld places at `.tbss`'s
addresses, such as `.init_array`, is that section's), and a bias
relocation's file-backed field at `.tbss`'s addresses is not in a
`@nobits` section. -/
theorem tls_tbss_relocs : True := by
  run_tac (expectEq (dynErr (dynF (dynRel := { copy5 with type := 6, offset := 0x400300 }) (sections := dynSections ++ [dsec 10 ".tbss" 8 0x403 0x400300 16])))
    (some (.dynReloc 8 0 "its field at 0x400300 is not inside one writable section that is not executable")))
  run_tac expectEq (dynErr (let f := pieF (dynRel := rel8); { f with sections := f.sections ++ [dsec 10 ".tbss" 8 0x403 0x400180 8] })) none
  -- A TLS block a shared library defines or binds to: a thread-local
  -- dynamic symbol, and the TLS dynamic relocations (`DTPMOD64`,
  -- `DTPOFF64`, `TPOFF64`) at an otherwise eligible field.
  run_tac (expectEq (dynErr { dynF with dynsyms := dynSyms.map fun d => if d.index == 2 then { d with type := 6 } else d })
    (some (.unsupported "dynamic symbol environ: TLS or STT_GNU_IFUNC")))
  run_tac (expectEq ([16, 17, 18].map fun t => dynErr (dynF (dynRel := { copy5 with type := t })))
    ([16, 17, 18].map fun t => some (.dynReloc 8 0 s!"type {t} is not R_X86_64_64, _COPY, _GLOB_DAT or _JUMP_SLOT (or _RELATIVE in a PIE)")))
  trivial

/-! ### lld's `.relro_padding` (issue #244) -/

/-- lld's padding section, as `rpF` places it. -/
def rpSec : Elf.Section :=
  { index := 2, name := ".relro_padding", type := Elf.SHT_NOBITS, flags := 3, addr := 0x402020, offset := 0x1020,
    size := 0xfe0, link := 0, info := 0, entsize := 0 }

/-- The padding's loadable segment (index 3), of flags `flags`, with
`filesz` bytes of file contents. -/
def rpLoad (flags filesz : Nat) : Elf.Segment :=
  { index := 3, type := Elf.PT_LOAD, flags, offset := 0x1020, vaddr := 0x402020, filesz, memsz := 0xfe0, align := 0x1000 }

/-- A section-reader fixture in lld's order (its load headers are no
valid file, `phnum` 0 and `.got` and the padding in separate loads on one
page, so it is for `rawSections` alone; `rpLld` has lld's load layout,
through `toRawImage`): `.got` (`gotSize` bytes at `0x402000`, in
segment 0) and lld's zero-filled `.relro_padding` (`[0x402020, 0x403000)`,
in segment 3, of flags `padFlags` and `padFilesz` bytes of file contents;
none when not `padSeg`), with `PT_GNU_RELRO` from `0x402000` to
`relroEnd`, then `.data` (8 bytes) in segment 1. `pad` varies the padding
section; `syms` and `dsyms` are the symbol tables after entry 0. -/
def rpF (pad : Elf.Section := rpSec) (syms dsyms : List Elf.Symbol := []) (relroEnd : Nat := 0x403000)
    (gotSize : Nat := 0x20) (padSeg : Bool := true) (padFlags : Nat := 6) (padFilesz : Nat := 0)
    (relro : Bool := true) : Elf.File :=
  let y0 : Elf.Symbol := { index := 0, name := "", value := 0, size := 0, bind := 0, type := 0, shndx := 0 }
  { bytes := ⟨(List.replicate 0x2008 (0 : UInt8)).toArray⟩
    header := { type := 2, entry := 0, phoff := 0, shoff := 0, phnum := 0, shnum := 4, shstrndx := 0 }
    segments :=
      [{ index := 0, type := Elf.PT_LOAD, flags := 6, offset := 0x1000, vaddr := 0x402000, filesz := 0x20, memsz := 0x20, align := 0x1000 },
       { index := 1, type := Elf.PT_LOAD, flags := 6, offset := 0x2000, vaddr := 0x403000, filesz := 8, memsz := 8, align := 0x1000 },
       { index := 2, type := if relro then Elf.PT_GNU_RELRO else Elf.PT_GNU_STACK, flags := 4, offset := 0x1000,
         vaddr := 0x402000, filesz := 0x20, memsz := relroEnd - 0x402000, align := 1 }] ++
      (if padSeg then [rpLoad padFlags padFilesz] else [])
    sections := [ImageTests.sec0,
      { index := 1, name := ".got", type := 1, flags := 3, addr := 0x402000, offset := 0x1000, size := gotSize, link := 0, info := 0, entsize := 0 },
      pad,
      { index := 3, name := ".data", type := 1, flags := 3, addr := 0x403000, offset := 0x2000, size := 8, link := 0, info := 0, entsize := 0 }]
    symbols := y0 :: syms
    hasSymtab := true
    relocs := []
    dynsyms := if dsyms.isEmpty then [] else y0 :: dsyms }

def rpKept : Option (List String) := some [".got", ".relro_padding", ".data"]

/-- `rpF` with extended numbering: the padding at index `0xfff1` (the
value of `SHN_ABS`), after empty sections (an empty one stands in for
`rpF`'s section 2, so that the list position of each record is its
index), and the symbols `syms` and `dsyms`. -/
def rpAbsF (syms dsyms : List Elf.Symbol) : Elf.File :=
  let f := rpF (syms := syms) (dsyms := dsyms)
  let fill := (List.range (0xfff1 - 4)).map fun i => ({ ImageTests.sec0 with index := 4 + i } : Elf.Section)
  { f with
    header := { f.header with shnum := 0xfff2 }
    sections := (f.sections.map fun s => if s.index == 2 then { ImageTests.sec0 with index := 2 } else s) ++
      fill ++ [{ rpSec with index := 0xfff1 }] }

def rpNames (f : Elf.File) : Option (List String) :=
  (f.rawSections.map (·.map (·.name))).toOption

def rpErr (f : Elf.File) : Option Elf.Error :=
  match f.rawSections with | .error e => some e | .ok _ => none

/-- The symbol `name`, entry `index` of its table, with the raw fields
`st_value` (`value`, a raw number: an address, an absolute constant
for `SHN_ABS`, or for a thread-local symbol an offset in the TLS block)
and `st_shndx` (`shndx`: a section index, or a
reserved one such as `SHN_ABS`), of type `type` (an object by
default). -/
def rpSym (index : Nat) (name : String) (value shndx : Nat) (type : Nat := 1) (bind : Nat := 1) : Elf.Symbol :=
  { index, name, value, size := 0, bind, type, shndx }

theorem relro_padding_out : True := by
  run_tac expectEq ((rpF).relroPadding rpSec) true
  run_tac expectEq (rpNames rpF) (some [".got", ".data"])
  -- Symbols elsewhere (in `.got`, and at the padding's end, `.data`'s
  -- start) do not keep it; nor does a thread-local symbol whose value, an
  -- offset in the TLS block, reads as an address in it.
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "g" 0x402000 1, rpSym 2 "d" 0x403000 3]))) (some [".got", ".data"])
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "t" 0x402800 1 (type := Elf.STT_TLS)]))) (some [".got", ".data"])
  -- An absolute symbol (`SHN_ABS`) outside it, in either table, does not
  -- keep it; nor where extended numbering puts the padding at index
  -- `0xfff1` (`rpAbsF`): a reserved index names no section (#488's
  -- fifth review); an `STT_FILE` symbol, when present, is an example of
  -- `SHN_ABS`.
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "z" 0x10 Elf.SHN_ABS]))) (some [".got", ".data"])
  run_tac expectEq (rpNames (rpF (dsyms := [rpSym 1 "z" 0x10 Elf.SHN_ABS]))) (some [".got", ".data"])
  run_tac expectEq (rpNames (rpAbsF [rpSym 1 "f.c" 0 Elf.SHN_ABS (type := 4) (bind := 0)] [])) (some [".got", ".data"])
  run_tac expectEq (rpNames (rpAbsF [] [rpSym 1 "f.c" 0 Elf.SHN_ABS (type := 4) (bind := 0)])) (some [".got", ".data"])
  trivial

theorem relro_padding_kept : True := by
  -- Another name (lld's padding is only `.relro_padding`).
  run_tac expectEq (rpNames (rpF { rpSec with name := ".relro_pad" })) (some [".got", ".relro_pad", ".data"])
  -- Not `SHT_NOBITS` (its segment holding its contents), or not
  -- writable (`SHF_WRITE`; its segment still is): the section stays.
  run_tac expectEq ((rpF).relroPadding { rpSec with type := 1 }) false
  run_tac expectEq (rpNames (rpF { rpSec with type := 1 } (padFilesz := 0xfe0))) rpKept
  run_tac expectEq ((rpF).relroPadding { rpSec with flags := 2 }) false
  run_tac expectEq (rpNames (rpF { rpSec with flags := 2 })) rpKept
  -- A symbol in it, by raw `st_value` in its range (in `.symtab` or
  -- `.dynsym`), or by section index (in either table).
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "a" 0x402100 1]))) rpKept
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "b" 0x402020 1]))) rpKept
  run_tac expectEq (rpNames (rpF (dsyms := [rpSym 1 "c" 0x402fff 1]))) rpKept
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "e" 0x403000 2]))) rpKept
  run_tac expectEq (rpNames (rpF (dsyms := [rpSym 1 "f" 0x403000 2]))) rpKept
  -- Both tables with entries: a blocker in either one keeps it, the
  -- other holding a harmless `.got` symbol (#488's fifth review).
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "g" 0x402000 1]) (dsyms := [rpSym 1 "c" 0x402100 1]))) rpKept
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "c" 0x402100 1]) (dsyms := [rpSym 1 "g" 0x402000 1]))) rpKept
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "g" 0x402000 1]) (dsyms := [rpSym 1 "g" 0x402000 1]))) (some [".got", ".data"])
  -- An absolute symbol (`SHN_ABS`) whose value lies in its range, in
  -- either table, a constant such as lld's `--defsym=abi=0x402020` too:
  -- the value alone keeps it (#488's third and eighth reviews).
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "z" 0x402020 Elf.SHN_ABS]))) rpKept
  run_tac expectEq (rpNames (rpF (dsyms := [rpSym 1 "z" 0x402020 Elf.SHN_ABS]))) rpKept
  -- Local symbols too: a section symbol naming it, and an ordinary
  -- local one at an address in it; and a thread-local symbol naming it
  -- by index, whatever its value.
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "" 0x402020 2 (type := 3) (bind := 0)]))) rpKept
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "l" 0x402100 1 (bind := 0)]))) rpKept
  run_tac expectEq (rpNames (rpF (syms := [rpSym 1 "t" 0x10 2 (type := Elf.STT_TLS)]))) rpKept
  -- Not ending where `PT_GNU_RELRO` ends (the padding ends at
  -- `0x403000`): `PT_GNU_RELRO` ending at `0x402020` (the padding ends
  -- after it, on the next page: no rounding of the RELRO end up), or at
  -- `0x403010` (the padding ends before it, in the same page: no
  -- rounding of the RELRO end down); or no `PT_GNU_RELRO` at all (the
  -- padding's own `PT_LOAD` still ends with it); or a shorter padding.
  run_tac expectEq (rpNames (rpF (relroEnd := 0x402020))) rpKept
  run_tac expectEq (rpNames (rpF (relroEnd := 0x403010))) rpKept
  run_tac expectEq (rpNames (rpF (relro := false))) rpKept
  run_tac expectEq (rpNames (rpF { rpSec with size := 0xfd0 })) rpKept
  -- In an executable segment: kept, writable and executable, so that
  -- the writable-and-executable check sees it (#488's third review).
  run_tac expectEq ((rpF (padFlags := 7)).rawSections.toOption.map fun ss =>
    ss.filterMap fun s => if s.name == ".relro_padding" then some (s.write, s.exec) else none) (some [(true, true)])
  run_tac expectEq ((rpF (padFlags := 7)).rawSections.toOption.map fun ss =>
    (ImageCheck.loaderFileProblems (rpF (padFlags := 7)) { sections := ss, symbols := [] } none).contains
      (.image (.writeExec ".relro_padding"))) (some true)
  trivial

/-- A nonempty section meeting the four conditions is still read as any other
first (#488's first review): overlapping `.got`, in a segment that does
not grant `SHF_WRITE`, read permission or (for `SHF_EXECINSTR`, #488's
fourth review) execute permission, in no loadable segment, or in its
segment's file part, it is refused. -/
theorem relro_padding_read_first : True := by
  run_tac expectEq (rpErr (rpF (gotSize := 0x40))) (some (.sectionsOverlap ".got" ".relro_padding"))
  -- Two `SHT_NOBITS` sections that each pass `rawSection` in the
  -- padding's zero-filled tail still overlap (#488's ninth review).
  run_tac (expectEq (rpErr (let f := rpF
    { f with sections := f.sections ++ [{ rpSec with index := 4, name := ".x", addr := 0x402800, size := 0x10 }] }))
    (some (.sectionsOverlap ".relro_padding" ".x")))
  run_tac expectEq (rpErr (rpF (padFlags := 4))) (some (.permission ".relro_padding" "SHF_WRITE, but its segment 3 is not writable (PF_W)"))
  run_tac expectEq (rpErr (rpF (padFlags := 2))) (some (.permission ".relro_padding" "its segment 3 is not readable (PF_R)"))
  run_tac expectEq (rpErr (rpF { rpSec with flags := 7 })) (some (.permission ".relro_padding" "SHF_EXECINSTR, but its segment 3 is not executable (PF_X)"))
  run_tac expectEq (rpErr (rpF (padSeg := false))) (some (.notLoaded ".relro_padding"))
  run_tac expectEq (rpErr (rpF (padFilesz := 0x10))) (some (.nobitsInFile ".relro_padding"))
  -- An empty one is not loaded or put in the view by `rawSections`, as
  -- no empty section is, even with a
  -- symbol naming it (lld's `ADDR(.relro_padding)` with `--defsym`;
  -- #488's sixth review).
  run_tac expectEq (rpNames (rpF { rpSec with addr := 0x403000, size := 0 } (syms := [rpSym 1 "pad_end" 0x403000 2]))) (some [".got", ".data"])
  -- Its name still counts: beside a nonempty `.relro_padding` the view
  -- keeps (a symbol names it), an empty one is a second section of that
  -- name (#488's eighth review).
  run_tac (expectEq (rpErr (let f := rpF (syms := [rpSym 1 "e" 0x403000 2])
    { f with sections := f.sections ++ [{ rpSec with index := f.sections.length, addr := 0x403000, size := 0 }] }))
    (some (.duplicateSection ".relro_padding")))
  trivial

/-- `toRawImage` on a modified parsed record (#488's third review):
`elf`'s parsed file with lld's padding after its `.bss`,
`[0x401210, 0x401a00)` (index 7, in segment 1), and a `PT_GNU_RELRO`
ending with it, at a synthetic address off a 4 KiB page boundary (lld ends
the two together on a boundary of its effective common page size; the
rule asks only that the ends be equal). Segment 1 ends at `loadEnd`,
with the padding or past it; `kept` adds a symbol of the padding. -/
def rpWhole (kept : Bool := false) (loadEnd : Nat := 0x401a00) : Elf.File :=
  match Elf.parse (elf {}) with
  | .ok f =>
    { f with
      header := { f.header with phnum := 3, shnum := 8 }
      segments := f.segments.map (fun g => if g.index == 1 then { g with memsz := loadEnd - 0x401200 } else g) ++
        [{ index := 2, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0x200, vaddr := 0x401200, filesz := 8,
           memsz := 0x800, align := 1 }]
      sections := f.sections ++ [{ rpSec with index := 7, addr := 0x401210, offset := 0x210, size := 0x7f0 }]
      symbols := f.symbols ++ (if kept then [rpSym f.symbols.length "p" 0x401300 7] else []) }
  | .error _ => rpF

/-- `rpLld`'s `PT_TLS` with `tls`: the 8 bytes of its `.tbss`. -/
def rpTlsSeg : Elf.Segment :=
  { index := 4, type := 7, flags := 4, offset := 0x208, vaddr := 0x401208, filesz := 0, memsz := 8, align := 8 }

/-- lld's own order through `toRawImage` (#488's fourth review), on a
modified parsed record: `elf`'s `.data` renamed `.got`, in the file part
of segment 1; its `.bss` turned into the padding, `[0x401208, 0x402000)`,
the segment's zero-filled tail, with `PT_GNU_RELRO` `[0x401200,
0x402000)`; then a new `.data` (8 bytes, index 7) in a new segment at
`0x402240`, whose 8 file bytes (the start of `elf`'s section name
table) are not `.got`'s; with `tls`, an 8-byte `.tbss` and its `PT_TLS`
at the padding's address; with `exec`, segment 1 (holding `.got` and
the padding) also executable. -/
def rpLld (tls : Bool := false) (exec : Bool := false) : Elf.File :=
  match Elf.parse (elf {}) with
  | .ok f =>
    { f with
      header := { f.header with phnum := if tls then 5 else 4, shnum := if tls then 9 else 8 }
      segments := f.segments.map (fun g => if g.index == 1 then
          { g with memsz := 0xe00, flags := if exec then 7 else g.flags } else g) ++
        [{ index := 2, type := Elf.PT_LOAD, flags := 6, offset := 0x240, vaddr := 0x402240, filesz := 8,
           memsz := 8, align := 0x1000 },
         { index := 3, type := Elf.PT_GNU_RELRO, flags := 4, offset := 0x200, vaddr := 0x401200, filesz := 8,
           memsz := 0xe00, align := 1 }] ++
        (if tls then [rpTlsSeg] else [])
      sections := f.sections.map (fun s =>
          if s.index == 2 then { s with name := ".got" }
          else if s.index == 3 then { rpSec with index := 3, addr := 0x401208, offset := 0x208, size := 0xdf8 }
          else s) ++
        [{ index := 7, name := ".data", type := 1, flags := 3, addr := 0x402240, offset := 0x240, size := 8,
           link := 0, info := 0, entsize := 0 }] ++
        (if tls then [{ tbssSec with index := 8 }] else []) }
  | .error _ => rpF


/-- `rpLld` with a `.tbss`, and the `.tbss`'s local section symbol, as
`--emit-relocs` keeps it: its raw `st_value` is the padding's start. -/
def rpTbssSym : Elf.File :=
  let f := rpLld (tls := true)
  { f with symbols := f.symbols ++ [rpSym f.symbols.length "" 0x401208 8 (type := 3) (bind := 0)] }

/-- `rpWhole` with a dynamic symbol table whose one symbol is in the
padding. -/
def rpWholeDyn : Elf.File :=
  { rpWhole with dynsyms := [{ rpSym 0 "" 0 0 with type := 0, bind := 0 }, rpSym 1 "c" 0x401300 1] }

/-- Through `toRawImage`: the padding is omitted and the rest is `elf`'s
view, sections (with their bytes) and symbols, also when its segment
runs past it; with a symbol in it, it is kept, writable and `@nobits`,
with the symbol. In lld's order (`rpLld`) it is omitted between `.got`
and `.data`, each section with its own bytes, also beside a `.tbss` at
the padding's address. In an executable segment, it is kept in the
image `toRawImage` gives, so the writable-and-executable check reports
it (#488's seventh review). -/
theorem relro_padding_whole : True := by
  run_tac expectEq ((rpWhole).relroPadding { rpSec with index := 7, addr := 0x401210, offset := 0x210, size := 0x7f0 }) true
  run_tac expectEq ((tlsView rpWhole).toOption) (some (okSections, okSyms))
  run_tac expectEq ((tlsView (rpWhole (loadEnd := 0x401b00))).toOption) (some (okSections, okSyms))
  run_tac expectEq ((rpWhole.toRawImage).toOption.map fun R => R.sections.map (·.bytes.toList)) (some okBytes)
  run_tac (expectEq ((tlsView (rpWhole (kept := true))).toOption)
    (some (okSections ++ [(".relro_padding", 0x401210, 0x7f0, true, false, true)],
      okSyms ++ [{ name := "p", value := 0x401300, size := 0, func := false, obj := true }])))
  run_tac expectEq ((rpWhole (loadEnd := 0x401b00)).toRawImage.toOption.map fun R => R.sections.map (·.bytes.toList)) (some okBytes)
  run_tac (expectEq ((tlsView rpLld).toOption)
    (some ([(".text", 0x400100, 4, false, true, false), (".got", 0x401200, 8, true, false, false),
      (".data", 0x402240, 8, true, false, false)], okSyms)))
  run_tac (expectEq ((rpLld.toRawImage).toOption.map fun R => R.sections.map (·.bytes.toList))
    (some [[0xc3, 0x90, 0x90, 0x90], [1, 2, 3, 4, 5, 6, 7, 8], [0, 0x2e, 0x74, 0x65, 0x78, 0x74, 0, 0x2e]]))
  run_tac (expectEq (((rpLld (tls := true)).toRawImage).toOption.map fun R => R.sections.map (·.bytes.toList))
    (some [[0xc3, 0x90, 0x90, 0x90], [1, 2, 3, 4, 5, 6, 7, 8], [0, 0x2e, 0x74, 0x65, 0x78, 0x74, 0, 0x2e]]))
  -- A `.tbss` at the padding's address (the overlap check leaves it
  -- out) does not stop the omission (#488's fifth review).
  run_tac expectEq ((tlsView (rpLld (tls := true))).toOption) ((tlsView rpLld).toOption)
  -- With `--emit-relocs`, the `.tbss`'s local section symbol, whose raw
  -- `st_value` is the padding's start, keeps the padding (the numeric
  -- check; #488's ninth review); so does a dynamic symbol in it, through
  -- `toRawImage` too.
  run_tac expectEq (rpTbssSym.toRawImage.toOption.map fun R => R.sections.any (·.name == ".relro_padding")) (some true)
  run_tac expectEq (rpWholeDyn.toRawImage.toOption.map fun R => R.sections.any (·.name == ".relro_padding")) (some true)
  run_tac expectEq ((rpLld (exec := true)).toRawImage.toOption.map fun R =>
    (R.sections.filter (·.name == ".relro_padding")).map (fun s => (s.write, s.exec))) (some [(true, true)])
  run_tac expectEq ((rpLld (exec := true)).toRawImage.toOption.map fun R =>
    (ImageCheck.loaderFileProblems (rpLld (exec := true)) R none).contains (.image (.writeExec ".relro_padding"))) (some true)
  trivial

end VerifiedCC.Target.ElfTests
