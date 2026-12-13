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
* `elf_seg_write`, `elf_seg_exec`: a section is writable or executable
  when its segment is, whatever its own flags;
* `elf_page_overlap`: two segments disjoint in bytes but sharing a page
  are refused;
* `elf_offset`: a section whose file offset is not the one its segment
  maps to its address is refused;
* `elf_nobits_in_file`: a `SHT_NOBITS` section in its segment's file part
  is refused;
* `elf_interp`: a program interpreter (a dynamic executable) is refused;
* `elf_dup_global`: two global symbols of one name are refused.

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

/-- A loadable segment whose file contents are `filesz` bytes at offset 0. -/
def withSeg (filesz memsz : Nat) : List UInt8 :=
  ((header 2 2 62).set 32 64 |>.set 56 1) ++
    le 4 1 ++ le 4 5 ++ le 8 0 ++ le 8 0x400000 ++ le 8 0x400000 ++ le 8 filesz ++ le 8 memsz ++ le 8 0x1000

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
    le 8 0x400100 ++ le 8 64 ++ le 8 0x300 ++ le 4 0 ++ le 2 64 ++ le 2 56 ++ le 2 2 ++ le 2 64 ++ le 2 7 ++ le 2 4
  let phdrs := phdr sp.seg0type sp.seg0flags 0 0x400000 0x104 0x104 ++ phdr 1 sp.seg1flags 0x200 sp.seg1vaddr 8 16
  let shstr := strs ["", ".text", ".data", ".bss", ".shstrtab", ".symtab", ".strtab"]
  let symtab := sym 0 0 0 0 0 ++ sym 8 1 2 0x401204 4 ++ sym sp.mainName 0x12 1 0x400100 4 ++ sym 6 0x11 2 0x401200 4
  let strtab := strs ["", "main", "x", "loc"]
  let shdrs := List.replicate 64 0 ++ shdr 1 1 6 0x400100 0x100 4 ++ shdr 7 1 sp.dataFlags 0x401200 sp.dataOff 8 ++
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

/-- Segment 1 at `0x400200`: past segment 0's last byte (`0x400103`) but on its page. -/
theorem elf_page_overlap : True := by
  run_tac expectEq (viewErr { seg1vaddr := 0x400200, bssAddr := 0x400208 }) (some (.segmentsOverlap 0 1))
  trivial

theorem elf_offset : True := by
  run_tac expectEq (viewErr { dataOff := 0x208 }) (some (.offsetMismatch ".data"))
  trivial

theorem elf_nobits_in_file : True := by
  run_tac expectEq (viewErr { bssAddr := 0x401204 }) (some (.nobitsInFile ".bss"))
  trivial

def interpMsg : String := "a program interpreter (PT_INTERP): not a static executable"

theorem elf_interp : True := by
  run_tac expectEq (viewErr { seg0type := 3 }) (some (.unsupported interpMsg))
  trivial

/-- `main` renamed `x`: two global symbols named `x`. -/
theorem elf_dup_global : True := by
  run_tac expectEq (viewErr { mainName := 6 }) (some (.duplicateSymbol "x"))
  trivial

end VerifiedCC.Target.ElfTests
