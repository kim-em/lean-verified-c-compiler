/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCheck

/-! Unit tests for the ELF reader's validation (`VerifiedCC/Target/Elf.lean`),
checked at build time. The end-to-end tests on files `ld` produced are
`tests/link-image.sh`. -/

open VerifiedCC.Target

private def le (n v : Nat) : List UInt8 := (List.range n).map fun i => (v / 256 ^ i % 256).toUInt8

/-- An ELF header with the given class, type and machine, and no program or
section headers. -/
private def header (cls type machine : Nat) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, cls.toUInt8, 1, 1] ++ List.replicate 9 0 ++ le 2 type ++ le 2 machine ++ le 4 1 ++
    le 8 0x401000 ++ le 8 0 ++ le 8 0 ++ le 4 0 ++ le 2 64 ++ le 2 56 ++ le 2 0 ++ le 2 64 ++ le 2 0 ++ le 2 0

private def parse (bs : List UInt8) : Except Elf.Error Elf.File := Elf.parse ⟨bs.toArray⟩

private def err (bs : List UInt8) : Option Elf.Error :=
  match parse bs with | .error e => some e | .ok _ => none

#guard (header 2 2 62).length == 64
#guard err [] == some (.truncated "the ELF identification" 0 16 0)
#guard err (List.replicate 64 0) == some .badMagic
#guard err (header 1 2 62) == some (.badIdent "EI_CLASS (ELFCLASS64 = 2)" 1)
#guard err ((header 2 2 62).take 40) == some (.truncated "the ELF header" 0 64 40)
#guard err (header 2 1 62) == some (.badHeader "e_type (ET_EXEC = 2)" 1)
#guard err (header 2 2 3) == some (.badHeader "e_machine (EM_X86_64 = 62)" 3)
-- A header alone parses; without a symbol table the check cannot run.
#guard (err (header 2 2 62)).isNone
#guard (match parse (header 2 2 62) >>= (·.toRawImage) with | .error .noSymtab => true | _ => false)
-- One program header announced, none present.
#guard err ((header 2 2 62).set 32 64 |>.set 56 1) == some (.truncated "the program header table" 64 56 64)
-- A loadable segment whose file contents end beyond the file.
private def withSeg (filesz memsz : Nat) : List UInt8 :=
  ((header 2 2 62).set 32 64 |>.set 56 1) ++
    le 4 1 ++ le 4 5 ++ le 8 0 ++ le 8 0x400000 ++ le 8 0x400000 ++ le 8 filesz ++ le 8 memsz ++ le 8 0x1000
#guard (err (withSeg 120 120)).isNone
#guard err (withSeg 121 121) == some (.badSegment 0 "file contents end beyond the file (120 bytes)")
#guard err (withSeg 100 50) == some (.badSegment 0 "p_filesz exceeds p_memsz")

-- The model's interval arithmetic.
#guard ImageCheck.subtract 0 100 [(10, 20), (30, 40)] == [(0, 10), (20, 30), (40, 100)]
#guard ImageCheck.subtract 0 100 [(0, 100)] == []
#guard ImageCheck.subtract 10 20 [(0, 15), (18, 30)] == [(15, 18)]
