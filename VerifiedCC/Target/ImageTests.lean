/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageUnits
import VerifiedCC.Target.LinkTests

/-!
# Tests of the read-back and the model of a linked file

On the fixture of `Target/LinkTests.lean` (`fixtureL`, its image `image`):

* `decode_fixture`, `decode_wrong_reg`, `decode_short`: the asm library's
  decoder reads the model's instructions from the image's code, and
  reports a byte that turns `%rax` into `%rcx`, and a `call` turned into
  a one-byte `ret`, at their addresses;
* `disasm_fixture`, `disasm_wrong_mnem`, `disasm_wrong_reg`,
  `disasm_wrong_target`, `disasm_missing`, `disasm_long`: `objdump`'s
  listing of the fixture (written out by hand, in the format binutils
  prints) agrees with the model; a wrong mnemonic, register or branch
  target, a missing instruction, and an instruction of another length do
  not. The kernel does not reduce the string functions the listing's
  reader uses, so these are evaluated when the file is elaborated
  (`run_tac expectEq`, by the interpreter) and are proofs of `True` only:
  a failing test is an elaboration error at its declaration;
* `reloc_static`, `reloc_gotpcrel`: a retained `R_X86_64_PC32` in our code
  is accepted, an `R_X86_64_GOTPCREL` (9) is not;
* `subtract_*`: the interval arithmetic of the foreign pieces;
* `place_ok`, `place_ambiguous`, `place_missing`: a piece is placed at its
  anchor's one symbol; an anchor naming two symbols, or none, is refused.
-/

namespace VerifiedCC.Target.ImageTests

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck
open VerifiedCC.Target.LinkTests VerifiedCC.Target.ImageCheck VerifiedCC.Target.Disasm

/-! ### The decoder -/

theorem decode_fixture : decodeErrors fixtureL image = [] := by decide +kernel

/-- `48 8b 0d`: `mov 0x1ff4(%rip),%rcx`, not the model's `%rax`. -/
theorem decode_wrong_reg : (decodeErrors fixtureL (withText 7 0x0d)).map (·.1) = [0x401005] := by
  decide +kernel

/-- `c3` where the `call` starts: a one-byte instruction. -/
theorem decode_short :
    decodeErrors fixtureL (withText 0 0xc3) = [(0x401000, "the decoder reads 1 bytes, the layout has 5")] := by
  decide +kernel

/-! ### The independent disassembler -/

open Lean Elab Tactic in
/-- Fail (an elaboration error) unless `a == b`. -/
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- `objdump -d -z -w --insn-width=16`'s lines for the fixture's code. -/
def callLine : String := "  401000:\te8 0b 00 00 00                                  \tcall   401010 <helper>"
def loadLine : String :=
  "  401005:\t48 8b 05 f4 1f 00 00                            \tmov    0x1ff4(%rip),%rax        # 403000 <counter>"
def retLine : String := "  40100c:\tc3                                              \tret"

def listingOf (ls : List String) : String :=
  "\nimage:     file format elf64-x86-64\n\n\nDisassembly of section .text:\n\n0000000000401000 <main>:\n" ++
    "\n".intercalate ls ++ "\n"

def okListing : String := listingOf [callLine, loadLine, retLine]
def leaveListing : String := listingOf [callLine, loadLine, "  40100c:\tc3 \tleave"]
def rcxListing : String :=
  listingOf [callLine, "  401005:\t48 8b 05 f4 1f 00 00 \tmov    0x1ff4(%rip),%rcx", retLine]
def targetListing : String :=
  listingOf ["  401000:\te8 0b 00 00 00 \tcall   401011 <helper+0x1>", loadLine, retLine]
def missingListing : String := listingOf [callLine, retLine]
def longListing : String := listingOf [callLine, loadLine, "  40100c:\tc3 90 \tret"]

/-- The addresses `disasmErrors` reports for a listing of the fixture. -/
def disasmAt (listing : String) : List Nat := (disasmErrors fixtureL listing).map (·.1)

theorem disasm_fixture : True := by
  run_tac expectEq (disasmErrors fixtureL okListing) []
  trivial

theorem disasm_wrong_mnem : True := by
  run_tac expectEq (disasmAt leaveListing) [0x40100c]
  trivial

theorem disasm_wrong_reg : True := by
  run_tac expectEq (disasmAt rcxListing) [0x401005]
  trivial

theorem disasm_wrong_target : True := by
  run_tac expectEq (disasmAt targetListing) [0x401000]
  trivial

theorem disasm_missing : True := by
  run_tac expectEq (disasmErrors fixtureL missingListing) [(0x401005, "objdump starts no instruction here")]
  trivial

theorem disasm_long : True := by
  run_tac expectEq (disasmAt longListing) [0x40100c]
  trivial

/-! ### Retained relocations -/

def sec0 : Elf.Section :=
  { index := 0, name := "", type := 0, flags := 0, addr := 0, offset := 0, size := 0, link := 0, info := 0,
    entsize := 0 }

def textSec : Elf.Section := { sec0 with index := 1, name := ".text", type := 1, flags := 6, addr := 0x401000, size := 0x20 }

def relocOf (t : Nat) : Elf.Reloc := { offset := 0x401001, type := t, sym := 0, addend := -4 }

/-- A file whose only retained relocation, of type `t`, applies at
`0x401001` (the fixture's `call`'s displacement) to an allocated `.text`. -/
def relocFile (t : Nat) : Elf.File :=
  { bytes := .empty
    header := { type := 2, entry := 0, phoff := 0, shoff := 0, phnum := 0, shnum := 2, shstrndx := 0 }
    segments := []
    sections := [sec0, textSec]
    symbols := []
    hasSymtab := true
    relocs := [{ index := 2, name := ".rela.text", target := 1, relocs := [relocOf t] }] }

def relocsAt (t : Nat) : List (Nat × Nat) :=
  (relocProblems (relocFile t) fixtureL).filterMap fun | .reloc a t => some (a, t) | _ => none

theorem reloc_static : True := by
  run_tac expectEq (relocsAt 2) []
  trivial

/-- `R_X86_64_GOTPCREL` (9): a GOT, which milestone 3 does not have. -/
theorem reloc_gotpcrel : True := by
  run_tac expectEq (relocsAt 9) [(0x401001, 9)]
  trivial

/-! ### The foreign pieces' intervals -/

theorem subtract_gaps : subtract 0 100 [(10, 20), (30, 40)] = [(0, 10), (20, 30), (40, 100)] := by decide
theorem subtract_all : subtract 0 100 [(0, 100)] = [] := by decide
theorem subtract_clipped : subtract 10 20 [(0, 15), (18, 30)] = [(15, 18)] := by decide
/-- A piece inside an earlier one does not move the cursor back. -/
theorem subtract_nested : subtract 0 100 [(0, 50), (10, 20)] = [(50, 100)] := by decide

/-! ### Placing our pieces -/

def symAt (name : String) (v : Nat) : Elf.Symbol :=
  { index := 1, name, value := v, size := 0, bind := 1, type := 2, shndx := 1 }

def placed (syms : List Elf.Symbol) : Option (List Nat) :=
  ((place syms ImageUnits.aux).map fun c => c.pieces.map (·.base)).toOption

def placeProblem (syms : List Elf.Symbol) : Bool × Bool :=
  match place syms ImageUnits.aux with
  | .error (.anchorAmbiguous _ _) => (true, false)
  | .error (.anchorMissing _ _) => (false, true)
  | _ => (false, false)

theorem place_ok : True := by
  run_tac expectEq (placed [symAt "aux" 0x401020, symAt "tally" 0x403010]) (some [0x401020, 0x403010])
  trivial

theorem place_ambiguous : True := by
  run_tac expectEq (placeProblem [symAt "aux" 0x401020, symAt "aux" 0x401030, symAt "tally" 0x403010]) (true, false)
  trivial

theorem place_missing : True := by
  run_tac expectEq (placeProblem [symAt "aux" 0x401020]) (false, true)
  trivial

end VerifiedCC.Target.ImageTests
