/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkCheck
import Encoding.Objdump

/-!
# The decoder and the independent disassembler on a linked image

PLAN.md (*Testing*, item 6) asks the linked-image check to use the asm
library's decoder *and* an independent disassembler: two mutually
consistent bugs, one in the encoder and one in the decoder, can pass a
round trip. `LinkCheck.instrOk` compares the image's code bytes with the
asm library's **encoder**; this file adds the two other readings of the
same bytes, each compared with the **model's** instruction, not with each
other's output:

* `decodeErrors`: at every instruction of our units' `.text`, the asm
  library's decoder (`LeanX86Asm.Decode.decodeList`), run on the image's
  bytes there, reads one instruction of the layout's size, and it is the
  model's instruction normalised and resolved at its address
  (`LeanX86Asm.Decode.normalise` with the model's symbol values: the
  resolved operands, displacements and branch targets);
* `disasmErrors`: `objdump -d` (GNU binutils, the independent
  disassembler; its listing is `listingCmd`, run by the driver) starts an
  instruction at every one of our instructions, of the layout's size (the
  instruction boundaries), and its text (mnemonic, prefixes and every
  operand: registers, immediates, memory operands, branch targets) is the
  model's instruction, as the asm library's `objdump` reader
  (`Encoding.checkText`, in its test suite, which reads `objdump`'s AT&T
  text without our decoder) compares them.

`expected` picks the branch form (near or short) whose encoding has the
layout's size, as `LinkCheck.instrOk` does, so the three readings see the
same instruction.
-/

namespace VerifiedCC.Target.Disasm

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck
open LeanX86Asm.Encode

/-- Our units' instructions in `.text`: address, layout size, instruction. -/
def ourInstrs (L : Linked) : List (Nat × Nat × Instr) :=
  (L.pieces.filter fun p => !p.foreign && p.kind == .text).flatMap fun p =>
    p.withAddrs.filterMap fun (a, d) => match d.directive with
      | .instr i => some (a, d.size, i)
      | _ => none

/-- The model's instruction `i` of `n` bytes at `a`, normalised and
resolved against the model's addresses: what decoding its bytes must give
(see the module documentation). -/
def expected (L : Linked) (a n : Nat) (i : Instr) : Except String (NormInstr Int) :=
  let fits (bs : BranchSize) : Bool := match encode i bs with
    | .ok f => f.size == n
    | .error _ => false
  match [BranchSize.near, .short].find? fits with
  | none => .error s!"no encoding of the instruction has the layout's {n} bytes"
  | some bs => (LeanX86Asm.Decode.normalise L.symValue a i bs (R := L.modValue)).mapError toString

/-- **The decoder on the image**: every instruction of our units' code
where the asm library's decoder reads something other than the model's
instruction from the image's bytes, with the reason. -/
def decodeErrors (L : Linked) (R : RawImage) : List (Nat × String) :=
  (ourInstrs L).filterMap fun (a, n, i) =>
    match bytesOf R.codeByte a n with
    | none => some (a, "not in the image's code")
    | some bs =>
      match LeanX86Asm.Decode.decodeList bs, expected L a n i with
      | .error e, _ => some (a, s!"the decoder rejects the image's bytes: {e}")
      | _, .error e => some (a, e)
      | .ok (d, len), .ok want =>
        if len != n then some (a, s!"the decoder reads {len} bytes, the layout has {n}")
        else if d != want then some (a, s!"the decoder reads {reprStr d}, the model has {reprStr want}")
        else none

/-! ## The independent disassembler -/

/-- The command whose output `disasmErrors` reads: `objdump -d` of every
executable section, zero runs disassembled too (`-z`: no `...`
elision), each instruction's bytes on its line (`--insn-width=16`; an
x86-64 instruction has at most 15), raw numbers (no symbolic offsets
replacing the values `Encoding.checkText` compares). -/
def listingArgs (file : String) : Array String :=
  #["-d", "-z", "-w", "--insn-width=16", file]

def hexVal? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (fun a c => (Encoding.hexDigit? c).map (a * 16 + ·)) 0

/-- One line of the listing, `ADDR:<TAB>BYTES<TAB>TEXT`: the address, the
number of bytes and the text (an instruction without text, such as
objdump's `(bad)` continuation, has empty text). Other lines (headers,
symbol labels `ADDR <name>:`, blank lines) are none. -/
def parseLine (line : String) : Option (Nat × Nat × String) :=
  match line.splitOn "\t" with
  | addr :: bytes :: rest => do
    let addr := addr.trimAscii.toString
    guard (addr.endsWith ":")
    let a ← hexVal? (addr.dropEnd 1).toString
    let bs := (bytes.splitOn " ").filter (· ≠ "")
    guard (!bs.isEmpty && bs.all fun b => b.length == 2 && (hexVal? b).isSome)
    pure (a, bs.length, ("\t".intercalate rest).trimAscii.toString)
  | _ => none

/-- The listing's instructions: address, length and text. -/
def parseListing (listing : String) : List (Nat × Nat × String) :=
  (listing.splitOn "\n").filterMap parseLine

/-- **The independent disassembler on the image**: every instruction of
our units' code where `objdump`'s listing (`listingArgs`) starts no
instruction, or one of another length, or one whose text is not the
model's instruction, with the reason. -/
def disasmErrors (L : Linked) (listing : String) : List (Nat × String) :=
  let insns : Std.HashMap Nat (Nat × String) :=
    (parseListing listing).foldl (fun m (a, n, t) => m.insert a (n, t)) {}
  (ourInstrs L).filterMap fun (a, n, i) =>
    match insns[a]?, expected L a n i with
    | none, _ => some (a, "objdump starts no instruction here")
    | _, .error e => some (a, e)
    | some (len, txt), .ok want =>
      if len != n then some (a, s!"objdump reads {len} bytes ('{txt}'), the layout has {n}")
      else match Encoding.checkText txt want [] [] [] a len n false with
        | .ok () => none
        | .error e => some (a, s!"objdump reads '{txt}': {e}")

end VerifiedCC.Target.Disasm
