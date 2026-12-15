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
  library's decoder (`X86Asm.Decode.decodeList`), run on the image's
  bytes there, reads one instruction of the layout's size, and it is the
  model's instruction normalised and resolved at its address
  (`X86Asm.Decode.normalise` with the model's symbol values: the
  resolved operands, displacements and branch targets);
* `disasmErrors`: `objdump -d` (GNU binutils, the independent
  disassembler; its listing is `listingCmd`, run by the driver) starts an
  instruction at every one of our instructions, of the layout's size (the
  instruction boundaries), and its text (mnemonic, prefixes and every
  operand: registers, immediates, memory operands, branch targets) is the
  model's instruction, as the asm library's `objdump` reader
  (`Encoding.checkText`, in its test suite, which reads `objdump`'s AT&T
  text without our decoder) compares them, and it prints no prefix the
  model's instruction lacks (`prefixesOk`); an `xchg` it reads as the
  model's `nop` is the two-byte `nop`'s `xchg %ax,%ax` (`nopXchgOk`).

`expected` picks the branch form (near or short) whose encoding has the
layout's size, as `LinkCheck.instrOk` does, so the three readings see the
same instruction.
-/

namespace VerifiedCC.Target.Disasm

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck
open X86Asm.Encode

/-- Our units' instructions in `.text`: address, layout size, instruction;
with each piece's directives numbered by `dirs` (`ourInstrs`:
`Piece.withAddrs`). -/
def ourInstrsWith (L : Linked) (dirs : Piece → List (Nat × SDir)) : List (Nat × Nat × Instr) :=
  (L.pieces.filter fun p => !p.foreign && p.kind == .text).flatMap fun p =>
    (dirs p).filterMap fun (a, d) => match d.directive with
      | .instr i => some (a, d.size, i)
      | _ => none

def ourInstrs (L : Linked) : List (Nat × Nat × Instr) := ourInstrsWith L Piece.withAddrs

/-- The model's instruction `i` of `n` bytes at `a`, normalised and
resolved against the model's addresses: what decoding its bytes must give
(see the module documentation). -/
def expectedWith (sv : Label → Option Int) (mv : SymModifier → Label → Option Int) (a n : Nat) (i : Instr) :
    Except String (NormInstr Int) :=
  let fits (bs : BranchSize) : Bool := match encode i bs with
    | .ok f => f.size == n
    | .error _ => false
  match [BranchSize.near, .short].find? fits with
  | none => .error s!"no encoding of the instruction has the layout's {n} bytes"
  | some bs => (X86Asm.Decode.normalise sv a i bs (R := mv)).mapError toString

/-- `expectedWith` with the model's symbol values. -/
def expected (L : Linked) (a n : Nat) (i : Instr) : Except String (NormInstr Int) :=
  expectedWith L.symValue L.modValue a n i

/-- **The decoder on the image**: every instruction of our units' code
where the asm library's decoder reads something other than the model's
instruction from the image's bytes, with the reason. -/
def decodeErrorsWith (R : RawImage) (instrs : List (Nat × Nat × Instr))
    (exp : Nat → Nat → Instr → Except String (NormInstr Int)) : List (Nat × String) :=
  instrs.filterMap fun (a, n, i) =>
    match bytesOf R.codeByte a n with
    | none => some (a, "not in the image's code")
    | some bs =>
      match X86Asm.Decode.decodeList bs, exp a n i with
      | .error e, _ => some (a, s!"the decoder rejects the image's bytes: {e}")
      | _, .error e => some (a, e)
      | .ok (d, len), .ok want =>
        if len != n then some (a, s!"the decoder reads {len} bytes, the layout has {n}")
        else if d != want then some (a, s!"the decoder reads {reprStr d}, the model has {reprStr want}")
        else none

/-- `decodeErrorsWith` of our instructions, with the model's. -/
def decodeErrors (L : Linked) (R : RawImage) : List (Nat × String) := decodeErrorsWith R (ourInstrs L) (expected L)

/-! ## The independent disassembler -/

/-- The command whose output `disasmErrors` reads: `objdump -d` of every
executable section, zero runs disassembled too (`-z`: no `...`
elision), each instruction's bytes on its line (`--insn-width=16`; an
x86-64 instruction has at most 15), raw numbers (no symbolic offsets
replacing the values `Encoding.checkText` compares); `--` before the
file, so a file name starting with `-` is not an option (PR 18's second
review). GNU `objdump` reads an argument `@FILE` as a response file even
after `--`, so a relative name starting with `@` is passed as `./@...`
(PR 18's fourth review). The driver runs it with `LC_ALL=C`: the
listing's headings are read in English. -/
def listingArgs (file : String) : Array String :=
  #["-d", "-z", "-w", "--insn-width=16", "--", if file.startsWith "@" then "./" ++ file else file]

def hexVal? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.toList.foldlM (fun a c => (Encoding.hexDigit? c).map (a * 16 + ·)) 0

/-- One instruction of the listing: the section it was disassembled
from, its address, its bytes and its text. -/
structure Row where
  sec : String
  addr : Nat
  bytes : List UInt8
  text : String
  deriving Repr

/-- One line of the listing, `ADDR:<TAB>BYTES<TAB>TEXT`: the address, the
bytes and the text (an instruction without text, such as objdump's
`(bad)` continuation, has empty text). Other lines (headers, symbol
labels `ADDR <name>:`, blank lines) are none. -/
def parseLine (line : String) : Option (Nat × List UInt8 × String) :=
  match line.splitOn "\t" with
  | addr :: bytes :: rest => do
    let addr := addr.trimAscii.toString
    guard (addr.endsWith ":")
    let a ← hexVal? (addr.dropEnd 1).toString
    let bs := (bytes.splitOn " ").filter (· ≠ "")
    guard (!bs.isEmpty && bs.all fun b => b.length == 2)
    let vs ← bs.mapM hexVal?
    pure (a, vs.map (·.toUInt8), ("\t".intercalate rest).trimAscii.toString)
  | _ => none

/-- The section a `Disassembly of section NAME:` header line opens. -/
def sectionHeader? (line : String) : Option String :=
  let pre := "Disassembly of section "
  let t := line.trimAscii.toString
  if t.startsWith pre && t.endsWith ":" then some ((t.drop pre.length).dropEnd 1).toString else none

/-- The listing's instructions, each with the section it is listed under. -/
def parseListing (listing : String) : List Row :=
  ((listing.splitOn "\n").foldl (fun (acc : String × Array Row) line =>
    match sectionHeader? line with
    | some sec => (sec, acc.2)
    | none => match parseLine line with
      | some (a, bs, t) => (acc.1, acc.2.push { sec := acc.1, addr := a, bytes := bs, text := t })
      | none => acc) ("", #[])).2.toList

/-- **The prefixes `objdump` prints are the model's instruction's**: each
of `objdump`'s prefix words (`Encoding.prefixWords`) is one the
instruction has (`lock`, `notrack`, `rep` or `repz` for its flags,
`addr32` for a 32-bit address size), and none appears twice.
`Encoding.checkText` compares `lock`, `notrack` and `rep` with the
instruction's flags but lets the others through: a `data16` or `repnz`
(`bnd`) prefix on a `ret` would pass, changing nothing the other checks
see but the bytes (PR 18's third review). A `nop`, whose padding forms
`objdump` prints with `data16` and `cs`, may have any. -/
def prefixesOk (n : NormInstr Int) (pfx : List String) : Bool :=
  match n.mnem with
  | .nop _ => true
  | _ =>
    let allowed := (if n.lock then ["lock"] else []) ++ (if n.notrack then ["notrack"] else []) ++
      (if n.rep then ["rep", "repz"] else []) ++ (if n.addr == .W32 then ["addr32"] else [])
    pfx.all (allowed.contains ·) && pfx.eraseDups.length == pfx.length &&
      !(pfx.contains "rep" && pfx.contains "repz")

/-- **`objdump`'s `xchg` reading of a `nop` is `xchg %ax,%ax`, of the
two-byte `nop`.** The encoder emits the two-byte `nop` as `66 90`
(`Encode.nopBytes 2`), which `objdump` prints as `xchg %ax,%ax`, and
`Encoding.checkText` accepts any `xchg` there without reading its
operands: so `xchg %ax,%bx` (`66 93`) would pass it (PR 18's fourth
review), and so would a self-exchange that is no `nop`, `xchg %ecx,%ecx`
(`87 c9`, which clears the upper half of `rcx`; PR 18's fifth review).
Only that one rendering is accepted. Other texts are not concerned. -/
def nopXchgOk (n : NormInstr Int) (mnem : String) (ops : List Encoding.DOp) : Bool :=
  match n.mnem with
  | .nop k =>
    if mnem.startsWith "xchg" then
      k == 2 && mnem == "xchg" && ops == [.reg "ax", .reg "ax"]
    else true
  | _ => true

/-- **The independent disassembler on the image**: every instruction of
our units' code where `objdump`'s listing (`listingArgs`) does not read
the image's bytes as the model's instruction, with the reason. The row
read is the one at the instruction's address in the image's section
holding it (`objdump` lists the executable sections that are not
allocated too, and one of them may share an address with ours: PR 18's
first review); there must be exactly one, its bytes must be the image's
there (so `objdump` read the bytes the other checks read), of the
layout's size, and its text the model's instruction, with no prefix the
instruction does not have (`prefixesOk`). -/
def disasmErrorsWith (R : RawImage) (listing : String) (instrs : List (Nat × Nat × Instr))
    (exp : Nat → Nat → Instr → Except String (NormInstr Int)) : List (Nat × String) :=
  let rows := parseListing listing
  let insns : Std.HashMap Nat (List Row) := rows.foldl (fun m r => m.insert r.addr (r :: m.getD r.addr [])) {}
  instrs.filterMap fun (a, n, i) =>
    let sec := (R.sectionAt a).map (·.name)
    match (insns.getD a []).filter (some ·.sec == sec), exp a n i with
    | [], _ => some (a, "objdump starts no instruction here")
    | _, .error e => some (a, e)
    | [r], .ok want =>
      -- The image's `n` bytes there: so also the layout's length.
      if some r.bytes != bytesOf R.codeByte a n then
        some (a, s!"objdump reads the bytes {reprStr r.bytes} ('{r.text}'), not the image's {n} bytes there")
      else match Encoding.checkText r.text want [] [] [] a r.bytes.length n false, Encoding.parseInsn r.text with
        | .error e, _ => some (a, s!"objdump reads '{r.text}': {e}")
        | .ok (), some (pfx, mnem, ops) =>
          if !prefixesOk want pfx then
            some (a, s!"objdump reads '{r.text}': prefixes {pfx}, which the model's instruction does not have")
          else if !nopXchgOk want mnem ops then
            some (a, s!"objdump reads '{r.text}': an exchange of two registers, not the model's nop")
          else none
        | .ok (), none => some (a, s!"objdump reads '{r.text}': cannot parse it")
    | rs, _ => some (a, s!"objdump lists {rs.length} instructions here in section {sec.getD "?"}")

/-- `disasmErrorsWith` of our instructions, with the model's. -/
def disasmErrors (L : Linked) (R : RawImage) (listing : String) : List (Nat × String) :=
  disasmErrorsWith R listing (ourInstrs L) (expected L)

end VerifiedCC.Target.Disasm
