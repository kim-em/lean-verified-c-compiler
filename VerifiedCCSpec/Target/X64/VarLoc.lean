/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine

/-!
# DWARF variable locations: the claimed subset and its interpreter (milestone 11, D2a1)

PLAN.md, *Debug information*: "location lists for parameters and
locals. A proved validator checks that each location entry describes a
register or stack slot holding the variable's value under the
simulation relation. It covers DWARF expressions, pieces, PC ranges and
inline scopes. Claim only the subset the validator covers."

This file fixes that subset, as docs/design/DEBUG-LOCATIONS.md section
1 states it (Q11, ruled (a) on 20 Dec), and says what each location
denotes in a machine state of the *active* frame. Its sources are DWARF
5 section 2.6 (single and composite locations) and section 7.7.1, and
the System V AMD64 psABI's DWARF register numbers (its table *DWARF
Register Number Mapping*).

* `SimpleLoc.reg n`: a register location, `DW_OP_reg0` to
  `DW_OP_reg15` for `n < 16`, and `DW_OP_regx n` for `17 ≤ n ≤ 32`.
  The psABI numbers 0 to 15 are the general-purpose registers in the
  order `rax`, `rdx`, `rcx`, `rbx`, `rsi`, `rdi`, `rbp`, `rsp`, `r8` to
  `r15` (`gprOfDwarf`), and 17 to 32 are `xmm0` to `xmm15`. Number 16,
  the return-address column, and every other number denote nothing.
  A register location of an object of `n` bytes denotes the register's
  low `n` bytes, little-endian, and is defined only when the object fits
  in the register (8 bytes for a general-purpose register, 16 for an
  `xmm` register). Which bytes of a register hold a piece smaller than
  it is the ABI's to define (DWARF 5 section 2.6.1.2): on x86-64 the low
  ones.
* `SimpleLoc.breg7 k`: `DW_OP_breg7 k`, a memory location at
  `%rsp + k`, the sum taken modulo `2 ^ 64` as the address size makes
  it (DWARF 5 section 2.5.1). It denotes the `n` bytes from that
  address, each mapped (`byte`); an address past the end of the address
  space, or an unmapped byte, makes the location undefined there.
* `VarLoc.pieces`: a composite of simple locations, each with its size
  in bytes (`DW_OP_piece`), in order from the object's lowest byte. It
  denotes the concatenation, and is defined only when every piece is and
  the sizes add up to the object's size.

`VarLoc.read d n` is the interpreter: the `n` bytes a debugger reads for
an object of `n` bytes at the machine data `d`, or `none` when the
location is undefined there. Nothing else of the DWARF expression
language is claimed: a location outside this syntax has no meaning
here, and an entry using it is not covered (it is a validator rejection,
section 5 of the design note).

The base of a slot wraps modulo `2 ^ 64`, but its `n` bytes do not:
`byte` takes addresses as natural numbers and has none at or above
`2 ^ 64`, so a span running past the end of the address space is
undefined. An exact sum of piece sizes is not enough for a composite:
every piece must also read.

This file is the interpreter only (D2a1). What an entry claims, the
statement that uses `VarLoc.read`, is D2a2. Emitting and encoding the
entries in the object's `.debug_loclists` or `.debug_loc` is D2e1, and
reading them back is D2e2 to D2e4 (docs/design/DEBUG-LOCATIONS.md,
section 8).
-/

namespace VerifiedCC.Target.X64.Dwarf

/-- The general-purpose register of a psABI DWARF register number, for
`n < 16` (System V AMD64 psABI, *DWARF Register Number Mapping*). -/
def gprOfDwarf : Nat → Option Reg64
  | 0 => some .rax | 1 => some .rdx | 2 => some .rcx | 3 => some .rbx
  | 4 => some .rsi | 5 => some .rdi | 6 => some .rbp | 7 => some .rsp
  | 8 => some .r8 | 9 => some .r9 | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _ => none

/-- The `xmm` register of a psABI DWARF register number, for
`17 ≤ n ≤ 32` (`xmm0` to `xmm15`). -/
def xmmOfDwarf (n : Nat) : Option RegMm :=
  if 17 ≤ n ∧ n ≤ 32 then
    [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
      .mm14, .mm15][n - 17]?
  else none

/-- The low `n` little-endian bytes of the bit vector `v`. For `n`
beyond `v`'s width in bytes, `extractLsb'` fills the missing high bytes
with zeros; `SimpleLoc.read` never asks for those, since it refuses a
register read wider than the register (8 bytes for a general-purpose
one, 16 for an `xmm` one) before calling this. -/
def lowBytes {w : Nat} (v : BitVec w) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-- A simple location of the claimed subset (see the module
documentation). -/
inductive SimpleLoc where
  /-- `DW_OP_reg0`…`DW_OP_reg15` (`n < 16`) or `DW_OP_regx n`
  (`17 ≤ n ≤ 32`). -/
  | reg (n : Nat)
  /-- `DW_OP_breg7 k`: the memory at `%rsp + k`. -/
  | breg7 (k : Int)
  deriving DecidableEq, Repr

/-- A location of the claimed subset: a simple location, or a composite
of simple locations with their sizes in bytes (`DW_OP_piece`), from the
object's lowest byte. -/
inductive VarLoc where
  | simple (l : SimpleLoc)
  | pieces (ps : List (SimpleLoc × Nat))
  deriving DecidableEq, Repr

/-- **The `n` bytes a simple location denotes** at the machine data
`d`, or `none` where it is undefined (see the module documentation). -/
def SimpleLoc.read (d : MachineData) (n : Nat) : SimpleLoc → Option (List (BitVec 8))
  | .reg r =>
    match gprOfDwarf r, xmmOfDwarf r with
    | some g, _ => if n ≤ 8 then some (lowBytes (d.regs.get64 g) n) else none
    | none, some x => if n ≤ 16 then some (lowBytes ((d.zmms.get512 x).take 128) n) else none
    | none, none => none
  | .breg7 k =>
    let base := d.regs.rsp.toBitVec + BitVec.ofInt 64 k
    (List.range n).mapM fun i => byte d.dmem (base.toNat + i)

/-- **The `n` bytes a location denotes** at the machine data `d`, or
`none` where it is undefined: a composite is defined only when each
piece is and the pieces' sizes add up to `n`. -/
def VarLoc.read (d : MachineData) (n : Nat) : VarLoc → Option (List (BitVec 8))
  | .simple l => l.read d n
  | .pieces ps =>
    if (ps.map (·.2)).sum = n then
      (ps.mapM fun (p : SimpleLoc × Nat) => p.1.read d p.2).map List.flatten
    else none

end VerifiedCC.Target.X64.Dwarf
