/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg

/-!
# `Mx`: the x86-64 machine language

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Mx*). The output of
instruction selection and the input of register assignment and
emission. A function is a graph of basic blocks (with block parameters,
as in `Cfg`, for milestone 7's machine SSA and its allocator) over x86-64
operations whose register operands are virtual registers.

Restricted by construction to what emission handles:
* operands are a virtual register, an immediate, or a memory operand
  whose base is a virtual register, a stack slot or a symbol;
* condition flags are not state: every flag consumer is fused with its
  producer (`setcc` and `br` carry their comparison), so no flag is live
  across an `Mx` instruction and emission's sequences may clobber flags
  freely;
* instructions with fixed registers (division, shifts by a register,
  calls) are pseudo-instructions over virtual registers; emission meets
  their register constraints (`rax`/`rdx`, `cl`, the System V argument
  and result registers);
* there are no pointer operations: after the memory bridge pointers are
  addresses, so pointer arithmetic and comparison are integer
  instructions, and `alloc`/`free` of slots have no code.

The semantics (`Backend/X64/Mx/Sem.lean`, lane D) is over flat memory and
the same `Bridge.FlatLayout` as the flat `Cfg` semantics, with
virtual registers holding 64-bit values, and the C semantics' events and
environment. Each instruction's meaning is the effect on its destination
of the Kraken instruction sequence emission produces for it; emission
(lane E) proves each such sequence against Kraken once.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR

/-- A virtual register: 64 bits of storage; each instruction says which
low bits it reads and writes. -/
structure VReg where
  id : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Base of a memory operand. -/
inductive Base where
  | reg (r : VReg)
  /-- A stack slot of the function, at its frame offset. -/
  | slot (s : SlotId)
  /-- A symbol (RIP-relative in the non-PIC small code model). -/
  | sym (g : SymRef)
  deriving Repr

/-- Scale of an index register. -/
inductive Scale where
  | s1 | s2 | s4 | s8
  deriving DecidableEq, Repr

/-- `base + index * scale + disp`. Any `Int` displacement is
representable; emission lowers one that does not fit 32 bits through a
scratch register (PLAN.md, *Totality*: oversized offsets have a general
lowering). -/
structure Addr where
  base : Base
  index : Option (VReg × Scale) := none
  disp : Int := 0
  deriving Repr

inductive Opnd where
  | reg (r : VReg)
  /-- Any 64-bit immediate; emission uses `movabs` through a scratch
  register when it does not fit the instruction's field. -/
  | imm (v : BitVec 64)
  | mem (a : Addr)
  deriving Repr

inductive Alu where
  | add | sub | and | or | xor | imul
  deriving DecidableEq, Repr

inductive ShiftOp where
  | shl | shr | sar
  deriving DecidableEq, Repr

/-- x86 condition codes (signed: `l le g ge`; unsigned: `b be a ae`). -/
inductive Cond where
  | e | ne | l | le | g | ge | b | be | a | ae
  deriving DecidableEq, Repr

inductive Ext where
  | zero | sign
  deriving DecidableEq, Repr

inductive Instr where
  /-- `dst := src` at width `w` (a load when `src` is memory; a 32-bit
  write zero-extends, as on x86-64). -/
  | mov (w : Bits) (dst : VReg) (src : Opnd)
  /-- `*a := src` at width `w`; `src` is a register or an immediate. -/
  | store (w : Bits) (a : Addr) (src : Opnd)
  /-- `dst := extend(src)` from width `w` to 64 bits. -/
  | movx (e : Ext) (w : Bits) (dst : VReg) (src : Opnd)
  | lea (dst : VReg) (a : Addr)
  /-- `dst := a op b` at width `w` (three-address; emission makes it
  two-address). -/
  | alu (op : Alu) (w : Bits) (dst a : VReg) (b : Opnd)
  | neg (w : Bits) (dst a : VReg)
  | not (w : Bits) (dst a : VReg)
  /-- Quotient and remainder of `a / b` at width `w`; undefined when `b`
  is 0 or the signed quotient overflows (the hardware faults). -/
  | div (signed : Bool) (w : Bits) (quot rem : Option VReg) (a b : VReg)
  /-- `dst := a op n` at width `w`; `n` is taken modulo the width (the
  hardware's masking); selection guarantees the count is in range
  wherever the source's shift is defined. -/
  | shift (op : ShiftOp) (w : Bits) (dst a : VReg) (n : Opnd)
  /-- `dst := (a c b) ? 1 : 0` at width `w`, 32-bit result. -/
  | setcc (w : Bits) (c : Cond) (dst a : VReg) (b : Opnd)
  /-- A call by the System V convention: arguments of the given widths
  (at most six integer arguments in the first slice), result if any. -/
  | call (f : SymRef) (args : List (Bits × VReg)) (ret : Option (Bits × VReg))
  deriving Repr

structure Edge where
  target : Label
  args : List VReg
  deriving Repr

inductive Term where
  | jmp (e : Edge)
  /-- If `a c b` at width `w` then `t` else `f`. -/
  | br (w : Bits) (c : Cond) (a : VReg) (b : Opnd) (t f : Edge)
  | ret (v : Option (Bits × VReg))
  deriving Repr

structure Block where
  params : List VReg
  body : List Instr
  term : Term
  deriving Repr

structure Func where
  name : SymRef
  sig : Sig
  /-- The function's slots, as in `Cfg` (selection keeps them). -/
  slots : List SlotDecl
  /-- The virtual registers receiving the arguments, with their widths. -/
  params : List (Bits × VReg)
  entry : Label
  blocks : List (Label × Block)
  deriving Repr

structure Unit where
  target : String
  globals : List Lc.Global
  decls : List Lc.FuncDecl
  funcs : List Func
  deriving Repr

end VerifiedCC.Backend.X64.Mx
