/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx
import VerifiedCC.Bridge.Layout
import VerifiedCC.Bridge.FlatMem
import VerifiedCC.IR.Expr.Flat
import VerifiedCC.IR.Cfg.Flat
import VerifiedCCSpec.Sem.Behaviour

/-!
# The semantics of `Mx`

`Mx.lts P FL O` (docs/design/COMPILER-ARCH.md, *Instruction selection*):
an open semantics of a list of `Mx` units over flat memory, with the C
semantics' events (`C.Event`) and the environment as the rest of the
process. With the units' share of the stack, `O := EnvStack.windows FL`, it
is the target of selection's simulation (against the flat `Cfg`
semantics) and the source of emission's (against the X64 lifting).

**State.** Memory is flat (`Bridge.Flat.FMem`: the mapped bytes, as
Kraken's data memory, shared with the flat `Cfg` semantics). An activation of a function
has its frame base `B` (the spike's `frameBase` of the caller's stack
pointer, or the environment's stack pointer at a call in), its frame
(`FL.frame`, the slot offsets), its stack pointer `sp` (`B - size` at
entry, and while no dynamic allocation is live), its live dynamic
entries (`dyn`, docs/design/VLA.md section 4.5), and a file
of virtual registers holding 64-bit values. Flags are not state (D4).

**Widths.** An instruction at width `w` reads the low `w` bits of its
register operands, and writes its destination zero-extended to 64 bits
(`Regs.setW`): as x86-64 does for 32- and 64-bit writes, and as emission
makes 8- and 16-bit writes (it zero-extends every result from its
width), so that its relation to the machine is not width-indexed.
Selection's relation is about the low bits only.

**What is undefined (`wrong`).** A program access to a byte that is not
mapped; one to a byte reserved for the code generator (`Act.reserved`:
the bytes of a frame that are not slots: return address, spill slots,
saved registers; `pending`: a pending external call's alignment pad),
unless the byte lies in a pending call's argument window inside a live
allocation of the environment (a stack buffer it announced there,
`accReserved`; the byte must still be mapped); an ordinary access to a
volatile byte of the units' static objects (`FlatLayout.vols`,
`ordReserved`; the static volatile bytes `Cfg.entryReserved` checks, not
`Cfg.ordReserved`, which adds the live frames' volatile slot bytes):
every access but a `vload`'s read
and a `vstore`'s write of its destination (`vexec`'s volatile access,
checked against `accReserved` only), a `vstore`'s memory source
included, an ordinary read; not an atomic access that touches one
(`atomHit`), which instead makes the volatile event when its access
succeeds and goes wrong silently when it fails (`aexec`,
`Step.atomVol`, `Step.atomVolWrong`, docs/design/ATOMICS.md,
A5-1c-iii-b); a store
to a byte not known to be writable (`writable`: only the stack, the
units' objects that are not read-only and the environment's live
allocations are; foreign read-only data and padding inside the units'
read-only data are not, and the machine faults there), a division by zero or a signed quotient that
overflows (where the hardware faults), a conversion of a floating value
to an integer type other than `_Bool` whose truncated value is out of
the type's range, or
of a NaN or an infinity (`ftoi`: undefined in C, C17 6.3.1.4p1,
so the flat source has no value there and reaches undefined behaviour,
keeping the trace up to it), a call
whose argument widths are not the callee's, a dynamic allocation
(`dynAlloc`, `alloca`) outside the size domain `16 + vlaBytes n ≤
addrBound`, and a `release` whose value is no live VLA mark with only VLA
entries above it (`relSplit`). A dynamic allocation in the size domain
that the stack cannot hold is the resource fault (`Step.dynFault`), not
`wrong`. Every other instruction is
defined, so `Mx` is
more defined than the flat `Cfg` semantics wherever selection's tiles
compute a defined result from a defined source.

**Nondeterminism.** The bits above an ABI value's width (an argument of a
call in, the result of an external call, of an internal call returning a
narrower or no value) are any bits; so are every other register of a new
activation, and the bytes of a returning activation's frame (its slots
are dead, its spill slots and return address are the code generator's).

**The environment** behaves as in the flat `Cfg` semantics
(`IR/Cfg/Flat.lean`), with the same definitions (`Bridge.Flat.Scribble`,
`FlatLayout.Private`, `Bridge.Flat.EnvOps`, `Bridge.Flat.heapAfter`):
while it has control it may use (clobber) the free stack, the bytes its
share of the stack lets it change unlisted (`EnvStack`, a parameter of
the semantics: the bytes below the wait state's bound and the pending
calls' argument windows, outside its live allocations,
`EnvStack.windows`; what they may overlap is the instance's), and change,
map or unmap the bytes private to it (outside the
stack, the units' symbols and its live allocations, which the state
records: `Act.heap`, the heap of a wait state; as `Target.Open`), its
operations (`C.EnvOp`) read and
write mapped bytes outside the reserved ones (writes not to read-only
bytes; allocations cover mapped bytes; allocation and free have no
effect on bytes), it may call any function of the units at its address (`findByAddr`)
with arguments of the parameters' widths, return from a pending external
call with a value of the result's width, terminate the process (`exit`,
`abort`), or, during an external call, make operations and keep control
(`envStep`, as `C.Step.envStep`) or compute silently (`envIdle`, as
`C.Step.envIdle`, for ever: no contract is checked here). `Mx` does not know which memory the units own, so an
allocation over it is permitted here (the flat semantics makes it a
contract violation, which refinement permits).

**Symbols** are named as the C semantics and the flat layout name them
(`C.Sym`): a reference `g` of unit `u` denotes `Cfg.symOfRef u g`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge
open VerifiedCC.Bridge.Flat (frameBase FrameMem Scribble Heap heapAfter heapDrop EnvOps EnvBadOps touches readBytes writeBytes
  inHeap covers inWindows EnvFree)

/-- Flat memory: the mapped bytes (`Bridge.Flat.FMem`). -/
abbrev FMem := Bridge.Flat.FMem

/-- The virtual registers of an activation. -/
abbrev Regs := VReg → BitVec 64

/-- Set one register. -/
def Regs.set (ρ : Regs) (r : VReg) (v : BitVec 64) : Regs := fun r' => if r' = r then v else ρ r'

/-- The low `w` bits of a 64-bit value. -/
def low (w : Bits) (v : BitVec 64) : BitVec w.n := v.setWidth w.n

/-- Write register `r` at width `w`: the value zero-extended to 64 bits. -/
def Regs.setW (ρ : Regs) (w : Bits) (r : VReg) (v : BitVec w.n) : Regs := ρ.set r (v.setWidth 64)

/-- The little-endian bytes of the low `w` bits of `v`. -/
def bytesOf (w : Bits) (v : BitVec 64) : List (BitVec 8) :=
  (List.range w.bytes).map fun i => v.extractLsb' (8 * i) 8

/-- The 64-bit value of little-endian bytes (at most 8), zero-extended. -/
def ofBytes (bs : List (BitVec 8)) : BitVec 64 := Flat.ofBytes 64 bs

/-! ### Activations, frames and states -/

/-- A live entry of an activation's dynamic stack (docs/design/VLA.md
sections 4.4 and 4.5): a block's exact extent `[addr, addr + size)`, and,
for a VLA entry (`dynAlloc`), its mark, the stack pointer before its
allocation, which `release` restores; an `alloca` entry has no mark. -/
structure Dyn where
  addr : Nat
  size : Nat
  mark : Option Nat
  deriving DecidableEq, Repr

/-- An activation of a function of unit `unit`: its current stack
pointer `sp` and its live dynamic entries `dyn`, newest first
(docs/design/VLA.md section 4.4). Entry (`enter`) sets `sp` to `base -
frame.size` and `dyn` to `[]` (`Act.SpStatic`); only `dynAlloc`, `alloca`
and `release` change them. -/
structure Act where
  unit : Nat
  fn : Func
  /-- The frame base `B`: the slot `s` is at `B - off s`, the return
  address at `B - 8`. -/
  base : Nat
  frame : FrameLayout
  /-- The environment's free-stack bound to restore when the activation
  returns to it (its wait state's bound when it called in, not the
  stack pointer of the call in). -/
  outSP : Nat
  regs : Regs
  /-- The environment's live allocations (the running activation's is
  current; a suspended one's is replaced when it resumes). -/
  heap : Heap
  /-- The size of the overflow area of the variadic call the activation
  is suspended at, at the bottom of its outgoing area (as
  `Cfg.FAct.vaOut`); 0 otherwise. -/
  vaOut : Nat := 0
  /-- The stack pointer during the body. -/
  sp : Nat
  /-- The live dynamic entries, newest first. -/
  dyn : List Dyn := []

/-- The activation has no live dynamic entry, and its stack pointer is
the static frame's floor (as `Cfg.FAct.SpStatic`). -/
def Act.SpStatic (a : Act) : Prop := a.sp = a.base - a.frame.size ∧ a.dyn = []

/-- The byte `x` is in the extent of one of the activation's live dynamic
entries. -/
def Act.inDyn (a : Act) (x : Nat) : Bool := a.dyn.any fun e => decide (e.addr ≤ x ∧ x < e.addr + e.size)

/-- The byte `x` is in one of the activation's slots. -/
def Act.inSlot (a : Act) (x : Nat) : Bool :=
  a.fn.slots.any fun d => match a.frame.slotOff d.id with
    | some off => decide (a.base - off ≤ x) && decide (x < a.base - off + d.size)
    | none => false

/-- The byte `x` is in the register save area of a variadic activation
(as `Cfg.FAct.inVa`). -/
def Act.inVa (a : Act) (x : Nat) : Bool :=
  a.fn.va.isSome && match a.frame.vaOff with
    | some r => decide (a.base - r ≤ x ∧ x < a.base - r + C.vaRegSaveSize)
    | none => false

/-- The byte `x` is in the overflow area of the variadic call the
activation is suspended at (as `Cfg.FAct.inOut`). -/
def Act.inOut (a : Act) (x : Nat) : Bool := decide (frameBase a.sp ≤ x ∧ x < frameBase a.sp + a.vaOut)

/-- The bytes of the activation's frame that are not slots: the code
generator's own (return address, spill slots, saved registers, and the
dynamic rounding padding and outgoing areas), but for the extents of the
live dynamic entries, the register save area and the overflow area of
the variadic call the activation is suspended at (varargs-defs 1a-ii). -/
def Act.reserved (a : Act) (x : Nat) : Bool :=
  decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x && !a.inDyn x && !a.inVa x && !a.inOut x

theorem Act.reserved_static {a : Act} (h : a.dyn = []) (x : Nat) :
    a.reserved x = (decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x && !a.inVa x && !a.inOut x) := by
  simp [Act.reserved, Act.inDyn, h]

/-- **The release of mark value `v`** (docs/design/VLA.md section 4.5):
from the top of the dynamic stack, every entry down to the first whose
mark is `v` must be a VLA entry; the entries below that one remain. None
if an `alloca` entry comes first or no entry has the mark `v`. -/
def relSplit (v : Nat) : List Dyn → Option (List Dyn)
  | [] => none
  | e :: rest => match e.mark with
    | none => none
    | some k => if k = v then some rest else relSplit v rest

/-- A dynamic allocation's rounded object reservation `N` for `n` bytes:
`n` rounded up to 16 (as the flat `Cfg.dynRound`). The stack pointer
decreases by `N + O`, `O` the frame's outgoing area (`Act.push`). -/
abbrev dynRound (n : Nat) : Nat := Cfg.dynRound n

/-- The bytes of the block a dynamic allocation with size register `n`
makes (`C.vlaBytes`: at least one). -/
def dynBytes (a : Act) (n : VReg) : Nat := C.vlaBytes (a.regs n).toNat

/-- The activation after reserving a dynamic block of `bytes` bytes with
mark `mk` (docs/design/VLA.md section 4.4): the block's extent starts at
`sp - N`, `N` the reservation rounded up to 16, and the stack pointer
becomes `sp - N - O`, below the outgoing area `O` of the frame. -/
def Act.push (a : Act) (bytes : Nat) (mk : Option Nat) : Act :=
  { a with sp := a.sp - dynRound bytes - a.frame.outArea, dyn := ⟨a.sp - dynRound bytes, bytes, mk⟩ :: a.dyn }

/-- The size register of a dynamic allocation (`dynAlloc`, `alloca`);
none for any other instruction. -/
def Instr.dynSizeReg : Instr → Option VReg
  | .dynAlloc _ _ n | .alloca _ n => some n
  | _ => none

/-- A suspended activation. -/
inductive Frame where
  /-- At an internal call: the result goes to `ret`, then `rest` and `term`. -/
  | internal (a : Act) (ret : Option (Bits × Bool × Option VReg)) (rest : List Instr) (term : Term)
  /-- At an external call. -/
  | pending (a : Act) (ret : Option (Bits × Bool × Option VReg)) (rest : List Instr) (term : Term)

/-- The reserved bytes of the suspended activations: each frame's own
bytes, and a pending external call's alignment pad
`[frameBase sp, sp)`. -/
def stkReserved : List Frame → Nat → Bool
  | [], _ => false
  | .internal a _ _ _ :: stk, x => a.reserved x || stkReserved stk x
  | .pending a _ _ _ :: stk, x =>
      a.reserved x || (decide (frameBase a.sp ≤ x) && decide (x < a.sp)) || stkReserved stk x

/-- The highest stack pointer the share of the stack
(`EnvStack.windows`) lets the environment call in with: at a pending
external call, the aligned stack pointer of the call; otherwise its
own. -/
def envTop : List Frame → Nat → Nat
  | .pending .. :: _, sp => frameBase sp
  | _, sp => sp

/-- The stack pointers of the pending external calls of a call stack,
innermost first (as `Cfg.pendSps`): their argument windows are the
environment's (`Flat.inWindows`). -/
def pendSps : List Frame → List Nat
  | [] => []
  | .internal .. :: stk => pendSps stk
  | .pending a .. :: stk => a.sp :: pendSps stk

/-- The frame base of the outermost activation of `a`'s chain on call
stack `stk` (as `Cfg.chainBase`): `a`, or the outermost of the internal
callers above it. -/
def chainBase : Act → List Frame → Nat
  | _, .internal c .. :: stk => chainBase c stk
  | a, _ => a.base

/-- The reserved bytes the environment's listed reads and writes may
not touch at a wait state with call stack `stk` (as `Cfg.envReserved`): the
suspended frames' reserved bytes outside every pending call's argument
window. The windows leave the return addresses and the saved registers
reserved only for frames whose outgoing area lies at their bottom, below
the rest, as emission's do (`Proof.Emit.FrameOK.out_le`, as
`Bridge.FrameLayout.WF.out` asks of the flat layout); the semantics does
not check it, and the refinements are proved for those layouts. -/
def envReserved (FL : FlatLayout) (stk : List Frame) (x : Nat) : Bool :=
  stkReserved stk x && !inWindows FL.top (pendSps stk) x

/-- The bytes a program access may not touch while activation `a` runs
on call stack `stk` (as `Cfg.accReserved`): its own and the suspended
frames' reserved bytes, except those of a pending call's argument window
that a live allocation of the environment covers. -/
def accReserved (FL : FlatLayout) (a : Act) (stk : List Frame) (x : Nat) : Bool :=
  (a.reserved x || stkReserved stk x) && !(inHeap a.heap x && inWindows FL.top (pendSps stk) x)

/-- The bytes an ordinary program access (`exec`, and a branch's memory
operand) may not touch while activation `a` runs on call stack `stk` (as
`Cfg.entryReserved` for the related flat activation and stack; not as
`Cfg.ordReserved`, which adds the live frames' volatile slot bytes):
those of `accReserved`, and the volatile bytes of the units' static
objects (`FlatLayout.volB`). A volatile access (`vexec`)
is checked against `accReserved` only; a `vstore`'s memory source, an
ordinary read, against `ordReserved`. -/
def ordReserved (FL : FlatLayout) (a : Act) (stk : List Frame) (x : Nat) : Bool :=
  accReserved FL a stk x || FL.volB x

/-- The volatile bytes an access may hit while activation `a` runs on
call stack `stk`: the units' static objects' (`FlatLayout.volB`) only,
as `ordReserved`'s. For ordinary accesses `Mx` refuses fewer bytes than
the flat machine, which adds the live frames' volatile slot bytes
(`Bridge.slotVolB`, in `Cfg.volAllB`): selection's reservation is
`Cfg.entryReserved` (`Proof/Select/Rel.lean`, `rsv_eq`), below every
flat instruction's (`Cfg.instrReserved_ge`). `Mx` erases the `.entry`
kind of a volatile parameter's entry read, which those bytes in
`ordReserved` would make go wrong, and `Mx.Func` has no tables to type
the slots. An atomic access to a slot's volatile byte, by contrast,
would make no event here where the flat machine makes one; atomics are
not selected yet, and giving the hit those bytes is the entry condition
of selecting them (docs/design/ATOMICS.md, A4), not the third volatile
flip's. Each is ordinary-reserved (`volByte_ord`). -/
def volByte (FL : FlatLayout) (_a : Act) (_stk : List Frame) (x : Nat) : Bool := FL.volB x

theorem volByte_ord {FL : FlatLayout} {a : Act} {stk : List Frame} {x : Nat} (h : volByte FL a stk x = true) :
    ordReserved FL a stk x = true := by
  simp [ordReserved, show FL.volB x = true from h]

/-- **The stack nobody owns**, a parameter of the semantics: the part of
the stack that the environment may use while it has control, at a wait
state with call stack `stk`, bound `sp` and live allocations `h`.
`free stk sp h` holds the bytes it may change unlisted (`EnvResp` reads
it with the allocations before its operations, then with those after
them; `EnvRespBad`, which has only the first unlisted change, with those
before), which a snapshot leaves unconstrained (`SnapAt`, with the
returning activation's allocations); `top stk sp h` the stack tops it may
call in with (`EnvSP`, which adds the alignment and the room above the
guard), which `Step.callIn` and `Step.callInFault` read with the
allocations after the call in's operations. The live allocations are an
argument so that an instance can leave out the stack buffers the
environment announces; any disjointness from reserved bytes or
allocations is the instance's (`EnvStack.windows` leaves out the live
allocations). -/
structure EnvStack where
  free : List Frame → Nat → Heap → Nat → Prop
  top : List Frame → Nat → Heap → Nat → Prop

/-- The share of the stack the units leave the environment (as the flat
`Cfg` semantics' `Flat.EnvFree`): the free stack `[FL.stackLo, sp)` below
the bound and every pending call's argument window (`Flat.inWindows`),
outside the live allocations; calls in at or below `envTop`. -/
def EnvStack.windows (FL : FlatLayout) : EnvStack where
  free stk sp h := EnvFree FL.stackLo FL.top sp (pendSps stk) h
  top stk sp _ sp' := sp' ≤ envTop stk sp

@[simp] theorem EnvStack.windows_free {FL : FlatLayout} {stk : List Frame} {sp : Nat} {h : Heap} {x : Nat} :
    (EnvStack.windows FL).free stk sp h x ↔ EnvFree FL.stackLo FL.top sp (pendSps stk) h x := Iff.rfl

theorem EnvStack.windows_free_fn {FL : FlatLayout} {stk : List Frame} :
    (EnvStack.windows FL).free stk = fun sp h => EnvFree FL.stackLo FL.top sp (pendSps stk) h := rfl

@[simp] theorem EnvStack.windows_top {FL : FlatLayout} {stk : List Frame} {sp : Nat} {h : Heap} {sp' : Nat} :
    (EnvStack.windows FL).top stk sp h sp' ↔ sp' ≤ envTop stk sp := Iff.rfl

instance {FL : FlatLayout} {stk : List Frame} {sp : Nat} {h : Heap} {x : Nat} :
    Decidable ((EnvStack.windows FL).free stk sp h x) := inferInstanceAs (Decidable (EnvFree _ _ _ _ _ _))

instance {FL : FlatLayout} {stk : List Frame} {sp : Nat} {h : Heap} {sp' : Nat} :
    Decidable ((EnvStack.windows FL).top stk sp h sp') := inferInstanceAs (Decidable (_ ≤ _))

/-- **The snapshot at a return to the environment** (`C.Event.retOut`,
as `Cfg.SnapAt`): `s` holds the memory `m` the environment resumes with
(at a wait state with bound `sp` and live allocations `h`) at every byte
that is neither the environment's (`O.free stk sp h`; under
`EnvStack.windows`, the free stack `[FL.stackLo, sp)` and the pending
calls' argument windows, outside `h`) nor a reserved byte of the
suspended frames `stk` (an alignment pad included) outside the stack
buffers the environment announced in an argument window; under
`EnvStack.windows`, an unreserved byte at `sp` outside every argument
window must agree. Those
are the bytes where emission keeps `Mx`'s memory (the byte equality of
`Proof.Emit.WaitAgree`). The environment's bytes and those reserved
bytes are unconstrained. -/
def SnapAt (FL : FlatLayout) (O : EnvStack) (stk : List Frame) (sp : Nat) (h : Heap) (m : FMem) (s : C.Snapshot) :
    Prop :=
  ∀ x, (stkReserved stk x && !(inHeap h x && inWindows FL.top (pendSps stk) x)) = false → ¬ O.free stk sp h x →
    s x = m x

inductive State where
  /-- Running `code` then `term` in activation `a`. -/
  | run (a : Act) (code : List Instr) (term : Term) (stk : List Frame) (m : FMem)
  /-- The environment has control; `sp` is its free-stack bound, `heap`
  its live allocations. -/
  | wait (stk : List Frame) (m : FMem) (sp : Nat) (heap : Heap)
  /-- Stack exhaustion, witnessed by a frame reaching the guard. -/
  | fault
  /-- Undefined behaviour. -/
  | wrong
  /-- The environment broke its contract. -/
  | envWrong
  /-- The environment terminated the process. -/
  | halted
  /-- The program has trapped (`Term.trap`). -/
  | trapped

/-- The result of a deterministic computation: a value, undefined
behaviour, or no step. -/
inductive Res (α : Type) where
  | ok (x : α)
  | wrong
  | stuck

instance : Monad Res where
  pure := .ok
  bind x f := match x with
    | .ok a => f a
    | .wrong => .wrong
    | .stuck => .stuck

/-- An address as a result: `none` (an undeclared slot, a symbol without
an address) is undefined, not stuck, so that `Mx` is defined wherever
the machine code it is emitted to may run without a well-formedness
hypothesis on the unit (lane E's per-instruction obligation). `Mx` is
the more defined side of `Select.correct`, which therefore does not
mind. -/
def Res.ofOption {α : Type} : Option α → Res α
  | some x => .ok x
  | none => .wrong

/-- Condition codes on the low `w` bits. -/
def Cond.eval {w : Bits} : Cond → BitVec w.n → BitVec w.n → Bool
  | .e, x, y => x == y
  | .ne, x, y => x != y
  | .l, x, y => x.slt y
  | .le, x, y => x.sle y
  | .g, x, y => y.slt x
  | .ge, x, y => y.sle x
  | .b, x, y => x.ult y
  | .be, x, y => x.ule y
  | .a, x, y => y.ult x
  | .ae, x, y => y.ule x

def Alu.eval {n : Nat} : Alu → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .imul, a, b => a * b

/-- A locked read-modify-write's new value (`Instr.alock`). -/
def LockOp.eval {n : Nat} : LockOp → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b

/-- A shift at width `w` by `c`, already masked. -/
def ShiftOp.eval {n : Nat} : ShiftOp → BitVec n → Nat → BitVec n
  | .shl, a, c => a <<< c
  | .shr, a, c => a >>> c
  | .sar, a, c => a.sshiftRight c

/-- The hardware's masking of a shift count: modulo 64 for 64-bit
shifts, modulo 32 otherwise (Intel SDM, SAL/SAR/SHL/SHR). -/
def shiftMask (w : Bits) (c : BitVec 64) : Nat :=
  (c.setWidth 8).toNat % (if w = .b64 then 64 else 32)

/-- The ABI value of `w` bits `x` of class SSE (`flt`, a floating value)
or INTEGER. -/
def abiOf (flt : Bool) (w : Bits) (x : BitVec w.n) : C.AbiVal := if flt then .sse w.n x else .mk w.n x

/-- The arguments of a call as ABI values, each of its class. -/
def abiArgs (ρ : Regs) (args : List Arg) : List C.AbiVal :=
  args.map fun x => abiOf x.flt x.w (low x.w (ρ x.reg))

/-- ABI values fit parameters of classes `fl` (`Func.pflt`): same number,
same widths, same classes. -/
def argsFit : List (Bits × VReg) → List Bool → List C.AbiVal → Bool
  | [], [], [] => true
  | (w, _) :: ps, false :: fl, .mk n _ :: vs => n == w.n && argsFit ps fl vs
  | (w, _) :: ps, true :: fl, .sse n _ :: vs => n == w.n && argsFit ps fl vs
  | _, _, _ => false

/-- Registers holding ABI values in their low bits (the bits above are
any bits), of either class. -/
def ArgsIn : List (Bits × VReg) → List C.AbiVal → Regs → Prop
  | [], [], _ => True
  | (w, r) :: ps, .mk n x :: vs, ρ => ∃ h : n = w.n, low w (ρ r) = h ▸ x ∧ ArgsIn ps vs ρ
  | (w, r) :: ps, .sse n x :: vs, ρ => ∃ h : n = w.n, low w (ρ r) = h ▸ x ∧ ArgsIn ps vs ρ
  | _, _, _ => False

/-- A result in register `r` at width `w` and class `fl`, when `v` is a
value of that width and class (`abiOf`); otherwise (no value, or
another shape: an internal callee that returns nothing or a narrower
value) any value. -/
def ResultIn (ρ ρ' : Regs) : Option (Bits × Bool × Option VReg) → Option C.AbiVal → Prop
  | some (w, fl, some r), v => ∃ y, ρ' = ρ.set r y ∧ ∀ x : BitVec w.n, v = some (abiOf fl w x) → low w y = x
  | _, _ => ρ' = ρ

/-- **The shape rule for a return** (as `Cfg.RetFits`): the result of an
external call has the call's result width and class (`none` for
`void`), whether or not it is used. Any other response is no response
at all, neither a step nor a violation (`EnvWrong`); Mx has no
aggregate values. -/
def resultFits : Option (Bits × Bool × Option VReg) → Option C.AbiVal → Bool
  | none, none => true
  | some (w, false, _), some (.mk n _) => n == w.n
  | some (w, true, _), some (.sse n _) => n == w.n
  | _, _ => false

/-- The shape of a value of width `w` and class `fl` (`true`: SSE). -/
def shapeOf (fl : Bool) (w : Bits) : C.AbiShape := if fl then .sse w.n else .int w.n

/-- **The shape rule for a call in's arguments** (as `Cfg.ArgsFit`): one
value per parameter, of its width and class (`fl`, `Func.pflt`). The
class list has one entry per parameter for a function of `Func.Ok` (both
come from its signature); for lists of other lengths `zipWith` keeps the
shorter. -/
def ArgsShape (ps : List (Bits × VReg)) (fl : List Bool) (args : List C.AbiVal) : Prop :=
  List.zipWith (fun p f => shapeOf f p.1) ps fl = args.map C.AbiVal.shape

/-- Arguments that fit (`argsFit`) have the parameters' shapes. -/
theorem argsShape_of_argsFit : ∀ {ps : List (Bits × VReg)} {fl : List Bool} {args : List C.AbiVal},
    argsFit ps fl args = true → ArgsShape ps fl args
  | [], [], [], _ => rfl
  | (w, _) :: ps, f :: fl, v :: vs, h => by
    have key : ∀ (b : Bool), f = b → shapeOf f w = v.shape ∧ argsFit ps fl vs = true := by
      intro b hb
      subst hb
      cases f <;> cases v <;> simp only [argsFit, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h <;>
        first | exact absurd h id | (obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩)
    obtain ⟨h1, h2⟩ := key f rfl
    have := argsShape_of_argsFit h2
    simp only [ArgsShape, List.zipWith_cons_cons, List.map_cons, List.cons.injEq] at this ⊢
    exact ⟨h1, this⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [argsFit] at h

/-- The stack pointers the environment may call in with: 16-byte
aligned, above the guard with room for a return address, and where the
environment's share of the stack `O` puts a call in's stack top (at a
wait state with call stack `stk` and bound `sp`, with `h` the live
allocations after the call in's operations; under `EnvStack.windows` at or below `envTop`,
as `Cfg.EnvSP`). -/
def EnvSP (FL : FlatLayout) (O : EnvStack) (stk : List Frame) (sp : Nat) (h : Heap) (sp' : Nat) : Prop :=
  sp' % 16 = 0 ∧ FL.stackLo + 8 ≤ sp' ∧ O.top stk sp h sp'

/-! ### Instructions -/

section Semantics

variable (P : List Unit) (FL : FlatLayout) (O : EnvStack)

/-- The bytes of the read-only globals the units define. -/
def readOnly (x : Nat) : Bool :=
  P.zipIdx.any fun (u, i) => u.globals.any fun g =>
    g.readOnly && g.init.isSome && match FL.symAddr (Cfg.symOfRef i g.name) with
      | some b => decide (b ≤ x) && decide (x < b + g.size)
      | none => false

/-- Every symbol of the units, with its size, in unit order (as
`Bridge.symsOf` for `Cfg` units). -/
def symsOf : List (C.Sym × Nat) :=
  P.zipIdx.flatMap fun (g, u) =>
    g.globals.map (fun x => (Cfg.symOfRef u x.name, x.size)) ++
      g.decls.map (fun d => (Cfg.symOfRef u d.name, 1)) ++ g.funcs.map (fun f => (Cfg.symOfRef u f.name, 1))

/-- The bytes a program store may write, with the environment's live
allocations `h` (as `Cfg.writableB`): the stack, the extent of every
object the units define or declare that is not read-only, and the
environment's live allocations outside the extent of every symbol of
the units. Every other byte (foreign read-only data, padding inside the
units' read-only data, code) is not known to be writable, and the
machine may fault there: a store to it is undefined. -/
def writable (h : Heap) (x : Nat) : Bool :=
  decide (FL.stackLo ≤ x ∧ x < FL.top) ||
    (P.zipIdx.any fun (u, i) => u.globals.any fun g => !g.readOnly && covers (FL.symAddr (Cfg.symOfRef i g.name)) g.size x) ||
    (inHeap h x && !(symsOf P).any fun (s, n) => covers (FL.symAddr s) n x)

/-- The value of the base of a memory operand. -/
def baseVal (a : Act) : Base → Option (BitVec 64)
  | .reg r => some (a.regs r)
  | .slot s => (a.frame.slotOff s).map fun off => BitVec.ofNat 64 (a.base - off)
  | .sym g => (FL.symAddr (Cfg.symOfRef a.unit g)).map (BitVec.ofNat 64)
  | .regSave => a.frame.vaOff.map fun r => BitVec.ofNat 64 (a.base - r)
  | .inArgs => some (BitVec.ofNat 64 a.base)

/-- The address of a memory operand, modulo `2 ^ 64`. -/
def addrOf (a : Act) (x : Addr) : Option Nat :=
  (baseVal FL a x.base).map fun b =>
    let i : BitVec 64 := match x.index with
      | none => 0
      | some (r, sc) => a.regs r * BitVec.ofNat 64 sc.n
    (b + i + BitVec.ofInt 64 x.disp).toNat

/-- Read `n` bytes at `x` for the program: undefined if one is reserved
(`R`) or unmapped. -/
def loadBytes (R : Nat → Bool) (m : FMem) (x n : Nat) : Res (List (BitVec 8)) :=
  if touches R x n then .wrong
  else match readBytes m x n with
    | some bs => .ok bs
    | none => .wrong

/-- Write bytes at `x` for the program: undefined if one is reserved
(`R`), not writable (`ro`: `exec` passes the bytes not `writable`) or
unmapped. -/
def storeBytes (R ro : Nat → Bool) (m : FMem) (x : Nat) (bs : List (BitVec 8)) : Res FMem :=
  if touches R x bs.length || touches ro x bs.length then .wrong
  else match writeBytes m x bs with
    | some m' => .ok m'
    | none => .wrong

/-- The 64-bit value of an operand read at width `w` (the low `w` bits
are meaningful; a memory operand reads `w`'s bytes, zero-extended). -/
def readOp (R : Nat → Bool) (a : Act) (m : FMem) (w : Bits) : Opnd → Res (BitVec 64)
  | .reg r => .ok (a.regs r)
  | .imm v => .ok v
  | .mem x => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      pure (ofBytes bs)

/-- The bits of format `f` a register holds: its low `f.bits` bits. -/
def fget (f : C.FFmt) (v : BitVec 64) : BitVec f.bits := v.setWidth f.bits

/-- A value of format `f` in a register: zero-extended to 64 bits (a
binary32 value's upper half is zero, docs/design/FLOATS.md, section 9). -/
def fput {f : C.FFmt} (x : BitVec f.bits) : BitVec 64 := x.setWidth 64

/-- One instruction other than a call, a volatile access (`vexec`) or a
dynamic-stack instruction (`Step.dynAlloc` and the rules after it), in
activation `a` with the reserved bytes `R`: the new registers and
memory. -/
def exec (R : Nat → Bool) (a : Act) (m : FMem) : Instr → Res (Regs × FMem)
  | .mov w dst src => do
      let v ← readOp FL R a m w src
      pure (a.regs.setW w dst (low w v), m)
  | .store w x src => do
      let v ← readOp FL R a m w src
      let p ← Res.ofOption (addrOf FL a x)
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w v)
      pure (a.regs, m')
  | .movx e w dst src => do
      let v ← readOp FL R a m w src
      let x := low w v
      pure (a.regs.set dst (match e with | .zero => x.zeroExtend 64 | .sign => x.signExtend 64), m)
  | .lea dst x => do
      let p ← Res.ofOption (addrOf FL a x)
      pure (a.regs.set dst (BitVec.ofNat 64 p), m)
  | .alu op w dst x y => do
      let v ← readOp FL R a m w y
      pure (a.regs.setW w dst (op.eval (low w (a.regs x)) (low w v)), m)
  | .neg w dst x => pure (a.regs.setW w dst (- low w (a.regs x)), m)
  | .not w dst x => pure (a.regs.setW w dst (~~~ low w (a.regs x)), m)
  | .div signed w q r x y =>
      let n := low w (a.regs x)
      let d := low w (a.regs y)
      if d = 0 then .wrong
      else if signed ∧ n = BitVec.intMin w.n ∧ d = BitVec.allOnes w.n then .wrong
      else
        let qv := if signed then n.sdiv d else n.udiv d
        let rv := if signed then n.srem d else n.umod d
        let ρ₁ := match q with | some q => a.regs.setW w q qv | none => a.regs
        let ρ₂ := match r with | some r => ρ₁.setW w r rv | none => ρ₁
        pure (ρ₂, m)
  | .shift op w dst x c => do
      let cv ← readOp FL R a m .b8 c
      pure (a.regs.setW w dst (op.eval (low w (a.regs x)) (shiftMask w cv)), m)
  | .setcc w c dst x y => do
      let v ← readOp FL R a m w y
      pure (a.regs.setW .b32 dst (if c.eval (low w (a.regs x)) (low w v) then 1 else 0), m)
  | .fbin f op dst x y =>
      pure (a.regs.set dst (fput (farithBits op f (fget f (a.regs x)) (fget f (a.regs y)))), m)
  | .fneg f dst x => do
      let v ← Res.ofOption ((C.fltNeg f (fltVal f (fget f (a.regs x)))).bind (fltBits f))
      pure (a.regs.set dst (fput v), m)
  | .fcvt f f' dst x => pure (a.regs.set dst (fput (fconvBits f f' (fget f (a.regs x)))), m)
  | .itof w s f dst x => do
      let v ← Res.ofOption (fltBits f (intToFltS s f (ival s (low w (a.regs x)))))
      pure (a.regs.set dst (fput v), m)
  | .ftoi f w s dst x => do
      -- Truncated value out of the type's range, a NaN or an infinity:
      -- undefined in C (C17 6.3.1.4p1), so the flat source has no
      -- value there and reaches undefined behaviour too.
      let r ← Res.ofOption (fltToIntS w s f (fltVal f (fget f (a.regs x))))
      pure (a.regs.setW w dst (BitVec.ofInt w.n r), m)
  | .fsetcc f op dst x y => do
      let c ← Res.ofOption (C.fltCmp f op.op (fltVal f (fget f (a.regs x))) (fltVal f (fget f (a.regs y))))
      pure (a.regs.setW .b32 dst (boolBits c), m)
  | .ftest f dst x => do
      let c ← Res.ofOption (C.fltTruth (fltVal f (fget f (a.regs x))))
      pure (a.regs.setW .b32 dst (boolBits c), m)
  -- Atomics (docs/design/ATOMICS.md, PR A3): ordinary accesses under the
  -- sequential semantics. A load reads as `mov` from memory, a store
  -- writes as `store`; a read-modify-write reads the object's `w.bytes`
  -- bytes and writes the new ones in one step, then (`axchg`, `axadd`)
  -- writes its destination (every register is read before it).
  | .aload w dst x => do
      let v ← readOp FL R a m w (.mem x)
      pure (a.regs.setW w dst (low w v), m)
  | .astore w _ x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs src))
      pure (a.regs, m')
  | .axchg w dst x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs src))
      pure (a.regs.setW w dst (low w (ofBytes bs)), m')
  | .axadd sub w dst x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      let old := low w (ofBytes bs)
      let y := low w (a.regs src)
      let new := if sub then old - y else old + y
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (new.setWidth 64))
      pure (a.regs.setW w dst old, m')
  | .alock op w x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      let new := op.eval (low w (ofBytes bs)) (low w (a.regs src))
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (new.setWidth 64))
      pure (a.regs, m')
  | .afence => pure (a.regs, m)
  | .call .. | .callInd .. | .vload .. | .vstore .. | .dynAlloc .. | .alloca .. | .release .. => .stuck

/-- **A volatile access** (volatile part (c)), in activation `a` with
the reserved bytes `R` of the volatile access itself and `Ro` of an
ordinary read (a `vstore`'s memory source, which is not volatile:
`Step.vol` gives it `ordReserved`, so it may not read a volatile byte):
its event, and the new registers and memory. A
`vload` reads as `mov` from memory and a `vstore` writes as `store`,
with the same checks; when they pass, the event is the access's
(`C.Event.vol`: the address, and the bits read or written at the
access's width, as `.mk`), and when one fails the result is `.wrong`,
with no event (`Step.volWrong`, silent).
Every other instruction has none (`.stuck`). -/
def vexec (R Ro : Nat → Bool) (a : Act) (m : FMem) : Instr → Res (C.Event × Regs × FMem)
  | .vload w dst x => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      pure (.vol false p (.mk w.n (low w (ofBytes bs))), a.regs.setW w dst (low w (ofBytes bs)), m)
  | .vstore w x src => do
      let v ← readOp FL Ro a m w src
      let p ← Res.ofOption (addrOf FL a x)
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w v)
      pure (.vol true p (.mk w.n (low w v)), a.regs, m')
  | _ => .stuck

/-- **An atomic access that hits a volatile byte** (`aload`, `astore`,
`axchg`, `axadd`, `alock` whose `w.bytes` bytes touch `volByte`; as the
flat machine's `FAct.atomHit`, docs/design/ATOMICS.md, A5-1c-iii-b).
`false` for every other instruction, and where the address does not
evaluate. -/
def atomHit (a : Act) (stk : List Frame) : Instr → Bool
  | .aload w _ x | .astore w _ x _ | .axchg w _ x _ | .axadd _ w _ x _ | .alock _ w x _ =>
      match addrOf FL a x with
      | some p => touches (volByte FL a stk) p w.bytes
      | none => false
  | _ => false

/-- **The event evaluator of an atomic access**, with the reserved
bytes `R` (`accReserved`, as `vexec`'s access): its event, and the new
registers and memory. It does not check the hit itself: the step
constructors that use it (`Step.atomVol`, `Step.atomVolWrong`) ask
`atomHit`. It reads and writes as `exec` does; a
load makes `vload`'s event (`C.Event.vol false`), a store `vstore`'s
(`vol true`), and an exchange or read-modify-write one `volRMW` event
with the old and the new word (as `Cfg.FAct.avinstr`). When a check
fails the result is `.wrong`, with no event (`Step.atomVolWrong`).
Every other instruction has none (`.stuck`). -/
def aexec (R : Nat → Bool) (a : Act) (m : FMem) : Instr → Res (C.Event × Regs × FMem)
  | .aload w dst x => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      pure (.vol false p (.mk w.n (low w (ofBytes bs))), a.regs.setW w dst (low w (ofBytes bs)), m)
  | .astore w _ x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs src))
      pure (.vol true p (.mk w.n (low w (a.regs src))), a.regs, m')
  | .axchg w dst x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs src))
      pure (.volRMW p (.mk w.n (low w (ofBytes bs))) (.mk w.n (low w (a.regs src))),
        a.regs.setW w dst (low w (ofBytes bs)), m')
  | .axadd sub w dst x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      let old := low w (ofBytes bs)
      let y := low w (a.regs src)
      let new := if sub then old - y else old + y
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (new.setWidth 64))
      pure (.volRMW p (.mk w.n old) (.mk w.n new), a.regs.setW w dst old, m')
  | .alock op w x src => do
      let p ← Res.ofOption (addrOf FL a x)
      let bs ← loadBytes R m p w.bytes
      let old := low w (ofBytes bs)
      let new := op.eval old (low w (a.regs src))
      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (new.setWidth 64))
      pure (.volRMW p (.mk w.n old) (.mk w.n new), a.regs, m')
  | _ => .stuck

/-- An instruction that is no atomic operation hits no volatile byte. -/
theorem atomHit_of_not_atomic {a : Act} {stk : List Frame} {i : Instr} (h : i.isAtomic = false) :
    atomHit FL a stk i = false := by
  cases i <;> simp_all [Instr.isAtomic, atomHit]

/-- A superset of touched bytes is touched. -/
theorem touches_mono' {R V : Nat → Bool} (h : ∀ x, V x = true → R x = true) {a n : Nat}
    (hv : touches V a n = true) : touches R a n = true := by
  simp only [touches, List.any_eq_true] at hv ⊢
  obtain ⟨i, hi, hx⟩ := hv
  exact ⟨i, hi, h _ hx⟩

/-- An atomic access that hits a volatile byte has no ordinary step:
`ordReserved` holds the bytes it touches. -/
theorem exec_wrong_of_atomHit {a : Act} {stk : List Frame} {m : FMem} {i : Instr}
    (h : atomHit FL a stk i = true) : exec P FL (ordReserved FL a stk) a m i = .wrong := by
  have hR : ∀ {x n : Nat}, touches (volByte FL a stk) x n = true → touches (ordReserved FL a stk) x n = true :=
    touches_mono' fun _ hx => volByte_ord hx
  cases i with
  | aload w d x | astore w o x s | axchg w d x s | axadd sub w d x s | alock op w x s =>
    simp only [atomHit] at h
    cases hp : addrOf FL a x with
    | none => simp [hp] at h
    | some p =>
      simp only [hp] at h
      simp [exec, readOp, hp, loadBytes, storeBytes, bytesOf, hR h, bind, Res.ofOption]
  | _ => simp [atomHit] at h

/-- An instruction is run by at most one of `exec` and `vexec`. -/
theorem exec_or_vexec_stuck (R R' Ro : Nat → Bool) (a : Act) (m : FMem) (i : Instr) :
    exec P FL R a m i = .stuck ∨ vexec P FL R' Ro a m i = .stuck := by
  cases i <;> first | exact .inr rfl | exact .inl rfl

/-- Assign values to parameters simultaneously. -/
def assignParams (ρ : Regs) : List VReg → List (BitVec 64) → Regs
  | p :: ps, v :: vs => (assignParams ρ ps vs).set p v
  | _, _ => ρ

/-- Take an edge: the target block, its parameters assigned the values
of the arguments (simultaneously, so a loop's back edge may permute its
registers); no step if the block is missing or the arity differs. -/
def takeEdge (a : Act) (e : Edge) : Option (Regs × Block) :=
  (a.fn.block e.target).bind fun b =>
    if b.params.length = e.args.length then
      -- Later parameters win on duplicates; `Mx.Ok` rules duplicates out.
      some (assignParams a.regs b.params.reverse (e.args.map a.regs).reverse, b)
    else none

/-- The function definitions of the units, with their unit. -/
def funcsOf : List (Nat × Func) := P.zipIdx.flatMap fun (g, u) => g.funcs.map (u, ·)

/-- `s` is a function symbol of the units (declared or defined). -/
def isFuncSym (s : C.Sym) : Bool :=
  P.zipIdx.any fun (g, u) => g.decls.any (fun d => Cfg.symOfRef u d.name == s) ||
    g.funcs.any (fun f => Cfg.symOfRef u f.name == s)

/-- The definition of the function symbol `s`, with its unit. -/
def findDef (s : C.Sym) : Option (Nat × Func) := (funcsOf P).find? fun (u, f) => Cfg.symOfRef u f.name == s

/-- The function a direct call from unit `u` runs. -/
def findDirect (u : Nat) (f : SymRef) : Option (Nat × Func) := findDef P (Cfg.symOfRef u f)

/-- An external call of `name` with arguments `args` and result `ret`
fits every declaration of `name` with external linkage in the units: the
arguments have the widths and classes of its parameters (for a variadic
declaration, they start with them: `Lc.DeclSigOK`), and the call's
result has the width and class of its result (`Lc.ExtSigOK` of the
call's signature, after selection). A call's result records the
signature's result type whether its value is taken or discarded: a
discarded `double` result is `some (.b64, true, none)`, and `ret = none`
is a `void` result, which fits only a `void` declaration. -/
def declFits (name : String) (args : List Arg) (ret : Option (Bits × Bool × Option VReg)) : Bool :=
  P.all fun u => u.decls.all fun d => d.name != { name, internal := false } ||
    ((if d.variadic then (d.sig.params.map (fun t => ((width t).n, t.isFlt))).isPrefixOf (args.map fun a => (a.w.n, a.flt))
      else d.sig.params.map (fun t => ((width t).n, t.isFlt)) == args.map fun a => (a.w.n, a.flt)) &&
      d.sig.ret.map (fun t => ((width t).n, t.isFlt)) == ret.map fun r => (r.1.n, r.2.1))

/-- The function symbol at address `x`, for an indirect call. -/
def symAt (x : Nat) : Option C.Sym :=
  ((symsOf P).find? fun (s, _) => isFuncSym P s && FL.symAddr s == some x).map (·.1)

/-- The function the environment calls at address `fa`: the function the
units define whose symbol the layout puts at `fa` (as
`Cfg.findByAddr`). -/
def findByAddr (fa : Nat) : Option (Nat × Func) :=
  (funcsOf P).find? fun (u, fn) => FL.symAddr (Cfg.symOfRef u fn.name) == some fa

/-- A new activation of `fn` of unit `u` with frame base `B`, entering
its entry block. -/
def enter (u : Nat) (fn : Func) (fr : FrameLayout) (B outSP : Nat) (ρ : Regs) (h : Heap) : Act :=
  { unit := u, fn, base := B, frame := fr, outSP, regs := ρ, heap := h, sp := B - fr.size, dyn := [] }

/-- The environment's operations at a wait state (call stack `stk`, stack
pointer `sp`, live allocations `h`): its unlisted changes to the free
stack (`O.free`) and its private bytes, its operations, and its unlisted
changes again, to the free stack and private bytes as the operations
left its allocations (as `Cfg.EnvResp`). The units' memory is not
protected from allocation here (`EnvOps`'s owned bytes are none). -/
def EnvResp (stk : List Frame) (sp : Nat) (m : FMem) (h : Heap) (ops : List C.EnvOp) (m' : FMem) : Prop :=
  ∃ m₁ m₂, Scribble (FL.Private (symsOf P) h) (O.free stk sp h) m m₁ ∧
    EnvOps (fun x => envReserved FL stk x = true) (fun _ => False) (fun x => readOnly P FL x = true) m₁ ops m₂ ∧
    Scribble (FL.Private (symsOf P) (heapAfter h ops)) (O.free stk sp (heapAfter h ops)) m₂ m'

def EnvRespBad (stk : List Frame) (sp : Nat) (m : FMem) (h : Heap) (ops : List C.EnvOp) : Prop :=
  ∃ m₁, Scribble (FL.Private (symsOf P) h) (O.free stk sp h) m m₁ ∧
    EnvBadOps (fun x => envReserved FL stk x = true) (fun _ => False) (fun x => readOnly P FL x = true) m₁ ops

/-- The shape rule for a call in (as `Cfg.FCallInShape`): where no
function the environment may call is (none, or a variadic one), any
arguments; at a function, its parameters' shapes. -/
def CallInShape (fa : Nat) (args : List C.AbiVal) : Prop :=
  findByAddr P FL fa = none ∨ (∃ u fn, findByAddr P FL fa = some (u, fn) ∧ fn.va.isSome) ∨
    ∃ u fn, findByAddr P FL fa = some (u, fn) ∧ fn.va = none ∧ ArgsShape fn.params fn.pflt args

/-- The environment broke its contract with event `ev`, at a wait state
with call stack `stk`, memory `m` and stack pointer `sp`: a return to a
pending external call or a call in whose first impermissible operation
touches reserved, read-only or unmapped bytes, or a call in whose values
of the parameters' shapes are not their values (an `unread` one), or operations during a pending external call
(`envStep`) whose first impermissible operation does; or a call in at an
address where the units define no function or a variadic one, after permitted operations (as `Cfg.EnvWrong`); or an `exit` or `abort` whose operations are impermissible. A response without the shapes of the pending call's result is none (`resultFits`), and so is a call in without the shapes of the parameters of a function it can enter (`CallInShape`); at no function or a variadic one any shape is a call in, and a violation (a 64-bit argument for `vinc(int, ...)`'s `int`, `SemTests.callIn_va_wide_envBad`). -/
def EnvWrong (stk : List Frame) (m : FMem) (sp : Nat) (h : Heap) : C.Event → Prop
  | .extRet v ops => ∃ a r rest t stk', stk = .pending a r rest t :: stk' ∧ resultFits r v = true ∧
      EnvRespBad P FL O stk sp m h ops
  | .callIn fa args ops _ _ => CallInShape P FL fa args ∧ (
      EnvRespBad P FL O stk sp m h ops ∨ (∃ m', EnvResp P FL O stk sp m h ops m' ∧ findByAddr P FL fa = none) ∨
        (∃ u fn m', findByAddr P FL fa = some (u, fn) ∧ EnvResp P FL O stk sp m h ops m' ∧ fn.va.isSome) ∨
        ∃ u fn m', findByAddr P FL fa = some (u, fn) ∧ EnvResp P FL O stk sp m h ops m' ∧
          argsFit fn.params fn.pflt args = false)
  | .exit _ ops | .abort ops => EnvRespBad P FL O stk sp m h ops
  | .envStep ops => ∃ a r rest t stk', stk = .pending a r rest t :: stk' ∧ EnvRespBad P FL O stk sp m h ops
  | _ => False

/-- The step relation. -/
inductive Step : State → Option C.Event → State → Prop
  /-- An instruction other than a call, a volatile access or a
  dynamic-stack instruction (each has its own rules below). On an atomic
  access that hits a volatile byte, `exec` evaluates to `.wrong`
  (`exec_wrong_of_atomHit`), so this rule does not apply, nor does
  `execWrong`, which asks no hit: such an access has only its own rules
  (`atomVol`, `atomVolWrong`). -/
  | exec {a i is t stk m ρ m'} : exec P FL (ordReserved FL a stk) a m i = .ok (ρ, m') →
      Step (.run a (i :: is) t stk m) none (.run { a with regs := ρ } is t stk m')
  | execWrong {a i is t stk m} : atomHit FL a stk i = false → exec P FL (ordReserved FL a stk) a m i = .wrong →
      Step (.run a (i :: is) t stk m) none .wrong
  /-- An atomic access that hits a volatile byte (`atomHit`), with its
  event (`aexec`), checked against `accReserved` as a volatile access
  is, when its access succeeds. Its `exec` evaluates to `.wrong`
  (`exec_wrong_of_atomHit`), but neither `exec` nor `execWrong` steps
  it, so this is its only step. -/
  | atomVol {a i is t stk m ev ρ m'} : atomHit FL a stk i = true →
      aexec P FL (accReserved FL a stk) a m i = .ok (ev, ρ, m') →
      Step (.run a (i :: is) t stk m) (some ev) (.run { a with regs := ρ } is t stk m')
  /-- An undefined atomic access that hits a volatile byte (as `volWrong`). -/
  | atomVolWrong {a i is t stk m} : atomHit FL a stk i = true →
      aexec P FL (accReserved FL a stk) a m i = .wrong →
      Step (.run a (i :: is) t stk m) none .wrong
  /-- A volatile access, with its event (`vexec`). -/
  | vol {a i is t stk m ev ρ m'} : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a m i = .ok (ev, ρ, m') →
      Step (.run a (i :: is) t stk m) (some ev) (.run { a with regs := ρ } is t stk m')
  | volWrong {a i is t stk m} : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a m i = .wrong →
      Step (.run a (i :: is) t stk m) none .wrong
  /-- A call to a function of the units: the callee's frame below the
  aligned stack pointer, its parameters holding the arguments, its
  other registers anything. For a variadic callee, its named parameters
  hold the named arguments and its variadic entry (`Cfg.AVaEntry`) writes
  the trailing ones in its register save area and its overflow area at
  the aligned stack pointer, which the caller records (`Act.vaOut`). -/
  | callInt {a f args ret is t stk m u fn fr b ρ m'} :
      findDirect P a.unit f = some (u, fn) → FL.frame (Cfg.symOfRef u fn.name) = some fr →
      argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (abiArgs a.regs args)) = true → FL.stackLo + fr.size ≤ frameBase a.sp →
      Cfg.avaSize fn.va ((abiArgs a.regs args).drop fn.params.length) ≤ Flat.argWindow →
      Cfg.AVaEntry fr (frameBase a.sp) fn.va ((abiArgs a.regs args).drop fn.params.length) m m' →
      fn.block fn.entry = some b → ArgsIn fn.params (namedArgs fn.va fn.params.length (abiArgs a.regs args)) ρ →
      Step (.run a (.call f args ret :: is) t stk m) none
        (.run (enter u fn fr (frameBase a.sp) 0 ρ a.heap) b.body b.term
          (.internal { a with vaOut := Cfg.avaSize fn.va ((abiArgs a.regs args).drop fn.params.length) } ret is t :: stk) m')
  /-- The callee's frame would reach the guard: its probe faults; or a
  variadic callee's overflow area would not fit in the caller's argument
  window (as `Cfg.FCallStep.fault`). -/
  | callFault {a f args ret is t stk m u fn fr} :
      findDirect P a.unit f = some (u, fn) → FL.frame (Cfg.symOfRef u fn.name) = some fr →
      argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (abiArgs a.regs args)) = true →
      frameBase a.sp < FL.stackLo + fr.size ∨ Flat.argWindow < Cfg.avaSize fn.va ((abiArgs a.regs args).drop fn.params.length) →
      Step (.run a (.call f args ret :: is) t stk m) none .fault
  /-- A call with arguments of other widths than the callee's parameters. -/
  | callBad {a f args ret is t stk m u fn} :
      findDirect P a.unit f = some (u, fn) → argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (abiArgs a.regs args)) = false →
      Step (.run a (.call f args ret :: is) t stk m) none .wrong
  /-- A direct call to a variadic function from a caller not marked
  `Func.callsVa` (the mark selection sets from the direct calls through a
  variadic prototype, `Cfg.Func.callsVa`, and which guarantees the
  caller's outgoing area, `Frame.callsOut`) may go wrong. This adds an
  outcome and takes no premise from `callInt`, which may still apply;
  selection rules the case out for selected code, so the emission proof
  may choose `.wrong` where the mark is missing. -/
  | callVaBad {a f args ret is t stk m u fn} :
      findDirect P a.unit f = some (u, fn) → fn.va.isSome = true → a.fn.callsVa = false →
      Step (.run a (.call f args ret :: is) t stk m) none .wrong
  /-- A call to a function no unit defines: an external call. -/
  | callExt {a f args ret is t stk m} : f.internal = false → findDirect P a.unit f = none →
      Step (.run a (.call f args ret :: is) t stk m)
        (some (.extCall f.name (abiArgs a.regs args) (min (a.sp + Flat.argWindow) FL.top)))
        (.wait (.pending a ret is t :: stk) m a.sp a.heap)
  /-- An indirect call to a function of the units. -/
  | callIndInt {a g args ret is t stk m sym u fn fr b ρ m'} :
      symAt P FL (a.regs g).toNat = some sym → findDef P sym = some (u, fn) →
      FL.frame (Cfg.symOfRef u fn.name) = some fr →
      argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (abiArgs a.regs args)) = true → FL.stackLo + fr.size ≤ frameBase a.sp →
      Cfg.avaSize fn.va ((abiArgs a.regs args).drop fn.params.length) ≤ Flat.argWindow →
      Cfg.AVaEntry fr (frameBase a.sp) fn.va ((abiArgs a.regs args).drop fn.params.length) m m' →
      fn.block fn.entry = some b → ArgsIn fn.params (namedArgs fn.va fn.params.length (abiArgs a.regs args)) ρ →
      Step (.run a (.callInd g args ret :: is) t stk m) none
        (.run (enter u fn fr (frameBase a.sp) 0 ρ a.heap) b.body b.term
          (.internal { a with vaOut := Cfg.avaSize fn.va ((abiArgs a.regs args).drop fn.params.length) } ret is t :: stk) m')
  | callIndFault {a g args ret is t stk m sym u fn fr} :
      symAt P FL (a.regs g).toNat = some sym → findDef P sym = some (u, fn) →
      FL.frame (Cfg.symOfRef u fn.name) = some fr →
      argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (abiArgs a.regs args)) = true →
      frameBase a.sp < FL.stackLo + fr.size ∨ Flat.argWindow < Cfg.avaSize fn.va ((abiArgs a.regs args).drop fn.params.length) →
      Step (.run a (.callInd g args ret :: is) t stk m) none .fault
  | callIndBad {a g args ret is t stk m sym u fn} :
      symAt P FL (a.regs g).toNat = some sym → findDef P sym = some (u, fn) →
      argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (abiArgs a.regs args)) = false →
      Step (.run a (.callInd g args ret :: is) t stk m) none .wrong
  /-- An indirect call to an external function: a function symbol with
  external linkage that no unit defines. -/
  | callIndExt {a g args ret is t stk m sym} : symAt P FL (a.regs g).toNat = some sym →
      findDef P sym = none → sym.unit = none → declFits P sym.name args ret = true →
      Step (.run a (.callInd g args ret :: is) t stk m)
        (some (.extCall sym.name (abiArgs a.regs args) (min (a.sp + Flat.argWindow) FL.top)))
        (.wait (.pending a ret is t :: stk) m a.sp a.heap)
  /-- An indirect call to an address that is no function (C11
  6.5.2.2p9, 6.3.2.3p8), to an undefined function with internal
  linkage, or to an external function through a pointer of another type
  than its declarations' (6.5.2.2p9 with 6.2.7p2: `declFits`). -/
  | callIndWrong {a g args ret is t stk m} :
      (symAt P FL (a.regs g).toNat = none ∨
        (∃ sym, symAt P FL (a.regs g).toNat = some sym ∧ findDef P sym = none ∧ sym.unit ≠ none) ∨
        ∃ sym, symAt P FL (a.regs g).toNat = some sym ∧ findDef P sym = none ∧ sym.unit = none ∧
          declFits P sym.name args ret = false) →
      Step (.run a (.callInd g args ret :: is) t stk m) none .wrong
  /-- **A VLA instance** (docs/design/VLA.md sections 4.4 and 4.5): with
  `n` the size register's value, `N` the reservation `vlaBytes n` rounded
  up to 16 and `O` the frame's outgoing area, the block is `[sp - N, sp -
  N + vlaBytes n)`, `mark` receives the old stack pointer and then `dst`
  the block's address, and the stack pointer becomes `sp - N - O`. The
  size is read before either write. -/
  | dynAlloc {a dst mk n is t stk m} :
      16 + dynBytes a n ≤ C.Mem.addrBound → FL.stackLo + dynRound (dynBytes a n) + a.frame.outArea ≤ a.sp →
      Step (.run a (.dynAlloc dst mk n :: is) t stk m) none
        (.run { a.push (dynBytes a n) (some a.sp) with
          regs := (a.regs.set mk (BitVec.ofNat 64 a.sp)).set dst (BitVec.ofNat 64 (a.sp - dynRound (dynBytes a n))) }
          is t stk m)
  /-- `dst := __builtin_alloca(size)`: as `dynAlloc`, with no mark. -/
  | alloca {a dst n is t stk m} :
      16 + dynBytes a n ≤ C.Mem.addrBound → FL.stackLo + dynRound (dynBytes a n) + a.frame.outArea ≤ a.sp →
      Step (.run a (.alloca dst n :: is) t stk m) none
        (.run { a.push (dynBytes a n) none with regs := a.regs.set dst (BitVec.ofNat 64 (a.sp - dynRound (dynBytes a n))) }
          is t stk m)
  /-- A dynamic allocation in the size domain that the stack cannot hold:
  the resource fault (docs/design/RESOURCE-FAULT.md), decided here by the
  arithmetic bound, as for a call's frame; its machine witness (the
  probes reaching the guard, docs/design/VLA.md section 5.3) belongs to
  the dynamic frame's emission. -/
  | dynFault {a i is t stk m n} : i.dynSizeReg = some n →
      16 + dynBytes a n ≤ C.Mem.addrBound → a.sp < FL.stackLo + dynRound (dynBytes a n) + a.frame.outArea →
      Step (.run a (i :: is) t stk m) none .fault
  /-- A dynamic allocation outside the size domain, `16 + vlaBytes n ≤
  addrBound`, where no block can be placed (the source's `vlaAllocUB`,
  `allocaUB`): undefined. -/
  | dynWrong {a i is t stk m n} : i.dynSizeReg = some n →
      C.Mem.addrBound < 16 + dynBytes a n →
      Step (.run a (i :: is) t stk m) none .wrong
  /-- **A release** (docs/design/VLA.md section 4.5): `mark`'s value is
  the mark of a live VLA entry with only VLA entries above it
  (`relSplit`); the stack pointer becomes that value, those entries end,
  and the reclaimed bytes `[sp, mark)` may hold anything afterwards, their
  mapping unchanged (`FrameMem`, as at a return). -/
  | release {a mk is t stk m rest m'} : relSplit (a.regs mk).toNat a.dyn = some rest →
      FrameMem a.sp (a.regs mk).toNat m m' →
      Step (.run a (.release mk :: is) t stk m) none
        (.run { a with sp := (a.regs mk).toNat, dyn := rest } is t stk m')
  /-- A release whose value is no live mark, or that would cross a live
  `alloca` entry: undefined, so an `alloca` block lives to the return in
  every defined execution. -/
  | releaseWrong {a mk is t stk m} : relSplit (a.regs mk).toNat a.dyn = none →
      Step (.run a (.release mk :: is) t stk m) none .wrong
  -- Terminators.
  | jmp {a e stk m ρ b} : takeEdge a e = some (ρ, b) →
      Step (.run a [] (.jmp e) stk m) none (.run { a with regs := ρ } b.body b.term stk m)
  | br {a w c x y e₁ e₂ stk m v ρ b} :
      readOp FL (ordReserved FL a stk) a m w y = .ok v →
      takeEdge a (if c.eval (low w (a.regs x)) (low w v) then e₁ else e₂) = some (ρ, b) →
      Step (.run a [] (.br w c x y e₁ e₂) stk m) none (.run { a with regs := ρ } b.body b.term stk m)
  | brWrong {a w c x y e₁ e₂ stk m} :
      readOp FL (ordReserved FL a stk) a m w y = .wrong →
      Step (.run a [] (.br w c x y e₁ e₂) stk m) none .wrong
  /-- Return into the caller of the units; the frame holds anything
  afterwards. -/
  | retInt {a v stk m c ret is t m' ρ} : FrameMem a.sp a.base m m' →
      ResultIn c.regs ρ ret (v.map fun (w, r) => abiOf a.fn.rflt w (low w (a.regs r))) →
      Step (.run a [] (.ret v) (.internal c ret is t :: stk) m) none
        (.run { c with regs := ρ, heap := a.heap, vaOut := 0 } is t stk m')
  /-- Return to the environment, with the value of the register, if
  any, ... -/
  | retOut {a v stk m m' s} : (∀ c ret is t stk', stk ≠ .internal c ret is t :: stk') →
      (v = none → a.fn.sig.ret = none) → FrameMem a.sp a.base m m' → SnapAt FL O stk a.outSP a.heap m' s →
      Step (.run a [] (.ret v) stk m) (some (.retOut (v.map fun (w, r) => abiOf a.fn.rflt w (low w (a.regs r))) s))
        (.wait stk m' a.outSP a.heap)
  /-- ... or, for a `ret none` of a non-`void` function (it reached the
  end of its body, or ran `return;`), with bits of the function's type
  that mean nothing, any of them (C11 6.9.1p12 for reaching the end: only
  the caller's use of the value is undefined; a bare `return;` there
  violates the constraint of 6.8.6.4p1). Into a caller of the units (`retInt`), the
  destination register likewise receives any bits. -/
  | retOutMissing {a t y stk m m' s} : (∀ c ret is t stk', stk ≠ .internal c ret is t :: stk') →
      a.fn.sig.ret = some t → FrameMem a.sp a.base m m' → SnapAt FL O stk a.outSP a.heap m' s →
      Step (.run a [] (.ret none) stk m) (some (.retOut (some (abiOf t.isFlt (width t) y)) s)) (.wait stk m' a.outSP a.heap)
  /-- A trap (`Cfg.FStep.trap`). -/
  | trap {a stk m} : Step (.run a [] .trap stk m) none .trapped
  -- The environment.
  /-- The pending external call returns, after the environment's use of
  the free stack and its operations, forgetting the environment's stack
  buffers below the stack its chain holds (as `Cfg.FStep.extRet`). -/
  | extRet {a ret is t stk m sp h v ops m' ρ} : resultFits ret v = true →
      EnvResp P FL O (.pending a ret is t :: stk) sp m h ops m' → ResultIn a.regs ρ ret v →
      Step (.wait (.pending a ret is t :: stk) m sp h) (some (.extRet v ops))
        (.run { a with regs := ρ, heap := heapDrop FL.stackLo (chainBase a stk) (heapAfter h ops) } is t stk m')
  /-- The environment calls a function of the units, with a 16-byte
  aligned stack pointer `sp'` of its choice, above the guard with room for
  a return address, where `O` lets it call in (`EnvSP`), forgetting the
  environment's stack buffers below `sp'` (as `Cfg.FStep.callIn`). -/
  | callIn {stk m sp h f args ops m' u fn fr sp' b ρ} :
      EnvResp P FL O stk sp m h ops m' →
      findByAddr P FL f = some (u, fn) → fn.va = none → argsFit fn.params fn.pflt args = true →
      FL.frame (Cfg.symOfRef u fn.name) = some fr →
      EnvSP FL O stk sp (heapAfter h ops) sp' → FL.stackLo + fr.size ≤ sp' →
      fn.block fn.entry = some b → ArgsIn fn.params args ρ →
      Step (.wait stk m sp h) (some (.callIn f args ops FL.stackLo sp'))
        (.run (enter u fn fr sp' sp ρ (heapDrop FL.stackLo sp' (heapAfter h ops))) b.body b.term stk m')
  /-- A call in with too little stack for the callee's frame. -/
  | callInFault {stk m sp h f args ops m' u fn fr sp'} :
      EnvResp P FL O stk sp m h ops m' →
      findByAddr P FL f = some (u, fn) → fn.va = none → argsFit fn.params fn.pflt args = true →
      FL.frame (Cfg.symOfRef u fn.name) = some fr →
      EnvSP FL O stk sp (heapAfter h ops) sp' → sp' < FL.stackLo + fr.size →
      Step (.wait stk m sp h) (some (.callIn f args ops FL.stackLo sp')) .fault
  /-- The environment terminates the process, after its operations. -/
  | exit {stk m sp h s ops m'} : EnvResp P FL O stk sp m h ops m' →
      Step (.wait stk m sp h) (some (.exit s ops)) .halted
  | abort {stk m sp h ops m'} : EnvResp P FL O stk sp m h ops m' →
      Step (.wait stk m sp h) (some (.abort ops)) .halted
  /-- During an external call the environment may compute silently (for
  ever: no contract is checked here, as in the flat semantics). -/
  | envIdle {a ret is t stk m sp h} :
      Step (.wait (.pending a ret is t :: stk) m sp h) none (.wait (.pending a ret is t :: stk) m sp h)
  /-- During an external call the environment makes operations and keeps
  control; the call stays pending (as `Cfg.FStep.envStep`). -/
  | envStep {a ret is t stk m sp h ops m'} : EnvResp P FL O (.pending a ret is t :: stk) sp m h ops m' →
      Step (.wait (.pending a ret is t :: stk) m sp h) (some (.envStep ops))
        (.wait (.pending a ret is t :: stk) m' sp (heapAfter h ops))
  | envBad {stk m sp h ev} : EnvWrong P FL O stk m sp h ev → Step (.wait stk m sp h) (some ev) .envWrong

end Semantics

/-- The semantics of the linked `Mx` units `P` under the flat layout `FL`,
with the environment's share of the stack `O` (`EnvStack.windows FL`). -/
def lts (P : List Unit) (FL : FlatLayout) (O : EnvStack) : LTS State C.Event where
  step := Step P FL O
  final := fun | .wait [] _ _ _ => True | .halted => True | _ => False
  ub := fun | .wrong => True | _ => False
  fault := fun | .fault => True | _ => False
  envBad := fun | .envWrong => True | _ => False
  trap := fun | .trapped => True | _ => False

/-- The initial state: the environment in control, with flat memory `f₀`
and the stack pointer at the top of the stack (`FL.top`), no live
allocation of the environment. -/
def init (FL : FlatLayout) (f₀ : FMem) : State := .wait [] f₀ FL.top []

end VerifiedCC.Backend.X64.Mx
