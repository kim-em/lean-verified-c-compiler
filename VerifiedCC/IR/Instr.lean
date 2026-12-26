/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Expr

/-!
# Instructions shared by the target-neutral intermediate languages

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`). An `Instr` is one
atomic step of a function body that the memory model or the environment
observes: a temporary assignment, a memory access, a pointer operation,
or a call. `IR.Lc` composes them with structured control flow, `IR.Cfg`
with a control-flow graph; both give each instruction the same meaning
(over block memory before the memory bridge, over flat memory after it).

Every case of each instruction maps to one rule of the C semantics
(docs/C-SEMANTICS.md): `load`/`store` to `Mem.Load`/`Mem.Store` (an
access at its alignment), `ptrAdd` to `Mem.PtrAdd`, `ptrCmp` to
`Mem.PtrEq`/`Mem.SameObj`, `ptrToInt` to `Mem.PtrToInt` (exposure),
`intToPtr` to `Mem.IntToPtr` (TS 6010), `ptrAddDyn` and `ptrDiffDyn`
to `Red.vmPtrAdd` and `Red.vmPtrDiff`, `vaStart`, `vaEnd` and `vaCopy` to
`Red.vaStart`, `Red.vaEnd` and `Red.vaCopy`, `vaArg` to `Red.vaArgReg`, `vaArgOvf`, `vaArgSse` and
`vaArgSseOvf`, `aload`, `astore`, `armw` and `afence` to `AtomicStep` (an atomic read as `LoadAt` reads, at C's chunk of the object, except a
`_Bool`'s, read at the IR's unsigned one-byte chunk, `load_achunk`), `ptrTruth` to `truth`, `copy` to
`Red.memcpy`, `bfload` and `bfstore` to `Red.bfLoad`, `Red.bfAssign`,
`Red.bfAssignIndet` (`Mem.BFRead`, `Mem.BFWrite`), `call` to
`CallStep` (internal or external, decided by the callee's block, as in
the C semantics, so that linking makes calls internal without changing
the instruction).

Owner: lane A.
-/

namespace VerifiedCC.IR

/-- The callee of a call: a function by its symbol, or the value of a
pointer to a function. -/
inductive Callee where
  | direct (f : SymRef)
  | indirect (p : Expr .ptr)
  deriving Repr

/-- The floating arithmetic operators (C11 6.5.5, 6.5.6). -/
inductive FBin where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- The operation of an atomic read-modify-write on the object's value
(docs/design/ATOMICS.md; docs/design/CONCURRENCY.md 7.1): `xchg`
installs the operand (C17 7.17.7.3, on any of the IR types: an integer or a pointer); the others combine
the old integer value with the operand at the object's width, wrapping
(the locked `add`, `sub`, `and`, `or`, `xor` and `xadd` of 7.1's
table). -/
inductive ARmwOp where
  | xchg | add | sub | and | or | xor
  deriving DecidableEq, Repr

inductive Instr where
  /-- `x := e`. -/
  | set {t : Sty} (x : Temp t) (e : Expr t)
  /-- `x := *p`, an access of type `t` at alignment `align`, read as
  `kind` says (`LoadKind`): `char` for a read through a character type
  (`C.Mem.LoadV`: a byte stored as `.undef` in an object that is not
  `register`-like reads as a picked byte), which the IR type alone does
  not tell apart from a `_Bool`'s; `fnPtr` for a read of a pointer to a
  function type (`C.Chunk.fnPtr`), which the IR type alone does not tell
  apart from a pointer to an object; `entry` for the entry read of a
  volatile parameter's bound value, read as `char` is but valid only
  when `p` resolves to one of the activation's slots, where the volatile
  bits are not checked (`IR.LoadOk`). -/
  | load {t : Sty} (x : Temp t) (p : Expr .ptr) (align : Nat) (kind : LoadKind)
  /-- `*p := v`. -/
  | store {t : Sty} (p : Expr .ptr) (v : Expr t) (align : Nat)
  /-- `*p := v` as the initialisation of (a scalar subobject of) an
  automatic object (C11 6.7.9): also into a `const` object, which only a
  later modification may not change (6.7.3p6). -/
  | init {t : Sty} (p : Expr .ptr) (v : Expr t) (align : Nat)
  /-- `x := p + k * scale` (C11 6.5.6p8; `scale` is the element size).
  `whole` is `some sz` for a member's address, `sz` the positive size of
  the structure or union `p` designates (`Compile.Lower.memberWhole`; a structure of
  size 0, a GNU extension outside the slice, has `none`, and commits
  nothing, as `Red.member` commits by 0): an ambiguous `p` is then committed
  by `sz`, as C's `Red.member` commits it, rather than by `k * scale`
  (which is 0 for a member at offset 0; `ptrAddCommit`). When the
  instruction has a step its result is the same; but `some sz` also
  requires an object of `sz` bytes to fit from `p`, and the offset to lie
  within it, as `Red.member` does, so it may take a step away (a
  one-past pointer plus 0 steps with `none`, not with `some sz`). -/
  | ptrAdd (x : Temp .ptr) (p : Expr .ptr) (k : Expr .offset) (scale : Nat) (whole : Option Nat)
  /-- `x := (p op q)` on pointers (equality 6.5.9, relational 6.5.8). -/
  | ptrCmp (x : Temp .cint) (op : Cmp) (p q : Expr .ptr)
  /-- `x := (p - q) / scale` (6.5.6p9). Outside the first slice. -/
  | ptrDiff (x : Temp .offset) (p q : Expr .ptr) (scale : Nat)
  /-- `x := (integer) p`, exposing `p`'s block (TS 6010). -/
  | ptrToInt {w : Bits} {s : Bool} (x : Temp (.int w s)) (p : Expr .ptr)
  /-- `x := (pointer) e` (TS 6010 PNVI-ae-udi provenance). -/
  | intToPtr {w : Bits} {s : Bool} (x : Temp .ptr) (e : Expr (.int w s))
  /-- `x := (p != 0)`: the truth value of a pointer (undefined if dead). -/
  | ptrTruth (x : Temp .cint) (p : Expr .ptr)
  /-- `*d := *s` for `n` bytes (`__builtin_memcpy` with a constant size,
  C17 7.24.2.1): the bytes are copied as they are, pointer fragments and
  indeterminate bytes included, except that each offset in `pad` (a
  structure assignment's padding bytes, `C.PadStore`) is written as zero
  instead. -/
  | copy (d s : Expr .ptr) (n : Nat) (pad : List Nat)
  /-- `dst := f(args)` with the call's signature. -/
  | call (dst : Option ATemp) (f : Callee) (sig : Sig) (args : List AExpr)
  -- The floats slice (docs/design/FLOATS.md, F14): the floating
  -- operations whose NaN results are the implementation's choice, with a
  -- relational step, so that the choice is made once, at the producing
  -- operation.
  /-- `x := a op b` in format `f` (C11 6.5.5, 6.5.6, F.3; `C.FltArith`):
  any result the C view permits. -/
  | farith {f : C.FFmt} (x : Temp (.flt f)) (op : FBin) (a b : Expr (.flt f))
  /-- `x := (f') a`, a conversion between the floating formats (C11
  6.3.1.5; `C.FltConv`): any result the C view permits. -/
  | fconv {f f' : C.FFmt} (x : Temp (.flt f')) (a : Expr (.flt f))
  -- Volatile part (c) (milestone 4, docs/TARGET-SEMANTICS.md, *Volatile
  -- accesses*): a volatile access is its own instruction, with its event,
  -- so that the correspondence of each volatile event to the instruction
  -- that performs it is by construction (docs/design/COMPILER-ARCH.md).
  /-- `x := *p` through a volatile lvalue (C17 5.1.2.3p6, 6.7.3p7;
  `C.VolStep.load`): `load`'s read (`LoadAt`) at any kind but `entry`,
  which is also an event; a `vload` of kind `entry` has no step
  (`IR.VolInstrStep.load`). -/
  | vload {t : Sty} (x : Temp t) (p : Expr .ptr) (align : Nat) (kind : LoadKind)
  /-- `*p := v` through a volatile lvalue (`C.VolStep.store`): `store`'s
  write, which is also an event. -/
  | vstore {t : Sty} (p : Expr .ptr) (v : Expr t) (align : Nat)
  -- Milestone 9 (docs/design/VLA.md section 4.1): pointer arithmetic on a
  -- pointer to a variable length array, whose element size is computed at
  -- run time.
  /-- `x := p ± k * stride` (C11 6.5.6p8; `C.Red.vmPtrAdd`): the index
  `k` is the promoted integer with its own type and signedness, `sub`
  the direction (`p - i`, `p -= i`, `--`), `stride` the element size in
  bytes as a `size_t` value (wrapped or not). -/
  | ptrAddDyn (x : Temp .ptr) (p : Expr .ptr) {w : Bits} {s : Bool} (k : Expr (.int w s)) (sub : Bool)
      (stride : Expr .size)
  /-- `x := (byte offset of p - byte offset of q) / stride` (C11 6.5.6p9;
  `C.Red.vmPtrDiff`), with the element size `stride` computed at run
  time. -/
  | ptrDiffDyn (x : Temp .offset) (p q : Expr .ptr) (stride : Expr .size)
  -- Milestone 9 (docs/design/ATOMICS.md): the atomic operations. Each
  -- object access is indivisible, and the memory order chooses the
  -- instructions (docs/design/CONCURRENCY.md 7.1); with one thread the
  -- order changes nothing (`C.Mem.ALoad`, `C.Mem.AStore`, `C.Mem.ARmw`).
  /-- `x := *p`, an atomic load at alignment `align` (`C.AtomicStep.load`),
  read as `kind` says, as for `load` (`LoadKind`, `IR.LoadAt`), in this
  order: `fnPtr` for an object of a pointer-to-function type (`C.Chunk.fnPtr`,
  which the IR type `ptr` alone does not tell apart from a pointer to an
  object), `char` for another object whose chunk picks (`C.Mem.LoadV`, as
  `C.Mem.ALoad` reads), `plain` for a `_Bool` (`C.Mem.Load`; its chunk does not pick,
  and the IR type, `.int .b8 false`, alone does not tell it apart from an
  `unsigned char`'s, which does). -/
  | aload {t : Sty} (x : Temp t) (p : Expr .ptr) (align : Nat) (order : LeanCFrontend.Ast.MemOrder) (kind : LoadKind)
  /-- `*p := v`, an atomic store (`C.AtomicStep.store`). -/
  | astore {t : Sty} (p : Expr .ptr) (v : Expr t) (align : Nat) (order : LeanCFrontend.Ast.MemOrder)
  /-- `x := *p; *p := op(x, v)` in one indivisible access, yielding the
  old value (`C.AtomicStep.exchange`, and `C.AtomicStep.rmw` for the
  operations whose new value the lowering reconstructs from it); `kind`
  as for `aload`, for the read of the old value. -/
  | armw {t : Sty} (op : ARmwOp) (x : Temp t) (p : Expr .ptr) (v : Expr t) (align : Nat)
      (order : LeanCFrontend.Ast.MemOrder) (kind : LoadKind)
  /-- `atomic_thread_fence(order)` (C17 7.17.4.1; `C.AtomicStep.fence`). -/
  | afence (order : LeanCFrontend.Ast.MemOrder)
  /-- `atomic_signal_fence(order)` (C17 7.17.4.2; `C.AtomicStep.signalFence`):
  a fence against a signal handler in the same thread only, which with no
  signal handlers is nothing. Selection drops it: no machine instruction
  (docs/design/ATOMICS.md section 2): selection's simulation skips it
  as it skips a weak `afence` (`Proof.Select.stut_asfence`). -/
  | asfence (order : LeanCFrontend.Ast.MemOrder)
  -- Varargs-defs PR 1b: the `va_list` operations `va_start` and `va_end`.
  /-- `va_start(ap, parmN)` (C17 7.16.1.4; `C.Red.vaStart`), with `p` the
  pointer to the `va_list` structure that the operand `ap` elaborates to:
  the structure set from the activation's variadic frame (only a variadic
  activation has one). -/
  | vaStart (p : Expr .ptr)
  /-- `va_end(ap)` (C17 7.16.1.3; `C.Red.vaEnd`), with `p` as for
  `vaStart`: the structure ended. It needs no variadic frame (a function
  may end a list it initialised with `va_copy`, 7.16.1p1). -/
  | vaEnd (p : Expr .ptr)
  -- Varargs-defs PR 2: `va_arg`.
  /-- `x := va_arg(ap, T)` (C17 7.16.1.1; `C.Red.vaArgReg`, `vaArgOvf`,
  `vaArgSse`, `vaArgSseOvf`), with `p` the pointer to the `va_list`
  structure that `ap` elaborates to and `T` of one eightbyte: of the SSE
  class when `t` is floating, else of the INTEGER class (`C.vaClass`).
  The value is read at C's chunk of `T` (`Cfg.aChunk fn t`: `fn` for a
  pointer to a function type, as `LoadKind.fnPtr` reads one), from the register save
  area or the overflow area, and the structure's cursor moves past it. -/
  | vaArg {t : Sty} (x : Temp t) (p : Expr .ptr) (fn : Bool)
  -- Varargs-defs PR 3: `va_copy`.
  /-- `va_copy(dest, src)` (C17 7.16.1.2; `C.Red.vaCopy`), with `d` and
  `s` the pointers to the `va_list` structures that `dest` and `src`
  elaborate to: `s`'s 24 bytes copied into `d`'s structure, which is
  marked initialised. It needs no variadic frame. -/
  | vaCopy (d s : Expr .ptr)
  -- docs/design/BITFIELDS.md, BF-1: the access to a bit-field, one instruction each
  -- way, whose block rules are the C semantics' (`C.Mem.BFRead`,
  -- `C.Mem.BFWrite`), so that an indeterminate field reads and copies as
  -- C has it (docs/C-SEMANTICS.md, *Bit-fields*).
  /-- `x := p->f`, the bit-field `bf` of the structure or union of `sz`
  bytes that `p` points to (C17 6.3.2.1p2, 6.7.2.1p10; `C.Red.bfLoad`):
  the field's value (`C.Mem.BFRead`), of the field's declared type `t`,
  indeterminate if one of the bytes that hold it is. -/
  | bfload {w : Bits} {s : Bool} (x : Temp (.int w s)) (p : Expr .ptr) (bf : LeanCFrontend.Ast.BitFieldLayout)
      (sz : Nat)
  /-- `p->f := v`, the store of `v` in the bit-field `bf` of the
  structure or union of `sz` bytes that `p` points to (C17 6.5.16.1p2;
  `C.Red.bfAssign`, `C.Mem.BFWrite`), in the field's width; an
  indeterminate `v` is copied (`C.Red.bfAssignIndet`). `init` for the
  initialisation of a bit-field of an automatic object (C17 6.7.9;
  `C.Step.initBFV`, `initBFIndet`): also into a `const` one. -/
  | bfstore {w : Bits} {s : Bool} (p : Expr .ptr) (v : Expr (.int w s)) (bf : LeanCFrontend.Ast.BitFieldLayout)
      (sz : Nat) (init : Bool)
  deriving Repr

/-- The instruction is a bit-field access (`bfload`, `bfstore`), which
selection lowers by its own fixed rules, not by the tiler
(`Rules.bfLoadRule`, `bfStoreRule`; docs/design/BITFIELDS.md, BF-2). -/
def Instr.isBf : Instr → Bool
  | .bfload .. | .bfstore .. => true
  | _ => false

/-- The instruction is an atomic operation (`aload`, `astore`, `armw`,
`afence`, `asfence`). Selection lowers the first four by their own fixed
rules (docs/design/ATOMICS.md, PR A4; `Select.item_atom`; a bitwise
`armw` whose destination is write-only, `Select.item_alock`), but for a
bitwise `armw` whose typed destination fails `Select.wonlyB`, which the
checker refuses (`Select.scaleOkB`): selection gives it the `cmpxchg`
loop `aloop`, whose volatile hit has no simulation yet (ledger 233). It
drops `asfence` directly (`Select.selInstr_asfence`;
`Proof.Select.stut_asfence`). -/
def Instr.isAtomic : Instr → Bool
  | .aload .. | .astore .. | .armw .. | .afence _ | .asfence _ => true
  | _ => false

/-- The instruction is a varargs builtin (`vaStart`, `vaEnd`, `vaArg`,
`vaCopy`): selection lowers each by its own fixed rule
(`Rules.vaStartRule`, `vaEndRule` since varargs-defs PR 1b-ii,
`vaArgRule` since PR 2-ii, `vaCopyRule` since PR 3), and this tells them
apart from the instructions tiled as ordinary ones. -/
def Instr.isVa : Instr → Bool
  | .vaStart _ | .vaEnd _ | .vaArg .. | .vaCopy .. => true
  | _ => false

/-- The instruction is a `va_arg` (`vaArg`): the one whose reads may
reveal addresses, so undefined where some placement has no step
(`Cfg.Step.vaArgPlacedUB`, `Lc.Step.vaArgPlacedUB`). -/
def Instr.isVaArg : Instr → Bool
  | .vaArg .. => true
  | _ => false

/-- The instruction is one of milestone 9's dynamic forms (`ptrAddDyn`,
`ptrDiffDyn`), which selection refuses until milestone 9's PR 5
(docs/design/VLA.md section 10). -/
def Instr.isDyn : Instr → Bool
  | .ptrAddDyn .. | .ptrDiffDyn .. => true
  | _ => false

/-- The offset by which `ptrAdd` commits an ambiguous pointer
(`Mem.commitAdd`): the object's size `sz` for a member's address
(`whole = some sz`, `Red.member`), else the offset `k` added. -/
def ptrAddCommit : Option Nat → Int → Int
  | some sz, _ => sz
  | none, k => k

end VerifiedCC.IR
