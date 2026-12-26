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

Not structural, and so stated and decided: `Mx.Unit.Ok` (labels unique,
the entry block defined and without parameters, edges to defined blocks
with matching arity, distinct parameter registers at the signature's
widths, slots declared once and every slot named declared), decided by
`Mx.Unit.check`.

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
  /-- A variadic function's register save area (varargs-defs 1b-ii): the
  176 bytes at its frame offset (`Bridge.FrameLayout.vaOff`) where the
  prologue spills the argument registers; `va_start` stores its address
  in the `va_list` object. No base in a function that is not variadic. -/
  | regSave
  /-- The incoming argument area: the frame base, the caller's 16-byte
  aligned stack pointer at the call, where the arguments passed on the
  stack start (a variadic function's overflow area starts there;
  `va_start` stores the address past the named stack arguments). -/
  | inArgs
  deriving DecidableEq, Repr

/-- Scale of an index register. -/
inductive Scale where
  | s1 | s2 | s4 | s8
  deriving DecidableEq, Repr

/-- The factor of a scale. -/
def Scale.n : Scale → Nat
  | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- `base + index * scale + disp`. Any `Int` displacement is
representable; emission lowers one that does not fit 32 bits through a
scratch register (PLAN.md, *Totality*: oversized offsets have a general
lowering). -/
structure Addr where
  base : Base
  index : Option (VReg × Scale) := none
  disp : Int := 0
  deriving DecidableEq, Repr

inductive Opnd where
  | reg (r : VReg)
  /-- Any 64-bit immediate; emission uses `movabs` through a scratch
  register when it does not fit the instruction's field. -/
  | imm (v : BitVec 64)
  | mem (a : Addr)
  deriving DecidableEq, Repr

inductive Alu where
  | add | sub | and | or | xor | imul
  deriving DecidableEq, Repr

inductive ShiftOp where
  | shl | shr | sar
  deriving DecidableEq, Repr

/-- A call argument: the register holding it in its low `w` bits, its
signedness, and its ABI class (`flt`: SSE, a `float` or `double`;
otherwise INTEGER). The semantics passes the low `w` bits as an ABI value
of that class (`abiOf`: `C.AbiVal.sse` or `C.AbiVal.mk`); the
signedness is for emission, which sign- or zero-extends 8- and 16-bit
INTEGER arguments to 32 bits: the psABI leaves the upper bits
unspecified, and the extension is for callees that rely on it, as code
from Clang does (docs/PROFILE.md). -/
structure Arg where
  w : Bits
  signed : Bool
  reg : VReg
  flt : Bool
  deriving DecidableEq, Repr

/-- x86 condition codes (signed: `l le g ge`; unsigned: `b be a ae`). -/
inductive Cond where
  | e | ne | l | le | g | ge | b | be | a | ae
  deriving DecidableEq, Repr

inductive Ext where
  | zero | sign
  deriving DecidableEq, Repr

/-- The operation of a locked read-modify-write whose result is not used
(`Instr.alock`: `lock add/sub/and/or/xor %src, (a)`,
docs/design/CONCURRENCY.md 7.1). -/
inductive LockOp where
  | add | sub | and | or | xor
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
  /-- **The floats slice.** Floating instructions, on registers holding
  bit patterns: a binary32 value in the low 32 bits, zero-extended; a
  binary64 value in all 64 (docs/design/FLOATS.md, section 9, *`Mx`*).
  Each writes its destination's 64 bits. `dst := a op b` in format `f`
  (`addss`/`addsd`, …). -/
  | fbin (f : C.FFmt) (op : FBin) (dst a b : VReg)
  /-- `dst := -a` in format `f`: the sign bit flipped. -/
  | fneg (f : C.FFmt) (dst a : VReg)
  /-- `dst := a` converted from format `f` to `f'` (`cvtss2sd`,
  `cvtsd2ss`; the identity to the same format). -/
  | fcvt (f f' : C.FFmt) (dst a : VReg)
  /-- `dst := a`, an integer of width `w` and signedness `s`, converted to
  format `f` (`cvtsi2ss`/`cvtsi2sd`, or the unsigned 64-bit sequence). -/
  | itof (w : Bits) (s : Bool) (f : C.FFmt) (dst a : VReg)
  /-- `dst := a` in format `f` truncated to an integer of width `w` and
  signedness `s`, not `_Bool` (whose conversion is the truth value,
  C17 6.3.1.2p1: `ftest`) (`cvttss2si`/`cvttsd2si`, or the unsigned 64-bit
  sequence); undefined when the value truncated toward zero is out of
  the type's range (C17 6.3.1.4p1), and for a NaN or an infinity (C17
  4p2: 6.3.1.4p1 defines the conversion of finite values only; ordinary
  C, not Annex F.4). -/
  | ftoi (f : C.FFmt) (w : Bits) (s : Bool) (dst a : VReg)
  /-- `dst := (a op b) ? 1 : 0` in format `f`, a 32-bit result
  (`ucomiss`/`ucomisd`, then flag tests that include the parity flag
  for `==` and `!=`, since an unordered result sets ZF): a comparison
  with a NaN is false, except `!=`, which is true. -/
  | fsetcc (f : C.FFmt) (op : Cmp) (dst a b : VReg)
  /-- `dst := (a != 0) ? 1 : 0` in format `f`, a 32-bit result: the truth
  value of a floating value (a NaN is true, `-0.0` false). -/
  | ftest (f : C.FFmt) (dst a : VReg)
  /-- A call by the System V convention: arguments of the given widths,
  signedness and classes (in the first slice at most 22 INTEGER
  arguments, those after the sixth on the stack, and none of class SSE
  until #692's S2b2b), and the result's width and class (`true`: SSE) if the callee
  returns one, with the register it goes to if it is used. The width and
  class are kept for a discarded result: they are the shape of what the
  environment returns (`Mx.resultFits`). -/
  | call (f : SymRef) (args : List Arg) (ret : Option (Bits × Bool × Option VReg))
  /-- A call through the address in `f`, otherwise as `call`. Function
  pointers are outside the slice; this is here so that selection is
  total on every `Cfg` program (`IR.Callee.indirect`), and so that the
  later slice does not change the type. -/
  | callInd (f : VReg) (args : List Arg) (ret : Option (Bits × Bool × Option VReg))
  /-- **Volatile part (c).** A volatile load, `dst := *a` at width `w`
  (zero-extended, as `mov` from memory), and a volatile store, `*a := src`
  at width `w` (`src` a register, an immediate or a memory operand, as
  `store`; a memory source is an ordinary read, before the store). The
  volatile access (the load's read of `a`, the store's write of `a`) is,
  when it succeeds, one access of exactly its width, with an event
  (`Mx.vexec`; a failed one goes wrong silently, `Step.volWrong`): it is
  not `Straight`, so no rule's code contains one, and emission makes it
  one machine access (docs/TARGET-SEMANTICS.md, *Volatile accesses*). -/
  | vload (w : Bits) (dst : VReg) (a : Addr)
  | vstore (w : Bits) (a : Addr) (src : Opnd)
  /-- **Atomics (milestone 9, docs/design/ATOMICS.md, PRs A3-i and
  A3-ii).** Each but `afence` reads its operands and makes one access of
  exactly `w.bytes` bytes of its object (a read, a write, or a read and a
  write in one instruction); `aload`, `axchg`, `axadd` and `aloop` then
  write their destination, `astore` and `alock` have none. Under the
  sequential semantics one that hits no volatile byte is an ordinary,
  silent access (`exec`). Emission (`SCtx.instr`) gives `aload` `mov`'s
  sequence and each other form but `aloop` `X86Asm.Atomic`'s directives
  (docs/design/CONCURRENCY.md 7.1; `aloop`'s `cmpxchg` loop is
  positional, `SCtx.instrAt`), and
  selection's fixed rules (PR A4; `Rules.aloadRule`, `astoreRule`,
  `armwRule`, `afenceRule`) produce `aload`, `astore`, `axchg`, `axadd`
  and, at `seq_cst`, `afence`, and for a bitwise read-modify-write `alock`
  where its destination is write-only (PR A4d, `Select.wonlyB`), else
  `aloop` (PR A7). An atomic
  load, `dst := *a` at
  width `w`, zero-extended: `mov`'s meaning (one load of exactly
  `w.bytes` bytes, at every order). -/
  | aload (w : Bits) (dst : VReg) (a : Addr)
  /-- An atomic store, `*a := src` at width `w`: `store`'s meaning; the
  order only chooses the code (`mov` for relaxed and release, else
  `xchg`: `X86Asm.Atomic.storeProg`). -/
  | astore (w : Bits) (o : LeanCFrontend.Ast.MemOrder) (a : Addr) (src : VReg)
  /-- An atomic exchange at width `w`, in one access (`xchg`): with the
  address, `src`'s value and the old word `*a` read first, `*a := src`,
  then `dst :=` the old word. -/
  | axchg (w : Bits) (dst : VReg) (a : Addr) (src : VReg)
  /-- An atomic fetch-and-add (`sub`: fetch-and-subtract) at width `w`,
  wrapping, in one access (`lock xadd`, after `neg` for `sub`): with the
  address, `src`'s value `y` and the old word `old` read first,
  `*a := old + y` (`old - y`), then `dst := old`. -/
  | axadd (sub : Bool) (w : Bits) (dst : VReg) (a : Addr) (src : VReg)
  /-- A locked read-modify-write whose result is not used: `*a := *a op
  src` at width `w`, wrapping, in one access (`lock op`). A bitwise
  operation whose old value is used is `aloop` (the `cmpxchg` loop,
  ATOMICS.md's PR A7). -/
  | alock (op : LockOp) (w : Bits) (a : Addr) (src : VReg)
  /-- An atomic fetch-and-op by a `cmpxchg` loop (PR A7; for the bitwise
  operations, which have no fetching locked instruction): with the
  address, `src`'s value `y` and the old word `old` read first, `*a :=
  old op y` at width `w`, wrapping, in one access (under the sequential
  semantics the loop's first `lock cmpxchg` succeeds), then `dst := old`.
  The emitted code also loads the object first (its `mov`); a hit of
  that load is ledger 233's (docs/design/ATOMICS.md, A7), and `aexec`
  has no case for this form yet. -/
  | aloop (op : LockOp) (w : Bits) (dst : VReg) (a : Addr) (src : VReg)
  /-- A sequentially consistent fence (`mfence`): nothing, under the
  sequential semantics. Weaker fences need no instruction on x86-64
  (x86-TSO) and have no `Mx` code. -/
  | afence
  /-- **Milestone 9's dynamic stack** (docs/design/VLA.md section 4.5). A
  VLA instance of `size`'s 64-bit value in bytes (`C.vlaBytes`): `size`
  is read first, then `mark` receives the stack pointer and the block is
  reserved below it (`Mx.Step.dynAlloc`), then `dst` its address, so a
  register shared by `size` and a destination is correct. -/
  | dynAlloc (dst mark size : VReg)
  /-- `dst := __builtin_alloca(size)`: as `dynAlloc` with no mark; the
  block lives until the function returns. -/
  | alloca (dst size : VReg)
  /-- Restore the stack pointer to `mark`'s value, ending the live VLA
  entry with that mark and every entry above it; undefined unless the
  value is the mark of a live VLA entry with only VLA entries above it
  (`Mx.Step.release`, `Mx.Step.releaseWrong`). -/
  | release (mark : VReg)
  deriving DecidableEq, Repr

/-- The register a call's result goes to, with its width, if it is used. -/
def Instr.retReg (ret : Option (Bits × Bool × Option VReg)) : Option (Bits × VReg) :=
  ret.bind fun p => p.2.2.map fun r => (p.1, r)

/-- Whether a call's result is of class SSE (returned in `%xmm0`). -/
def Instr.retFlt (ret : Option (Bits × Bool × Option VReg)) : Bool := ret.any (·.2.1)

/-- Is the instruction an atomic operation (`aload`, `astore`, `axchg`,
`axadd`, `alock`, `aloop`, `afence`; docs/design/ATOMICS.md)? -/
def Instr.isAtomic : Instr → Bool
  | .aload .. | .astore .. | .axchg .. | .axadd .. | .alock .. | .aloop .. | .afence => true
  | _ => false

/-- Is the instruction a `cmpxchg`-loop read-modify-write (`aloop`,
PR A7), which emission refuses for now (`Emit.NoDynForms`)? -/
def Instr.isLoop : Instr → Bool
  | .aloop .. => true
  | _ => false

/-- Is the instruction a volatile access (`vload`, `vstore`)? -/
def Instr.isVol : Instr → Bool
  | .vload .. | .vstore .. => true
  | _ => false

/-- Has the instruction its code at its position only (`SCtx.instrAt`:
a volatile access, with its access's label; an `aloop`, with its
loop's retry and exit labels)? -/
def Instr.atPos (i : Instr) : Bool := i.isVol || i.isLoop

/-- Is the instruction one of the dynamic stack's (`dynAlloc`, `alloca`,
`release`; docs/design/VLA.md section 4.5)? -/
def Instr.isDyn : Instr → Bool
  | .dynAlloc .. | .alloca .. | .release .. => true
  | _ => false

/-- Is the instruction an allocation of the dynamic stack (`dynAlloc`,
`alloca`)? -/
def Instr.isDynAlloc : Instr → Bool
  | .dynAlloc .. | .alloca .. => true
  | _ => false

structure Edge where
  target : Label
  args : List VReg
  deriving DecidableEq, Repr

inductive Term where
  | jmp (e : Edge)
  /-- If `a c b` at width `w` then `t` else `f`. -/
  | br (w : Bits) (c : Cond) (a : VReg) (b : Opnd) (t f : Edge)
  | ret (v : Option (Bits × VReg))
  /-- Trap (`Cfg.Term.trap`): emitted as `ud2`. -/
  | trap
  deriving DecidableEq, Repr

structure Block where
  params : List VReg
  body : List Instr
  term : Term
  deriving DecidableEq, Repr

structure Func where
  name : SymRef
  sig : Sig
  /-- The function's slots, as in `Cfg` (selection keeps them). -/
  slots : List SlotDecl
  /-- The tables interpreting the slots' types, as `Cfg.Func.tables`
  (selection keeps them): with the slots, they give the frame's volatile
  bytes (`Bridge.slotVolB`), at which an atomic access hits
  (`Mx.volByte`, docs/design/ATOMICS.md, A4). No other part of
  the semantics reads them. -/
  tables : ObjTables := {}
  /-- The virtual registers receiving the arguments, with their widths. -/
  params : List (Bits × VReg)
  entry : Label
  blocks : List (Label × Block)
  /-- The presumed source positions of the blocks' code, by label
  (`IR/Pos.lean`): one per instruction of a body, and the terminator's.
  No semantics reads it; emission's line rows do (D1b2,
  `Backend/X64/Lines.lean`), when the unit is compiled with them
  (`Compile.Opts.debugLines`). -/
  pos : PosTable := []
  /-- The position of the function's definition (`IR/Pos.lean`: D1b2's
  rows before the first positioned code, the prologue). No semantics
  reads it. -/
  declPos : Option LinePos := none
  /-- For a variadic function, the initial `gp_offset`, `fp_offset` and
  overflow offset past its named parameters (`Cfg.Func.va`, copied by
  selection): its entry installs the trailing arguments in its register
  save area and the caller's overflow area (`Mx.Step.callInt`). -/
  va : Option (Nat × Nat × Nat) := none
  /-- The function has a direct call through a variadic prototype
  (`Cfg.Func.callsVa`, set by selection): it keeps the outgoing argument
  area (`Frame.callsOut`), where a variadic callee of the units has its
  overflow area. -/
  callsVa : Bool := false
  deriving Repr

/-- **`f` makes a dynamic allocation** (`dynAlloc` or `alloca`;
docs/design/VLA.md section 4.5): the classifier the dynamic frame's
emission will use to select the frame pointer (V4); `releaseOk` uses it
now. -/
def Func.dynamic (f : Func) : Bool := f.blocks.any fun lb => lb.2.body.any Instr.isDynAlloc

/-- Is the instruction a `release`? -/
def Instr.isRelease : Instr → Bool
  | .release _ => true
  | _ => false

/-- `f` contains a `release`. -/
def Func.releases (f : Func) : Bool := f.blocks.any fun lb => lb.2.body.any Instr.isRelease

/-- The label of the first entry of `pos`, in table order, that is not
the shape of the blocks: not a block's, a repeat of an earlier entry's
label, or with a body of a different length (`PosTable.misaligned`). -/
def Func.posMisaligned (f : Func) : Option Label :=
  f.pos.misaligned (f.blocks.map fun lb => (lb.1, lb.2.body.length))

/-- The function without its positions. -/
def Func.erasePos (f : Func) : Func := { f with pos := [], declPos := none }

/-- Two functions are the same but for their slots' type tables
(`tables`, whose target holds functions, so that equality of functions
is not computably decidable): then they are equal but for their tables
(`Func.sameCode_eq`). The compiler compares functions by it (`placeFrom`,
whose placement does not read the tables). -/
def Func.sameCode (f g : Func) : Bool :=
  decide (f.name = g.name) && decide (f.sig = g.sig) && decide (f.slots = g.slots) &&
    decide (f.params = g.params) && decide (f.entry = g.entry) &&
    withPtrEq f.blocks g.blocks (fun _ => decide (f.blocks = g.blocks)) (fun h => by simp [h]) &&
    withPtrEq f.pos g.pos (fun _ => decide (f.pos = g.pos)) (fun h => by simp [h]) && decide (f.declPos = g.declPos) && decide (f.va = g.va) &&
    decide (f.callsVa = g.callsVa)

theorem Func.sameCode_refl (f : Func) : f.sameCode f = true := by simp [Func.sameCode, withPtrEq]

theorem Func.sameCode_eq {f g : Func} (h : f.sameCode g = true) : g = { f with tables := g.tables } := by
  cases f; cases g
  simp only [Func.sameCode, withPtrEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

namespace FuncEq

/-- Equality of functions, classically: proofs index a unit's functions
by it (`List.idxOf`). It is not computable (`tables`) and is scoped
(`open scoped Mx.FuncEq`, used only by proofs), so no compiled definition
picks it up; the compiler compares functions with `Func.sameCode`. -/
noncomputable scoped instance classicalDecEq : DecidableEq Func :=
  fun _ _ => Classical.propDecidable _

end FuncEq

/-- `pos` has the shape of the blocks (`IR/Pos.lean`): what emission's
line rows check before reading it. -/
def Func.posAligned (f : Func) : Bool := f.posMisaligned.isNone

structure Unit where
  target : String
  globals : List Lc.Global
  decls : List Lc.FuncDecl
  funcs : List Func
  /-- The unit's external symbols that have a `visibility` attribute, the
  default (`false`) or hidden (`true`): emission's input for the
  visibility of a definition's ELF symbol (`Emit.visOf`) and of an
  undefined symbol the emitted code or data still refers to
  (`Emit.undefVis`; one whose every use was discarded stays default).
  Nothing else reads it. -/
  visAttrs : List (String × Bool) := []
  deriving Repr


/-! ### Well-formedness

`Mx.Ok`: the invariants of an `Mx` unit that are not structural, the
analogue of `Cfg.Ok` (docs/design/COMPILER-ARCH.md, *Intermediate
languages*). Emission relies on them; selection establishes them
(`Select.ok`). `Unit.check` decides them (`Unit.check_ok`). -/

/-- The width of a scalar type's values. -/
def width : Sty → Bits
  | .int w _ => w
  | .ptr => .b64
  | .flt .f32 => .b32
  | .flt .f64 => .b64

/-- A signature type's width and register class (`true`: SSE), as a
call of it passes or returns it (`Emit.callDeclared`; `declFits` spells
out the same pairs). -/
def styKey (t : Sty) : Nat × Bool := ((width t).n, t.isFlt)

/-- An argument's width and register class. -/
def argKey (a : Arg) : Nat × Bool := (a.w.n, a.flt)

/-- A call result's width and register class. -/
def retKey (r : Bits × Bool × Option VReg) : Nat × Bool := (r.1.n, r.2.1)

/-- The ABI classes of a function's parameters, in order (`true`: SSE, a
floating parameter; otherwise INTEGER), from its signature. -/
def Func.pflt (f : Func) : List Bool := f.sig.params.map Sty.isFlt

/-- The ABI class of a function's result (`true`: SSE), from its
signature; `false` for a `void` function. -/
def Func.rflt (f : Func) : Bool := f.sig.ret.any Sty.isFlt

/-- The block with label `l` of a function (the first, under `Ok` the
only one). -/
def Func.block (f : Func) (l : Label) : Option Block := (f.blocks.find? (·.1 == l)).map (·.2)

def Term.edges : Term → List Edge
  | .jmp e => [e]
  | .br _ _ _ _ t f => [t, f]
  | .ret _ | .trap => []

def Addr.slots (a : Addr) : List SlotId :=
  match a.base with
  | .slot s => [s]
  | _ => []

def Opnd.slots : Opnd → List SlotId
  | .mem a => a.slots
  | _ => []

/-- The slots an instruction names. -/
def Instr.slots : Instr → List SlotId
  | .mov _ _ src | .movx _ _ _ src => src.slots
  | .store _ a src => a.slots ++ src.slots
  | .lea _ a => a.slots
  | .vload _ _ a => a.slots
  | .vstore _ a src => a.slots ++ src.slots
  | .aload _ _ a | .astore _ _ a _ | .axchg _ _ a _ | .axadd _ _ _ a _ | .alock _ _ a _ | .aloop _ _ _ a _ => a.slots
  | .alu _ _ _ _ b | .shift _ _ _ _ b | .setcc _ _ _ _ b => b.slots
  | _ => []

def Term.slots : Term → List SlotId
  | .br _ _ _ b _ _ => b.slots
  | _ => []

def Block.slots (b : Block) : List SlotId := b.body.flatMap Instr.slots ++ b.term.slots

/-- An edge goes to a block of `f` with as many parameters as it has
arguments. -/
def Func.edgeOk (f : Func) (e : Edge) : Bool :=
  match f.block e.target with
  | some b => b.params.length == e.args.length
  | none => false

/-- The invariants of a function. -/
structure Func.Ok (f : Func) : Prop where
  /-- Each label labels one block. -/
  labels : (f.blocks.map (·.1)).Nodup
  /-- The entry block exists and has no parameters. -/
  entry : ∃ b, f.block f.entry = some b ∧ b.params = []
  /-- Every edge goes to a block, with the block's arity. -/
  edges : ∀ lb ∈ f.blocks, ∀ e ∈ lb.2.term.edges, f.edgeOk e = true
  /-- A block's parameters are distinct registers. -/
  blockParams : ∀ lb ∈ f.blocks, lb.2.params.Nodup
  /-- The function's parameters are distinct registers, at the widths
  of its signature. -/
  params : (f.params.map (·.2)).Nodup
  sig : f.params.map (·.1) = f.sig.params.map width
  /-- Slots are declared once, and every slot named is declared. -/
  slots : (f.slots.map (·.id)).Nodup
  slotRefs : ∀ lb ∈ f.blocks, ∀ s ∈ lb.2.slots, s ∈ f.slots.map (·.id)

/-- The invariants of a unit: its functions are well formed and have
distinct names. -/
structure Unit.Ok (u : Unit) : Prop where
  funcs : ∀ f ∈ u.funcs, f.Ok
  names : (u.funcs.map (·.name)).Nodup

/-- Decide `Func.Ok`. -/
def Func.check (f : Func) : Bool :=
  decide (f.blocks.map (·.1)).Nodup &&
  (match f.block f.entry with | some b => b.params.isEmpty | none => false) &&
  f.blocks.all (fun lb => lb.2.term.edges.all f.edgeOk) &&
  f.blocks.all (fun lb => decide lb.2.params.Nodup) &&
  decide (f.params.map (·.2)).Nodup &&
  decide (f.params.map (·.1) = f.sig.params.map width) &&
  decide (f.slots.map (·.id)).Nodup &&
  f.blocks.all (fun lb => lb.2.slots.all fun s => decide (s ∈ f.slots.map (·.id)))

/-- Decide `Unit.Ok`. -/
def Unit.check (u : Unit) : Bool := u.funcs.all Func.check && decide (u.funcs.map (·.name)).Nodup

theorem Func.check_ok {f : Func} (h : f.check = true) : f.Ok := by
  simp only [Func.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, ?_, h3, h4, h5, h6, h7, h8⟩
  revert h2
  cases f.block f.entry with
  | none => simp
  | some b => intro h; exact ⟨b, rfl, List.isEmpty_iff.mp h⟩

theorem Unit.check_ok {u : Unit} (h : u.check = true) : u.Ok := by
  simp only [Unit.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨fun f hf => Func.check_ok (h.1 f hf), h.2⟩

end VerifiedCC.Backend.X64.Mx
