/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Event
import VerifiedCCSpec.Target.X64.Open
import X86Asm.Call.Classify

/-!
# The System V ABI at the boundary: `AbiMatch` (decision 50)

The one trusted statement of how the C semantics' events appear on the
machine (docs/design/ABI-MATCH.md, section 4). `Abi.EvMatch` relates a
machine event (`X64Event`) to a block of C events, and the theorems
compare the open target semantics' traces with the C semantics' through
it (`Sem.RefinesBy`, `Sem/Match.lean`):

* a call out of our code is the C event `extCall f vs sp` when it reaches
  the address the link gives `f`, the arguments `vs` are where the System
  V psABI (§3.2.3) puts them, as the shared classifier
  (`X86Asm.Call.classify`, lean-verified-asm) places them, in the argument
  registers or the stack slots above the return address, `%al` bounds the
  vector registers used (§3.5.7; every call out, as for a call that may reach
  a variadic function: decision 50, Q2), the stack is aligned
  (`rsp + 8` a multiple of 16 at the callee's entry) and the direction
  flag is clear (§3.2.1, §3.2.2), with the layout witness `sp` the end
  of the argument window (`outWitness`);
* a call into our code is `callIn fa vs ops lo top` at the address `fa`, with
  the arguments where the psABI puts them (an argument in a stack slot
  the environment could not pass is `AbiVal.unread`), the same
  operations, the stack's low end `lo` the machine event's (`Image.stackLo`) and the stack top `top` the caller's `%rsp` (`inWitness`), or, for a definition the C semantics may call in to
  (`C.CallInTarget`) that the domain does not cover,
  `callInUncovered fa ops`;
* a return is `extRet v ops` or `retOut v mem` with the result in the
  registers the psABI returns it in (`%rax`, then `%rdx`, or `%xmm0`),
  and a return out's snapshot `mem` is the target's data memory
  (`X64.byte`);
* `envStep`, `exit` and `abort` carry the same operations and status;
* one instruction's data accesses are the volatile accesses `vol` it
  performs, in order, each of the same kind, address and bytes (an
  `xchg`'s read and write of one span may be one volatile write, and an
  instruction's read and write of one span one volatile read-modify-write,
  `C.Event.volRMW`); an
  access that performs none touches no range of `Ctx.volRanges` (the
  ranges `Open.volRangesOf` selects: each global the units define, or
  declare and use, whose type is volatile
  or an array, of any depth, of volatile elements (`C.hasVolatile`),
  whole, at the address the link resolves its label to (one with no
  address gives no range); a structure's or union's volatile member is
  not looked at, and the slice has none; the selection does not look at
  storage duration, and since the slice refuses `_Thread_local` these
  are objects of static storage duration), or ends its block with `C.Event.forbidden`, which no
  C step on a trace from startup makes (`openLTS_abiEvents`). So, on the
  matched part of a trace, every access whose span overlaps a range of
  `volRanges` performs a source volatile access, at the access's
  starting address, in
  order (an `xchg`'s read and write of one span together performing one
  volatile write, or an instruction's read and write of one span one
  volatile read-modify-write), and none is missing; an unmatched access to one ends
  the matched part (`forbidden`). The ranges are addresses; since #29
  the initial states pin the block of each static object whose label
  the link places to that address (`Main.pins`), revealed or not, so the source cannot place an unshared
  static volatile object at another's address, and the guarantee is per
  object over the bytes of its range inside its pinned block. For an
  object of no C size the range is its symbol's extent, which need not
  be its block's size, and the bytes of the range past the block are
  matched by address only: another source object may be placed there
  (docs/design/ABI-MATCH.md §7). For an
  automatic volatile object, and a
  volatile access to an object outside `volRanges`, every source access
  is made in order, and the target may make others.

The argument and result values are scalars here, of class INTEGER (an
integer or pointer of 1, 2, 4, 8 or 16 bytes) or SSE (a `float` or
`double`): an aggregate or another ABI value has no case (`abiTy`), so no
event with one matches. The classifier is given no result type. A
call in whose result `C.retInMem` puts in memory matches as one of
scalars: the C side passes the address itself and, on a return with a
value, returns it (`C.InArgs.mem`, `C.Step.retOutMem`; a definition
that reaches its `}` returns any INTEGER bits,
`C.Step.retOutMemMissing`). A call out whose result is of
class MEMORY has no matching return (`RetAt`), and its arguments are
checked as for a function without the hidden pointer: such calls are
outside the guarantee (the intake refuses them), until the aggregates
step adds the result type to the event.
-/

namespace VerifiedCC.Target.Abi

open VerifiedCC.C (AbiVal)
open VerifiedAsm.Call (Scalar IntSize)
open X86Asm.Call (Gpr Loc Piece ArgLoc ArgInfo RetLoc classify retLocOf)

/-- What `AbiMatch` needs of the link and the source: the address of each
symbol (`Open.addrNat` of the linked program), and the byte ranges
`[lo, hi)` of the volatile objects `Open.volRangesOf` selects: the
globals whose type has a volatile part that the units define, and those
they declare and use but foreign code defines (a declaration of a
`volatile int device` with external linkage that is no definition, not
a tentative one (C17 6.9.2p2), `Open.volsOf`). The selection does not look at storage
duration; these are objects of static storage duration because the
slice refuses `_Thread_local`. An access that performs no source event
matches only if it touches none of them (`AccsMatch.skip`); one that
touches one ends its block with `C.Event.forbidden`
(`AccsMatch.forbidden`). -/
structure Ctx where
  addr : String → Option Nat
  volRanges : List (Nat × Nat)

/-! ## Values and registers -/

/-- The classifier's type of a C-level ABI value: an INTEGER value of 1,
2, 4, 8 or 16 bytes (its signedness does not change its class), or an SSE
value of 4 or 8 bytes; none for an aggregate. An argument the
environment did not pass (`AbiVal.unread`) has the type of its class at
the same supported widths (none at any other width), so that a call in's arguments are classified with the layout of
the event's own shapes whatever the environment passed (`ArgsInAt`).
The callee's definition is not consulted here. For a call in to a
covered definition the C semantics may call in to (`C.CallInTarget`,
`C.DefCovered`), `C.CallInShape` makes the shapes its incoming ones
(`C.inShapes`, by `Param.incoming`: a K&R `float` parameter receives a
`double`); a call in to no target admits any shape, and is matched by
the canonical `callIn fa [] ops (inWitness d)`. -/
def abiTy : AbiVal → Option VerifiedAsm.Call.CType
  | .mk w _ | .unread false w =>
    if w = 8 then some (.scalar (.int .b1 false)) else if w = 16 then some (.scalar (.int .b2 false))
    else if w = 32 then some (.scalar (.int .b4 false)) else if w = 64 then some (.scalar (.int .b8 false))
    else if w = 128 then some (.scalar (.int128 false)) else none
  | .sse w _ | .unread true w => if w = 32 then some (.scalar .float) else if w = 64 then some (.scalar .double) else none
  | .agg _ => none

/-- The `n` little-endian bytes of the number `x`. -/
def leBytes (x : Nat) (n : Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (x / 256 ^ i)

/-- The bytes of an ABI value, little-endian (its object representation
on x86-64). An argument the environment did not pass has none. -/
def valBytes : AbiVal → List (BitVec 8)
  | .mk w v | .sse w v => leBytes v.toNat (w / 8)
  | .agg bs => bs
  | .unread .. => []

/-- The value and width in bytes of a register the classifier names: an
INTEGER register's 64 bits, an argument or result `%xmm` register's low
128 bits (`%xmm0`–`%xmm7`); none for an x87 register (outside the
slice). -/
def regVal (d : MachineData) : Loc → Option (Nat × Nat)
  | .gpr .rdi => some (d.regs.rdi.toNat, 8)
  | .gpr .rsi => some (d.regs.rsi.toNat, 8)
  | .gpr .rdx => some (d.regs.rdx.toNat, 8)
  | .gpr .rcx => some (d.regs.rcx.toNat, 8)
  | .gpr .r8 => some (d.regs.r8.toNat, 8)
  | .gpr .r9 => some (d.regs.r9.toNat, 8)
  | .gpr .rax => some (d.regs.rax.toNat, 8)
  | .xmm 0 => some ((d.zmms.zmm0.setWidth 128).toNat, 16)
  | .xmm 1 => some ((d.zmms.zmm1.setWidth 128).toNat, 16)
  | .xmm 2 => some ((d.zmms.zmm2.setWidth 128).toNat, 16)
  | .xmm 3 => some ((d.zmms.zmm3.setWidth 128).toNat, 16)
  | .xmm 4 => some ((d.zmms.zmm4.setWidth 128).toNat, 16)
  | .xmm 5 => some ((d.zmms.zmm5.setWidth 128).toNat, 16)
  | .xmm 6 => some ((d.zmms.zmm6.setWidth 128).toNat, 16)
  | .xmm 7 => some ((d.zmms.zmm7.setWidth 128).toNat, 16)
  | _ => none

/-- The bytes the pieces `ps` hold, the first at offset `off` of the
value: each piece's bytes are the low `size` bytes of its register, and
the pieces are consecutive. -/
def piecesBytes (d : MachineData) : List Piece → Nat → Option (List (BitVec 8))
  | [], _ => some []
  | p :: ps, off => do
    let (x, w) ← regVal d p.loc
    if p.offset = off ∧ p.size ≤ w then
      let r ← piecesBytes d ps (off + p.size)
      pure (leBytes x p.size ++ r)
    else none

/-- The width in bits of an ABI value. -/
def valWidth : AbiVal → Nat
  | .mk w _ | .sse w _ | .unread _ w => w
  | .agg bs => bs.length * 8

/-- The `n` bytes of the data memory at `a`, if mapped. -/
def memBytes (m : DataMem) (a : Nat) (n : Nat) : Option (List (BitVec 8)) :=
  (List.range n).mapM fun i => X64.byte m (a + i)

/-- The bytes of an argument placed at `i`, with `d` the machine data at
the callee's first instruction: its register pieces, or its stack slot,
which starts at the callee's `%rsp + 8 + off`, of the type's size. The
classifier's offsets are from the caller's `%rsp` just before the
`call`, which is the callee's `%rsp + 8`, as the `call` pushed the
return address. -/
def argBytes (d : MachineData) (i : ArgInfo) : Option (List (BitVec 8)) :=
  match i.loc with
  | .regs ps => piecesBytes d ps 0
  | .stack off => memBytes d.dmem (d.regs.rsp.toNat + 8 + off) i.ty.size

/-- An argument placed at `i` lies in the stack window `[rsp + 8, top)`:
a register argument always does, and a stack slot must end by `top`. The
whole snapshot is a machine fact, but a stack argument is read only from
the window, so it cannot be bytes of a region mapped above the stack
(docs/design/ABI-MATCH.md, section 4). -/
def InWindow (d : MachineData) (top : Nat) (i : ArgInfo) : Prop :=
  match i.loc with
  | .regs _ => True
  | .stack off => d.regs.rsp.toNat + 8 + off + i.ty.size ≤ top

/-! ## The relation -/

/-- **The arguments `vs` are where the psABI puts them** (§3.2.3), with
`d` the machine data at the callee's first instruction and `top` the end
of the stack window: each is a scalar of the slice (`abiTy`), and the
classifier's placement of the list holds its bytes, a stack argument
within the window (`InWindow`). -/
def ArgsAt (vs : List AbiVal) (d : MachineData) (top : Nat) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧
    (classify ⟨none, tys, false⟩).args.length = vs.length ∧
    ∀ (i : Nat) v a, vs[i]? = some v → (classify ⟨none, tys, false⟩).args[i]? = some a →
      InWindow d top a ∧ argBytes d a = some (valBytes v)

/-- A stack argument the environment may pass, at a call in: its value
bytes, the type's size from the slot's start (not the slot's padding to
eight bytes), lie in the geometric stack window, ending at or below
`top` (not checked against the live recorded allocations; `top` is
`Open.bound`: the end of the pending call's return slot, past
which is our suspended caller's frame, or the top of the stack when no
call is pending, `Open.bound`), and are mapped. A register argument is
always readable. -/
def Readable (d : MachineData) (top : Nat) (i : ArgInfo) : Prop :=
  match i.loc with
  | .regs _ => True
  | .stack off => InWindow d top i ∧ (memBytes d.dmem (d.regs.rsp.toNat + 8 + off) i.ty.size).isSome

/-- **The arguments `vs` of a call in are where the psABI puts them**,
with `d` the machine data at the callee's first instruction and `top`
the end of the geometric stack window (`Open.bound`): classified as for `ArgsAt` (an argument the
environment did not pass, `AbiVal.unread`, by its class and width, so
the list has the layout of its own shapes, which `C.CallInShape` makes
a covered callee's incoming shapes, `abiTy`, `C.inShapes`), each passed argument is in a
readable slot (`Readable`) holding its bytes, and each `unread` one is
in a slot that is not readable. The two are complementary, so given the
machine event at most one argument list of a given shape matches. -/
def ArgsInAt (vs : List AbiVal) (d : MachineData) (top : Nat) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧
    (classify ⟨none, tys, false⟩).args.length = vs.length ∧
    ∀ (i : Nat) v a, vs[i]? = some v → (classify ⟨none, tys, false⟩).args[i]? = some a →
      (v.isUnread = true ∧ ¬ Readable d top a) ∨
        (v.isUnread = false ∧ Readable d top a ∧ argBytes d a = some (valBytes v))

/-- **`%al` for a call that may reach a variadic function** (psABI
§3.5.7): an upper bound on the number of vector registers the arguments
take, at most 8. Every call out must set it (decision 50, Q2): the event
does not say whether the callee is variadic. -/
def AlOk (vs : List AbiVal) (d : MachineData) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧
    (classify ⟨none, tys, false⟩).sseUsed ≤ (d.regs.rax.toBitVec.setWidth 8).toNat ∧
    (d.regs.rax.toBitVec.setWidth 8).toNat ≤ 8

/-- **The result `v` is where the psABI returns it** (§3.2.3), with `d`
the machine data at the return: nothing for `void` (`none`); a scalar of
the slice in the registers the classifier names (`%rax` then `%rdx` for
INTEGER, `%xmm0` for SSE). An aggregate has no case. -/
def RetAt : Option AbiVal → MachineData → Prop
  | none, _ => True
  | some v, d => ∃ ty, abiTy v = some ty ∧
    match retLocOf (some ty) with
    | .regs ps => piecesBytes d ps 0 = some (valBytes v)
    | _ => False

/-- **A call out's layout witness** (`C.Event.extCall`), with `d` the
machine data at the callee's entry and `top` the top of the stack: the
end of the call's argument window, `rsp + 8 + Open.argWindow`, cut at
the top of the stack, the bound up to which the environment may change
the stack unlisted while the call is the innermost pending one
(`Open.envBound`). -/
def outWitness (d : MachineData) (top : Nat) : Nat := min (d.regs.rsp.toNat + 8 + Open.argWindow) top

/-- **A call in's layout witness** (`C.Event.callIn`), with `d` the
machine data at the callee's first instruction: the call's stack top,
the caller's `%rsp` before the call, `rsp + 8` past the return slot. Its
other part, the low end of the stack, is the machine event's `lo`. -/
def inWitness (d : MachineData) : Nat := d.regs.rsp.toNat + 8

/-- **The C event `c` is the machine event `t`.** A call out reaches the
address the link gives `f`, with the arguments where the psABI puts
them, `%al` set, the direction flag clear and the stack aligned (`rsp + 8`
a multiple of 16 at the callee's entry). A call in is at `fa`, with its
arguments where the psABI puts them. A return has its result in the
psABI's registers, and a return to the environment carries the data
memory at the return, byte by byte (#36's snapshot part). The layout
witnesses are the machine's (docs/design/CODE-MODELS.md, section 10): a
call out's is the end of its argument window (`outWitness`), a call
in's the bottom of the stack and its stack top (`inWitness`). The closed machine's return from
`main` (`mainExit`) carries no stack pointer, and leaves the witness of
its `exit` call free. The
environment's operations and an exit status are
equal. The closed model's return from `main` is the C call `exit(status)`.

A call in with an argument the environment did not pass
(`AbiVal.unread`) has it in a stack slot that is not readable
(`ArgsInAt`). A call in to a definition the C semantics may call in to
(`C.CallInTarget`) that the domain does not cover is
`C.Event.callInUncovered`, at the same address with the same operations:
the C semantics reads no arguments there. This relation checks only
that the address and the operation lists are equal: whether the source has the event is the C
semantics' (`C.EnvViolation`, with the operations checked by
`C.Mem.EnvOps` and `C.Mem.EnvBadOps`). There it is the environment's
violation, unless a read among its operations disagrees with memory
before any operation that is a violation, which makes the response
impossible, as for every response of an admissible shape. -/
def AbiMatch (X : Ctx) : C.Event → X64Event → Prop
  | .extCall f vs sp, .callOut pc d top =>
    X.addr f = some pc ∧ ArgsAt vs d top ∧ AlOk vs d ∧ d.df = false ∧ (d.regs.rsp.toNat + 8) % 16 = 0 ∧
      sp = outWitness d top
  | .callIn fa vs ops lo w, .callIn pc d lo' top ops' => fa = pc ∧ ops = ops' ∧ ArgsInAt vs d top ∧ lo = lo' ∧ w = inWitness d
  | .callInUncovered fa ops, .callIn pc _ _ _ ops' => fa = pc ∧ ops = ops'
  | .extRet v ops, .extRet d ops' => ops = ops' ∧ RetAt v d
  | .retOut v mem, .retOut d => RetAt v d ∧ mem = X64.byte d.dmem
  | .envStep ops, .envStep ops' => ops = ops'
  | .exit s ops, .exit s' ops' => s = s' ∧ ops = ops'
  | .abort ops, .abort ops' => ops = ops'
  | .extCall f vs _, .mainExit s => f = "exit" ∧ vs = [.mk 32 s]
  | _, _ => False

/-- The access `a` touches a byte of a range of `rs`: both are nonempty
and they overlap. Its address and width decide it, not its bytes. -/
def Touches (rs : List (Nat × Nat)) (a : Access) : Prop :=
  ∃ r ∈ rs, r.1 < r.2 ∧ 0 < a.width ∧ a.addr < r.2 ∧ r.1 < a.addr + a.width

/-- **One instruction's accesses perform the volatile events `cs`**, in
order (`xchg`: the instruction is an `xchg` with a memory operand):
* each access is the next volatile event, of the same kind, address and
  bytes (as many as the value's width, its little-endian bytes,
  `valBytes`, which must be determined), or performs none and touches no
  volatile range of `X` (`skip`);
* an `xchg`'s read and then write of one span match one volatile write
  jointly, of the bytes written (`xchg`; without the tag the read may
  still be skipped when it touches no volatile range): a volatile atomic store, which GCC 11 on
  x86-64 lowers to `xchg` for an inline store (a 4-byte `_Atomic int`,
  say) with a constant sequentially consistent order or an order known
  only at run time, and to a plain `mov` with a constant relaxed or
  release order; a 16-byte one is a library call (C17 7.17.7.1 fixes no
  instruction, and 7.17.5 lets lock-free support vary). No other
  instruction may collapse two accesses into one write event, and a plain
  write matching the event needs no exception;
* a read and then a write of one span, by the one instruction, match one
  volatile read-modify-write event `volRMW addr old new` (`rmw`): the
  bytes read are `old`'s and the bytes written `new`'s. It is the event
  of a volatile atomic exchange, read-modify-write or compare-exchange
  (`C.AtomicVolStep`), where x86-64 makes it in one locked instruction
  (`xchg`, `lock xadd`, a `lock`ed arithmetic or bitwise instruction,
  `lock cmpxchg`, which writes back the bytes read when the comparison
  fails, so a failed compare-exchange's event has the value read as both;
  in one lowered to a `cmpxchg` loop, only the successful `lock cmpxchg`
  can match the `volRMW`, the loop's other accesses being events of
  their own; matching the whole loop is A7's, docs/design/ATOMICS.md).
  A separate load and store are two instructions, each with one access,
  and match no such event;
* an access that performs no event and touches a volatile range ends
  the block with `C.Event.forbidden` (`forbidden`), which no C step on
  a trace from startup makes (`openLTS_abiEvents`): the instruction
  then matches only a source that went wrong before that access
  (`Sem.Beh.HasPrefixBy`). The accesses before it are matched in the
  block, which the relation chops (`Sem.Chop`); the source's trace may
  end before any of them.
A volatile event's value is never `unread`: only a call in's arguments
may be (`AbiVal.unread`), and an `unread` of width 0 would otherwise
match an empty access. -/
inductive AccsMatch (X : Ctx) (xchg : Bool) : List Access → List C.Event → Prop
  | nil : AccsMatch X xchg [] []
  | skip {a as cs} : ¬ Touches X.volRanges a → AccsMatch X xchg as cs → AccsMatch X xchg (a :: as) cs
  | vol {a as cs v} : AccsMatch X xchg as cs → v.isUnread = false → a.width * 8 = valWidth v →
      a.bytes = some (valBytes v) →
      AccsMatch X xchg (a :: as) (.vol a.isWrite a.addr v :: cs)
  | xchg {addr w r bs as cs v} : xchg = true → AccsMatch X xchg as cs → v.isUnread = false → w * 8 = valWidth v →
      bs = valBytes v →
      AccsMatch X xchg (.read addr w r :: .write addr w (some bs) :: as) (.vol true addr v :: cs)
  | rmw {addr w r₁ r₂ as cs v₁ v₂} : AccsMatch X xchg as cs → v₁.isUnread = false → v₂.isUnread = false →
      w * 8 = valWidth v₁ → w * 8 = valWidth v₂ → r₁ = some (valBytes v₁) → r₂ = some (valBytes v₂) →
      AccsMatch X xchg (.read addr w r₁ :: .write addr w r₂ :: as) (.volRMW addr v₁ v₂ :: cs)
  | forbidden {a as} : Touches X.volRanges a → AccsMatch X xchg (a :: as) [.forbidden]

/-- **A machine event against a block of C events** (the relation of
`Sem.RefinesBy`): an event other than an access is one C event
(`AbiMatch`); an instruction's accesses are the volatile events they
perform (`AccsMatch`), none if they perform none, with `forbidden` last
if one of them touches a volatile range unmatched. -/
inductive EvMatch (X : Ctx) : X64Event → List C.Event → Prop
  | one {c t} : AbiMatch X c t → EvMatch X t [c]
  | mem {x accs cs} : AccsMatch X x accs cs → EvMatch X (.mem x accs) cs

end VerifiedCC.Target.Abi
