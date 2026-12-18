/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Event
import X86Asm.Call.Classify

/-!
# The System V ABI at the boundary: `AbiMatch` (decision 50)

The one trusted statement of how the C semantics' events appear on the
machine (docs/design/ABI-MATCH.md, section 4). `Abi.EvMatch` relates a
machine event (`X64Event`) to a block of C events, and the theorems
compare traces through it (`Sem.RefinesBy`, `Sem/Match.lean`):

* a call out of our code is the C event `extCall f vs` when it reaches
  the address the link gives `f`, the arguments `vs` are where the System
  V psABI (§3.2.3) puts them, as the shared classifier
  (`X86Asm.Call.classify`, lean-verified-asm) places them, in the argument
  registers or the stack slots above the return address, `%al` bounds the
  vector registers used (§3.5.7; every call, as for a call that may reach
  a variadic function: decision 50, Q2), the stack is aligned
  (`rsp + 8` a multiple of 16 at the callee's entry) and the direction
  flag is clear (§3.2.1, §3.2.2);
* a call into our code is `callIn fa vs ops` at the address `fa`, with
  the arguments where the psABI puts them and the same operations;
* a return is `extRet v ops` or `retOut v mem` with the result in the
  registers the psABI returns it in (`%rax`, then `%rdx`, or `%xmm0`),
  and a return out's snapshot `mem` is the target's data memory
  (`X64.byte`);
* `envStep`, `exit` and `abort` carry the same operations and status;
* one instruction's data accesses are the volatile accesses `vol` it
  performs, in order, each of the same kind, address and bytes; an access
  that performs none touches no range of `Ctx.volRanges` (the volatile
  objects with static storage duration the units define, or declare and
  use). So for an object in `volRanges` every access is a source volatile
  access, in order, and none is missing; for an automatic volatile
  object, and a volatile access to an object outside `volRanges`, every
  source access is made in order, and the target may make others.

The argument and result values are scalars here, of class INTEGER (an
integer or pointer of 1, 2, 4, 8 or 16 bytes) or SSE (a `float` or
`double`): an aggregate or another ABI value has no case (`abiTy`), so no
event with one matches. The classifier is given no result type: a call to
a function whose result is of class MEMORY (a structure returned through
a hidden pointer) has no matching return, as its result is an aggregate
(`RetAt`), and its arguments are checked as for a function without the
hidden pointer: such a call is outside the guarantee (the intake refuses
it), until the aggregates step adds the result type to the event.
-/

namespace VerifiedCC.Target.Abi

open VerifiedCC.C (AbiVal)
open VerifiedAsm.Call (Scalar IntSize)
open X86Asm.Call (Gpr Loc Piece ArgLoc ArgInfo RetLoc classify retLocOf)

/-- What `AbiMatch` needs of the link and the source: the address of each
symbol (`Open.addrNat` of the linked program), and the byte ranges
`[lo, hi)` of the volatile objects with static storage duration
(`Open.volRangesOf`): those the units define, and those they declare and
use but foreign code defines (a `volatile int device;` declared with external linkage,
`Open.volsOf`). An access to any of them that performs no source event
does not match (`AccsMatch.skip`). -/
structure Ctx where
  addr : String → Option Nat
  volRanges : List (Nat × Nat)

/-! ## Values and registers -/

/-- The classifier's type of a C-level ABI value: an INTEGER value of 1,
2, 4, 8 or 16 bytes (its signedness does not change its class), or an SSE
value of 4 or 8 bytes; none for another: an aggregate, or an argument the
environment did not pass (`AbiVal.unread`), which no case matches yet. -/
def abiTy : AbiVal → Option VerifiedAsm.Call.CType
  | .mk w _ =>
    if w = 8 then some (.scalar (.int .b1 false)) else if w = 16 then some (.scalar (.int .b2 false))
    else if w = 32 then some (.scalar (.int .b4 false)) else if w = 64 then some (.scalar (.int .b8 false))
    else if w = 128 then some (.scalar (.int128 false)) else none
  | .sse w _ => if w = 32 then some (.scalar .float) else if w = 64 then some (.scalar .double) else none
  | .agg _ | .unread .. => none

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
`off` bytes above the return address (the classifier's offsets are from
`%rsp` at the `call`, which pushed the return address), of the type's
size. -/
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

/-- **The C event `c` is the machine event `t`.** A call out reaches the
address the link gives `f`, with the arguments where the psABI puts
them, `%al` set, the direction flag clear and the stack aligned (`rsp + 8`
a multiple of 16 at the callee's entry). A call in is at `fa`, with its
arguments where the psABI puts them. A return has its result in the
psABI's registers, and a return to the environment carries the data
memory at the return, byte by byte (#36's snapshot part). The
environment's operations and an exit status are
equal. The closed model's return from `main` is the C call `exit(status)`.

The cases for a definition the domain does not cover
(`C.Event.callInUncovered`), for an argument the environment did not pass
(`AbiVal.unread`), whose stack slot is unreadable, and for a forbidden
access (`C.Event.forbidden`) come with the switch to machine events (PR
C2). Until then no case matches them. -/
def AbiMatch (X : Ctx) : C.Event → X64Event → Prop
  | .extCall f vs, .callOut pc d top =>
    X.addr f = some pc ∧ ArgsAt vs d top ∧ AlOk vs d ∧ d.df = false ∧ (d.regs.rsp.toNat + 8) % 16 = 0
  | .callIn fa vs ops, .callIn pc d top ops' => fa = pc ∧ ops = ops' ∧ ArgsAt vs d top
  | .extRet v ops, .extRet d ops' => ops = ops' ∧ RetAt v d
  | .retOut v mem, .retOut d => RetAt v d ∧ mem = X64.byte d.dmem
  | .envStep ops, .envStep ops' => ops = ops'
  | .exit s ops, .exit s' ops' => s = s' ∧ ops = ops'
  | .abort ops, .abort ops' => ops = ops'
  | .extCall f vs, .mainExit s => f = "exit" ∧ vs = [.mk 32 s]
  | _, _ => False

/-- The access `a` touches a byte of a range of `rs`: both are nonempty
and they overlap. -/
def Touches (rs : List (Nat × Nat)) (a : Access) : Prop :=
  ∃ r ∈ rs, r.1 < r.2 ∧ 0 < a.bytes.length ∧ a.addr < r.2 ∧ r.1 < a.addr + a.bytes.length

/-- **One instruction's accesses perform the volatile events `cs`**, in
order: each access is the next volatile event, of the same kind, address
and bytes (as many as the value's width, and its little-endian bytes,
`valBytes`), or performs none and touches no volatile range of `X`. A
volatile event's value is never `unread`: only a call in's arguments may
be (`AbiVal.unread`), and an `unread` of width 0 would otherwise match an
empty access. -/
inductive AccsMatch (X : Ctx) : List Access → List C.Event → Prop
  | nil : AccsMatch X [] []
  | skip {a as cs} : ¬ Touches X.volRanges a → AccsMatch X as cs → AccsMatch X (a :: as) cs
  | vol {a as cs v} : AccsMatch X as cs → v.isUnread = false → a.bytes.length * 8 = valWidth v →
      a.bytes = valBytes v →
      AccsMatch X (a :: as) (.vol a.isWrite a.addr v :: cs)

/-- **A machine event against a block of C events** (the relation of
`Sem.RefinesBy`): an event other than an access is one C event
(`AbiMatch`); an instruction's accesses are the volatile events they
perform (`AccsMatch`), none if they perform none. -/
inductive EvMatch (X : Ctx) : X64Event → List C.Event → Prop
  | one {c t} : AbiMatch X c t → EvMatch X t [c]
  | mem {accs cs} : AccsMatch X accs cs → EvMatch X (.mem accs) cs

end VerifiedCC.Target.Abi
