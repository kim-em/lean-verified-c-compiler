/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Step

/-!
# The open target semantics with the C semantics' events (milestone 3)

`Target/X64/Machine.lean` runs a unit, or a linked program (`Target/X64/Link.lean`),
as an open process whose boundary events are the spike's (`Spike.Event`:
64-bit arguments and results, byte reads and writes, one return address
`envRet` for every call in). The C semantics (`C.openLTS`) has other
events (`C.Event`): ABI values of the width of their C type, `void`
results, the environment's allocations and frees and its observable I/O,
`exit` and `abort` with the operations of the termination, the
environment's operations during an external call (`envStep`), and a
silent step of the environment during one. This file is
the target semantics the milestone-3 theorems are about
(docs/design/COMPILER-ARCH.md, decision D7; docs/TARGET-SEMANTICS.md,
*The open semantics with the C events*): the same machine (`X64.Fetch`,
`X64.Image.perms`, Kraken's step lifted by `Target.Out`, the guard and
failure rules), with the boundary steps labelled by `C.Event`.

* **Calls out** (`extCall`). At the label of a foreign function `g` our
  units call (`Image.ext g = some sig`), as in `X64.Step.extCall`: the
  event carries, for each argument of `sig`, the low `w` bits of its
  argument register (`w` the argument's width; the upper bits are not
  part of the value, psABI §3.2.3): `%rdi … %r9` for the INTEGER ones,
  `%xmm0 … %xmm7` for the SSE ones, each class counted on its own
  (`AbiSlot`, `argVals`). The pending frame records the result slot.
* **Returns from the environment** (`extRet`): `rax`'s low bits, or
  `%xmm0`'s for an SSE result, at the result width, or `none` for a
  `void` function. Every `%xmm` register is caller-saved (psABI §3.2.1),
  so the environment returns with any values in them: only the
  INTEGER callee-saved registers are kept (`X64.Saved`).
* **Calls in** (`callIn`), *by address*: the environment calls an entry
  of our units (`Image.entries`: the label, the C name, the signature) at
  its address, which the event carries (as `C.Event.callIn`: the ABI calls
  an address, so two units' static functions of one name are told apart),
  pushing a return address `ra` of its choice in foreign code that is no
  foreign function's address (`ForeignRet`: the image's foreign code, or,
  in a dynamically linked program, a shared library's, outside the image,
  `EnvCode`), and the pending `env` frame records `ra`.
  So a callback from inside an external call (`qsort` calling our
  comparator) returns into the caller's code, not to one fixed label: the
  milestone-2 lifting's single `envRet` (COMPILER-ARCH.md, *Open points*)
  is gone.
* **Returns to the environment** (`retOut`): control reaching the `ra` of
  the innermost call in, with the callee-saved registers and `rsp` as the
  environment left them and the direction flag clear. The event records the data memory at the
  return (`byte s.data.dmem`, `C.Event.retOut`'s snapshot); a matching
  source return's snapshot satisfies `C.Mem.SnapOK`, which relates it
  to the source's shared objects.
* **Termination** (`exit`, `abort`): while it has control, the
  environment may end the process (`halted`, final), after its operations
  (the output of flushing the streams, the reads of the buffers it
  flushes).
* **The environment acting during a call** (`envStep`): during an
  external call the environment may make operations and keep control:
  the call stays pending, the memory is as the operations leave it. So a
  library function that writes output and then computes for ever has the
  output in its trace.
* **The environment computing** (`envIdle`): during an external call the
  environment may step silently, for ever (an external call that never
  returns diverges). The target checks no contract, so this step has no
  premise, nor does the C semantics' `envIdle`, whatever the call's
  contract says (a forbidden divergence is a silent divergence, which
  permits only this one; PR 21's second review).
* **Not represented: the environment's activity at the top level**
  (PR 21's seventh review). With nothing pending there is no `envStep`
  or `envIdle`, and the state is final (`lts`): the environment's
  operations then reach the trace only as the operations of its next
  call in, `exit` or `abort`. Operations followed by neither (a host
  reading the units' exported state for ever after the last return) are
  in no trace, so the theorems say nothing about them
  (docs/C-SEMANTICS.md, *Restrictions*, 10).

The target checks no contract, so, unlike the C semantics' states (a
`State` and the trace so far, which the contracts see), its states carry
no trace: the environment's responses are unrestricted here, and the
theorems compare traces (`Sem.Refines`).

The environment's memory operations (`Ops`) are the C semantics' `EnvOp`s,
checked against the mapping: a read sees a mapped byte, a write hits a
mapped byte, an allocation `alloc a n` names `n` mapped bytes at `a`, none
of them read-only (and the state records the allocation), a free `free a` ends the recorded
allocation at `a`, and the I/O operations (`output fd v`, `input fd v`)
touch no memory: they put what the process observably does into the
trace. Besides its listed operations, while it has control the
environment may (`Scribble`):

* change any byte of the free stack below the bound (as in `X64.EnvMem`);
* change, map or unmap any byte that is *private* to it (`Private`): below
  `2 ^ 47` (the canonical lower half, `X64.Canonical`, which is also the
  bound of the C semantics' placements, `C.Mem.addrBound`), outside the code, the guard and the stack, outside the bytes
  the units' objects may occupy (`Image.visible`: our units' pieces, and
  the extent of every object symbol the units declare), and outside every
  live recorded allocation. This is the C library's own state (its static
  data, its heap's bookkeeping, its other mappings) and every foreign
  object no unit declares (a GCC unit's `count`, which its `next()`
  increments: an unlisted change, PR 21's sixth review), which no C
  object of the source semantics occupies, so the C semantics never sees
  it. The ranges reserved against the environment's allocations
  (`footprint`) are wider: every object symbol's extent.

The loader assumption is `X64.Loaded` of the linked image (in
`Link.LinkLoaded`) and this file's `Boundary`.
-/

namespace VerifiedCC.Target.Open

open VerifiedCC.Sem
open VerifiedCC.Target.X64 (Saved Fetch GuardFault StackFaultAt byte load64 argRegs)
open VerifiedCC.C (Event EnvOp AbiVal)

/-! ## The interface with the environment -/

/-! ### The floats slice, the ABI (PR 2): register classes

A scalar argument or result of the slice is one eightbyte of class
INTEGER (an integer or a pointer) or SSE (a `float` or a `double`;
psABI §3.2.3). The two classes are counted separately: the k-th INTEGER
argument is in the k-th of `%rdi, %rsi, %rdx, %rcx, %r8, %r9`, the k-th
SSE one in `%xmmk` (`k < 8`), whatever their order in the parameter
list; a result is in `%rax` or in `%xmm0`. Arguments past the registers
go on the stack, which is outside the slice (`AbiSig.fitsRegs`), as are
the arguments and results of more than one eightbyte (`__int128`,
aggregates, `_Complex`). This rule is the lifting's own, stated here
without the classifier. A proof outside the trusted base shows that it
agrees with `lean-verified-asm`'s shared classifier
(`X86Asm.Call.classify`) on these signatures
(`VerifiedCC/Target/ClassifyAgree.lean`). The compiler's emitter still
places arguments with its own register list; moving it onto the shared
classifier comes with the compiler's floating calls
(docs/design/FLOATS.md, section 8). -/

/-- The register class and the width in bits of one argument or result:
`int w`, the low `w` bits of an INTEGER register; `sse w`, the low `w`
bits of an `%xmm` register. -/
inductive AbiSlot where
  | int (w : Nat)
  | sse (w : Nat)
  deriving DecidableEq, Repr

/-- The width in bits of a slot. -/
def AbiSlot.width : AbiSlot → Nat
  | .int w | .sse w => w

/-- The INTEGER argument registers a slot takes. -/
def AbiSlot.gprs : AbiSlot → Nat
  | .int _ => 1
  | .sse _ => 0

/-- The SSE argument registers a slot takes. -/
def AbiSlot.xmms : AbiSlot → Nat
  | .int _ => 0
  | .sse _ => 1

/-- The boundary shape of a function under the System V convention, for
the slice's scalar arguments: the slot of each argument, and of the
result (`none` for `void`). -/
structure AbiSig where
  args : List AbiSlot
  ret : Option AbiSlot
  deriving DecidableEq, Repr

/-- A slot of the slice: an INTEGER one of at most 64 bits (one
eightbyte), an SSE one of 32 or 64 bits (a binary32 or binary64 value;
psABI §3.2.3, docs/design/FLOATS.md, section 8). -/
def AbiSlot.ok : AbiSlot → Bool
  | .int w => w ≤ 64
  | .sse w => w == 32 || w == 64

/-- **The signature fits the registers**, counted per class: at most six
INTEGER arguments and at most eight SSE ones, and every argument and the
result a slot of the slice (`AbiSlot.ok`). The boundary rules
(`Step.extCall`, `Step.callIn`), the interface (`extOf`) and the loader
assumption (`Boundary.arity`, `Boundary.entryArity`) all use this one
predicate. -/
def AbiSig.fitsRegs (sig : AbiSig) : Bool :=
  (sig.args.map (·.gprs)).sum ≤ 6 && (sig.args.map (·.xmms)).sum ≤ 8 &&
    (sig.args ++ sig.ret.toList).all (·.ok)

/-- A function of our units the environment may call: the label of its
entry in the linked program, the C name of the function, and its
signature. The `callIn` event carries the entry's address, not its name
(as `C.Event.callIn`); the name relates the entry to its source
function. -/
structure Entry where
  label : Label
  name : String
  sig : AbiSig
  deriving DecidableEq, Repr

/-- The extent of an object with a volatile part (`Iface.vols`): `size n`,
the `n` bytes its type gives it (`C.objSize`), or `elems k`, for an
object of no C size (an array of unknown length that no declaration
completes), the symbol table's size, which the loader assumption asks to
be a positive multiple of the element size `k` (`volsFit`, as
`C.InitBlock.objEnv` asks of the environment's block). -/
inductive VolExtent where
  | size (n : Nat)
  | elems (k : Nat)
  deriving DecidableEq, Repr

/-- The functions on each side of the boundary. -/
structure Iface where
  /-- The foreign functions our units call, by label (their symbol name),
  with their signatures. -/
  ext : List (Label × AbiSig)
  /-- The functions of our units the environment may call. -/
  entries : List Entry
  /-- The objects our units declare, no unit defines and some unit uses
  (the environment's objects, `C.InitBlock.objEnv`), by label, with the size
  and the alignment their declarations give them (`LinkLoaded.objsFit`,
  `LinkLoaded.declsFit`). -/
  objs : List (Label × Nat × Nat) := []
  /-- The declarations of those objects that have no size (an array of
  unknown length, C17 6.7.6.2p4), by label, with their alignment and
  their element size: the environment's block is aligned to every
  declaration's alignment (`C.InitBlock.objEnv`), the incomplete ones
  included (`LinkLoaded.declsFit`), and is a positive whole number of
  elements of each (`objEnv`, for an element of scalar size; `1`
  otherwise, as `volsOf` reads it), which `LinkLoaded.volsFit` asks of
  the symbol's size before using it as the extent. -/
  objAligns : List (Label × Nat × Nat) := []
  /-- The objects with static storage duration whose type has a volatile
  part (`C.hasVolatile`) that our units define, or declare and use, by
  label, with their extent (`VolExtent`: the size their type gives them,
  or, for an object of no C size, the symbol table's size, a whole number
  of elements, `volsFit`). Their bytes are the open process's volatile
  ranges (`Image.volRanges`). -/
  vols : List (Label × VolExtent) := []

/-- The open process: the linked program's `X64.Image` (its executable,
code range, read-only data and stack; its `extArity`, `exported` and
`envRet` are not used here), the boundary (`ext`, `entries`), the foreign
code where the environment's return addresses lie, and the address ranges
the units' objects may occupy. Ranges are `[lo, hi)`. -/
structure Image where
  base : X64.Image
  ext : Label → Option AbiSig
  entries : List Entry
  foreignCode : List (Nat × Nat)
  visible : List (Nat × Nat)
  /-- The table of volatile accesses (milestone 4): at the address of an
  instruction of our units that makes a volatile access, its kind and
  width (`Step.vol`). -/
  vol : Int64 → Option Link.VolAcc := fun _ => none
  /-- The bytes of the objects with a volatile part, `[lo, hi)`: no
  instruction outside the table may access them (`Ordinary`). -/
  volRanges : List (Nat × Nat) := []

/-- `a` lies in one of the ranges `[lo, hi)`. -/
def InRanges (rs : List (Nat × Nat)) (a : Nat) : Prop := ∃ r ∈ rs, r.1 ≤ a ∧ a < r.2

/-- The objects of the environment the interface declares (`F.objs`,
`F.objAligns`), by label. -/
def Iface.declares (F : Iface) (l : Label) : Bool :=
  F.objs.any (·.1 == l) || F.objAligns.any (·.1 == l)

/-- The ranges of our units' pieces in the linked program. -/
def ourRanges (L : Link.Linked) : List (Nat × Nat) :=
  (L.pieces.filter fun p => !p.foreign).map fun p => (p.base, p.hi)

/-- The extents (address and `.size`) of the object symbols of the
symbol table whose label satisfies `keep`. -/
def objRanges (L : Link.Linked) (keep : Label → Bool) : List (Nat × Nat) :=
  L.symbols.filterMap fun d => if d.func || !keep d.name then none else
    (L.addr d.name).map fun a => (a.toBitVec.toNat, a.toBitVec.toNat + d.size)

/-- The size the symbol table records for `l` (`0` if none). -/
def symSize (L : Link.Linked) (l : Label) : Nat := ((L.symbols.find? (·.name == l)).map (·.size)).getD 0

/-- The volatile ranges of a linked program with interface `F`: the
extent of each object of `F.vols` at its label's address (an object
whose label has no address is not in the program). An object of no C
size (an array of unknown length that no declaration completes) takes
its symbol's size, which the loader assumption asks to be a positive
number of elements in a foreign data piece (`volsFit`). -/
def volRangesOf (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) : List (Nat × Nat) :=
  F.vols.filterMap fun (l, x) => ((L.toImage st).addr l).map fun a =>
    (a.toBitVec.toNat, a.toBitVec.toNat + match x with | .size n => n | .elems _ => symSize L l)

/-- **The open process of a linked program** with interface `F`: the
image `L.toImage st`; the foreign code is the foreign `.text` pieces;
the units' objects may lie in our units' pieces and in the extent of
every object symbol of the symbol table that the interface declares (its
address and `.size`: a foreign object our units declare without defining
it, `F.objs`, `F.objAligns`). A foreign object no unit declares (a GCC
unit's own `static int count;`, or a global only foreign code names) is
not among them: its bytes are private to the environment (`Private`), so
the environment may change them unlisted (PR 21's sixth review). It is
still part of the loaded image's footprint (`footprint`), which the
environment never allocates over. -/
def image (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) : Image where
  base := L.toImage st
  ext g := F.ext.lookup g
  entries := F.entries
  foreignCode := (L.pieces.filter fun p => p.foreign && p.kind == .text).map fun p => (p.base, p.hi)
  visible := ourRanges L ++ objRanges L F.declares
  vol pc := (L.vols.find? fun e => (L.toImage st).addr e.1 == some pc).map (·.2)
  volRanges := volRangesOf L st F

/-! ## ABI values -/

/-- The ABI value of width `w` held in a 64-bit register: its low `w`
bits. -/
def abiOf (w : Nat) (r : BitVec 64) : AbiVal := .mk w (r.setWidth w)

/-- The SSE value of width `w` held in an `%xmm` register (`zmm`, its
512 bits in Kraken): its low `w` bits. The upper bits are not part of
it (psABI §3.2.3). -/
def sseOf (w : Nat) (x : BitVec 512) : AbiVal := .sse w (x.setWidth w)

/-- The SSE argument registers `%xmm0`–`%xmm7`, in order (psABI §3.2.3). -/
def xmmArgs (z : RegZmms) : List (BitVec 512) := [z.zmm0, z.zmm1, z.zmm2, z.zmm3, z.zmm4, z.zmm5, z.zmm6, z.zmm7]

/-- The arguments of slots `ss`, each class from its own registers in
order: `rs` the INTEGER argument registers left, `xs` the SSE ones. An
argument past its class's registers would be on the stack, which the
slice has not (`AbiSig.fitsRegs`): the list stops there. -/
def argValsIn : List AbiSlot → List (BitVec 64) → List (BitVec 512) → List AbiVal
  | .int w :: ss, r :: rs, xs => abiOf w r :: argValsIn ss rs xs
  | .sse w :: ss, rs, x :: xs => sseOf w x :: argValsIn ss rs xs
  | _, _, _ => []

/-- The arguments of slots `ss` in the argument registers of `d`: the
INTEGER ones in `%rdi … %r9`, the SSE ones in `%xmm0 … %xmm7`. -/
def argVals (ss : List AbiSlot) (d : MachineData) : List AbiVal := argValsIn ss (argRegs d.regs) (xmmArgs d.zmms)

/-- The result of slot `r` in `d`: an INTEGER one in `rax`, an SSE one in
`%xmm0` (`none` for `void`). -/
def retVal (r : Option AbiSlot) (d : MachineData) : Option AbiVal :=
  r.map fun | .int w => abiOf w d.regs.rax.toBitVec | .sse w => sseOf w d.zmms.zmm0

/-! ## States -/

/-- Who is waiting for a return. -/
inductive Ctl where
  /-- The unit called the environment's function `g`: the registers it
  must preserve and `rsp` at the call, the return address the call pushed
  (saved: the return resumes there whatever the slot holds later), and
  the result slot. -/
  | ext (g : Label) (sv : Saved) (ra : BitVec 64) (ret : Option AbiSlot)
  /-- The environment called the unit: the registers and `rsp` that must
  hold on return, the return address the environment pushed (the unit
  returns by reaching it), and the result slot. -/
  | env (sv : Saved) (ra : BitVec 64) (ret : Option AbiSlot)

/-- The environment's live allocations, as ranges `[a, a + n)`. -/
abbrev Heap := List (Nat × Nat)

inductive OState where
  /-- The unit executes. -/
  | run (s : MachineState) (ctl : List Ctl) (heap : Heap)
  /-- The environment has control. -/
  | wait (s : MachineState) (ctl : List Ctl) (heap : Heap)
  /-- A guard-page fault: stack exhaustion, the permitted fault. -/
  | fault
  /-- A hardware fault that is not a permitted exhaustion (as
  `X64.XState.failHw`): no step, not final, so `stuck`. -/
  | failHw (s : MachineState) (f : Fault)
  /-- An instruction Kraken does not model (as `X64.XState.unsupported`). -/
  | unsupported (s : MachineState) (msg : String)
  /-- The environment ended the process (`exit`, `abort`). -/
  | halted
  /-- The unit executed `ud2`: the invalid-opcode exception (`#UD`),
  which Linux delivers as `SIGILL`, ending the process. It is the trap of
  `__builtin_trap()` (`Sem.Beh.trap`). -/
  | trap

/-- The initial state: the loaded machine, the environment in control,
nothing pending, no allocation of the environment. -/
def init (s₀ : MachineState) : OState := .wait s₀ [] []

/-! ## The environment's memory -/

/-- The byte at `a` is private to the environment (see the module
documentation): canonical, outside the code, the guard and the stack,
outside the bytes the units' objects may occupy, and outside every live
allocation of the environment. -/
def Private (I : Image) (heap : Heap) (a : Nat) : Prop :=
  a < 2 ^ 47 ∧ ¬ (I.base.codeLo ≤ a ∧ a < I.base.codeHi) ∧ ¬ (I.base.guardLo ≤ a ∧ a < I.base.top) ∧
    ¬ InRanges I.visible a ∧ ¬ InRanges heap a

/-- What the environment may do to memory unlisted while it has control:
bytes of the free stack `[stackLo, bound)` may hold anything (staying
mapped or unmapped as they were); private bytes may hold anything, and be
mapped or unmapped; every other byte is unchanged. -/
def Scribble (I : Image) (heap : Heap) (bound : Nat) (m m' : DataMem) : Prop :=
  ∀ a, (I.base.stackLo ≤ a ∧ a < bound → (byte m' a).isSome = (byte m a).isSome) ∧
    (¬ (I.base.stackLo ≤ a ∧ a < bound) → ¬ Private I heap a → byte m' a = byte m a)

/-- Remove the first recorded allocation at `a`. -/
def unrecord (a : Nat) : Heap → Heap
  | [] => []
  | r :: rs => if r.1 = a then rs else r :: unrecord a rs

/-- The environment's listed operations, applied in order: a read sees
the mapped byte (as left by the earlier operations); a write hits a mapped
byte; an allocation of `n` bytes at `a` names mapped bytes none of which
is the image's read-only data (`X64.Image.ReadOnlyAt`: an allocation the
C library hands out, such as `malloc`'s, is writable storage, C17
7.22.3p1), and is recorded; a free of `a` ends the recorded allocation at
`a`, if any; an output or input of a byte touches no memory. The image's
read-only data (`Linked.toImage`) is the hull of its `.rodata` pieces,
one range, when there are `.rodata` pieces, and the `PT_GNU_RELRO`
ranges the link keeps (`Linked.relro`; docs/design/CODE-MODELS.md, D5),
so an allocation touching a byte of either is refused
(docs/C-SEMANTICS.md, *Restrictions*, 12; PR 21's eighth review). A thread start or
the end of the main thread (`EnvOp.threadStart`, `EnvOp.threadExit`)
has no rule: the target model is single-threaded,
as the source is, where it is a contract violation
(docs/C-SEMANTICS.md, *Thread-local storage*). -/
inductive Ops (I : Image) : DataMem → Heap → List EnvOp → DataMem → Heap → Prop
  | nil {m h} : Ops I m h [] m h
  | read {m h a v ops m' h'} : byte m a = some v → Ops I m h ops m' h' → Ops I m h (.read a v :: ops) m' h'
  | write {m h a v ops m' h'} : (byte m a).isSome →
      Ops I (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) h ops m' h' → Ops I m h (.write a v :: ops) m' h'
  | alloc {m h a n ops m' h'} : (∀ x, a ≤ x → x < a + n → (byte m x).isSome ∧ ¬ I.base.ReadOnlyAt x) →
      Ops I m ((a, a + n) :: h) ops m' h' → Ops I m h (.alloc a n :: ops) m' h'
  | free {m h a ops m' h'} : Ops I m (unrecord a h) ops m' h' → Ops I m h (.free a :: ops) m' h'
  | output {m h fd v ops m' h'} : Ops I m h ops m' h' → Ops I m h (.output fd v :: ops) m' h'
  | input {m h fd v ops m' h'} : Ops I m h ops m' h' → Ops I m h (.input fd v :: ops) m' h'

/-- Memory after the environment had control, with free stack below
`bound`: its unlisted changes (`Scribble`), its listed operations in order
(`Ops`), and its unlisted changes again, private to it as the operations
left its allocations. -/
def EnvMem (I : Image) (bound : Nat) (m : DataMem) (h : Heap) (ops : List EnvOp) (m' : DataMem) (h' : Heap) :
    Prop :=
  ∃ m₁ m₂, Scribble I h bound m m₁ ∧ Ops I m₁ h ops m₂ h' ∧ Scribble I h' bound m₂ m'

/-- The bound of the free stack while the environment has control: the
end of the pending call's return slot, or the top of the stack (as
`X64.bound`). -/
def bound (I : Image) : List Ctl → Nat
  | .ext _ sv _ _ :: _ => sv.rsp.toNat + 8
  | _ => I.base.top

/-- The address `a` is the environment's code outside the image
(`ForeignRet`, lane D): canonical (below `2 ^ 47`), outside the code
range, the guard and the stack, and the bytes the units' objects may
occupy. In a dynamically linked program the C library is a shared
object, which the dynamic loader maps outside the image (docs/TRUST.md,
*The dynamic loader*): the startup code's call of `main` returns into
`libc.so.6` (into `__libc_start_call_main`, which has no symbol), and so
does every callback of a library function (`qsort`'s of our comparator).
No instruction of ours lies there (they are in the code range), so
reaching it is only ever a return (`retOut`). -/
def EnvCode (I : Image) (a : Nat) : Prop :=
  a < 2 ^ 47 ∧ ¬ (I.base.codeLo ≤ a ∧ a < I.base.codeHi) ∧ ¬ (I.base.guardLo ≤ a ∧ a < I.base.top) ∧
    ¬ InRanges I.visible a

/-- The return address `ra` of a call in lies in foreign code: the
image's (a foreign `.text` piece, `foreignCode`) or the environment's
outside the image (`EnvCode`: a shared library's, lane D); and it is no
foreign function's address (where the boundary intercepts a call out).

The second condition settles the one overlap of the boundary's
interceptions: control reaching an address that is both the innermost
call in's `ra` and the label of a foreign function `g` our units call
could be a return to the environment (`retOut`) or a call of `g`
(`extCall`). Real return addresses follow a `call` instruction in the
environment's code; one equal to a function's entry needs the call to be
the last instruction before that function, which a compiler emits only
for a call that does not return. So the environment's return addresses
are taken outside the externals' addresses (an assumption about the
environment, docs/TARGET-SEMANTICS.md, *Known gaps*), rather than giving
either step priority: with priority to `retOut`, a call of `g` by our
units at that moment would be a return, and with priority to `extCall`,
a return would be a call. -/
def ForeignRet (I : Image) (ra : BitVec 64) : Prop :=
  (InRanges I.foreignCode ra.toNat ∨ EnvCode I ra.toNat) ∧ ∀ g sig, I.ext g = some sig → I.base.addr g ≠ some (Int64.ofBitVec ra)

/-- The boundary intercepts `pc`: it is the address of a foreign function
our units call, or the return address of the innermost call in. -/
def Intercepted (I : Image) (ctl : List Ctl) (pc : Int64) : Prop :=
  (∃ g sig, I.ext g = some sig ∧ I.base.addr g = some pc) ∨
    ∃ sv ra w ctl', ctl = .env sv ra w :: ctl' ∧ pc.toBitVec = ra

/-! ## Volatile accesses (milestone 4) -/

/-- The access `a` touches a byte of a volatile range of `I`: the two
share a byte, so both are nonempty (an empty range, an object of size
zero, touches nothing; Codex's first review of PR #142). -/
def Touches (I : Image) (a : DataAccess) : Prop :=
  ∃ r ∈ I.volRanges, r.1 < r.2 ∧ a.span.lower.val < a.span.upper.val ∧
    r.1 < a.span.upper.val ∧ a.span.lower.val < r.2

/-- The instruction at `s.pc` touches no volatile range, on any of its
outcomes (`OutA`: the data accesses Kraken's step asks for). -/
def NoVolTouch (I : Image) (s : MachineState) : Prop :=
  ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs →
    ∀ a ∈ accs, ¬ Touches I a

/-- An ordinary instruction: not in the table of volatile accesses, and
touching no volatile range. Every access to the bytes of an object with a
volatile part is then an instruction of the table, whose step is the
access's event (`Step.vol`): an instruction outside the table that would
access them has no step, so a compiled program that makes an unlisted
access to volatile storage has no behaviour the theorems allow. -/
def Ordinary (I : Image) (s : MachineState) : Prop := I.vol s.pc = none ∧ NoVolTouch I s

/-- The premise of the fault rules (`guard`, `trap`, `hwFault`,
`unimpl`): the instruction touches no volatile range (`NoVolTouch`), in
the table or not, and one of the table makes no access at all. A fault
after a granted access is still after the access, and no rule makes it
an event, so an instruction whose outcome is a fault after an access to
a volatile range, or one of the table whose outcome is a fault after any
access (its volatile access, to an automatic object say, which has no
range), has no step (Codex's first and second reviews of PR #142). An
access that is refused is not made, and `OutA` lists only the granted
ones, so an instruction of the table whose access is refused faults. -/
def FaultOk (I : Image) (s : MachineState) : Prop :=
  NoVolTouch I s ∧ (I.vol s.pc = none ∨
    ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs → accs = [])

/-- The little-endian value of the `n` bytes at `a`, if mapped. -/
def loadLE (m : DataMem) (a : Nat) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← byte m a
    let r ← loadLE m (a + 1) n
    pure (b.toNat + 256 * r)

/-- The access `a` is the one the table's entry `k` describes: a write
if `k` is, else a read, of `k.bytes` bytes. -/
def VolMatch (k : Link.VolAcc) : DataAccess → Prop
  | .read span => k.write = false ∧ span.upper.val = span.lower.val + k.bytes
  | .write span => k.write = true ∧ span.upper.val = span.lower.val + k.bytes

/-! ## Steps -/

inductive Step (I : Image) : OState → Option Event → OState → Prop
  /-- One instruction of our units (as `X64.Step.exec`), an ordinary one
  (`Ordinary`). -/
  | exec {s ctl h s'} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → Ordinary I s →
      Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') →
      Step I (.run s ctl h) none (.run s' ctl h)
  /-- **A volatile access** (milestone 4): the instruction at `pc` is in
  the table (`Image.vol`) with entry `k`, and it makes exactly one data
  access, the one `k` describes, to the span `[lo, lo + k.bytes)`. The
  event is the access's kind, address and value: the bytes of the span
  before the step for a read, after it for a write, as an ABI value of
  `8 * k.bytes` bits (C17 5.1.2.3p6; `C.Event.vol`). An instruction of
  the table that makes no data access, or more than one (a split access
  that wraps around the address space, a read-modify-write), has no
  step. -/
  | vol {s ctl h s' k a n} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → I.vol s.pc = some k →
      OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') [a] →
      VolMatch k a →
      loadLE (if k.write then s'.data.dmem else s.data.dmem) a.span.lower.val k.bytes = some n →
      Step I (.run s ctl h) (some (.vol k.write a.span.lower.val (.mk (8 * k.bytes) (BitVec.ofNat _ n))))
        (.run s' ctl h)
  /-- Stack exhaustion witnessed by a stack access (as `X64.Step.guard`).
  The guard is fixed: Linux's main stack instead grows into the pages
  below its mapping, so a real execution is this semantics' only up to
  its first access below the initial mapping, where this step ends it
  (docs/C-SEMANTICS.md, *Restrictions*, 11; PR 21's eighth review). -/
  | guard {s ctl h f} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →
      Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) →
      GuardFault I.base s.data.dmem f → StackFaultAt I.base s.pc s.data.regs f →
      Step I (.run s ctl h) none .fault
  /-- An invalid opcode (`#UD`, Kraken's `invalid_opcode`, which only
  `ud2` raises): the process traps (`SIGILL`). -/
  | trap {s ctl h} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →
      Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault .invalidOpcode) →
      Step I (.run s ctl h) none .trap
  /-- Any other hardware fault is recorded in `failHw` (as `X64.Step.hwFault`). -/
  | hwFault {s ctl h f} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →
      Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) →
      ¬ (GuardFault I.base s.data.dmem f ∧ StackFaultAt I.base s.pc s.data.regs f) → f ≠ .invalidOpcode →
      Step I (.run s ctl h) none (.failHw s f)
  /-- An instruction Kraken does not model (as `X64.Step.unimpl`). -/
  | unimpl {s ctl h msg} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →
      Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.unimplemented msg) →
      Step I (.run s ctl h) none (.unsupported s msg)
  /-- A call to the foreign function `g`, at its label, under the
  conditions of `X64.Step.extCall`; the arguments at `sig`'s slots, in
  the INTEGER and SSE argument registers (`argVals`), for a signature
  that fits them (`AbiSig.fitsRegs`). -/
  | extCall {s ctl h g sig ra} : I.ext g = some sig → sig.fitsRegs → I.base.addr g = some s.pc →
      (s.data.regs.rsp.toNat + 8) % 16 = 0 → s.data.df = false →
      load64 s.data.dmem s.data.regs.rsp.toNat = some ra →
      I.base.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat + 8 ≤ I.base.top →
      Step I (.run s ctl h) (some (.extCall g (argVals sig.args s.data)))
        (.wait s (.ext g (Saved.of s.data.regs) ra sig.ret :: ctl) h)
  /-- The innermost external call returns `v` (the low bits of `rax`, or
  of `%xmm0` for an SSE result, at the result width, `none` for `void`:
  `retVal`), after the environment's memory operations, to the return
  address saved at the call, with the callee-saved registers preserved
  and `rsp` just above the return slot (as `X64.Step.extRet`). The
  `%xmm` registers, all caller-saved (psABI §3.2.1), and every other
  register not in `Saved` hold anything. -/
  | extRet {s g sv ra w ctl h ops m' h' d'} :
      EnvMem I (sv.rsp.toNat + 8) s.data.dmem h ops m' h' →
      d'.dmem = m' → sv.Holds { d'.regs with rsp := sv.rsp } → d'.regs.rsp = sv.rsp + 8 → d'.df = false →
      Step I (.wait s (.ext g sv ra w :: ctl) h) (some (.extRet (retVal w d') ops))
        (.run ⟨d', Int64.ofBitVec ra⟩ ctl h')
  /-- The environment calls the entry `e` of our units at its address
  `pc` (the event's), after its memory operations: with a stack pointer
  of its choice whose return slot lies in the free stack below
  `bound I ctl` and holds a return address `ra` in foreign code, no
  foreign function's (`ForeignRet`), the arguments in the argument
  registers (at `e`'s slots, INTEGER and SSE, `argVals`, for a signature
  that fits them), any values in the other registers, the `%xmm` ones
  included. -/
  | callIn {s ctl h e pc ops m' h' d' ra} :
      e ∈ I.entries → I.base.addr e.label = some pc → e.sig.fitsRegs →
      EnvMem I (bound I ctl) s.data.dmem h ops m' h' →
      (d'.regs.rsp.toNat + 8) % 16 = 0 → I.base.stackLo ≤ d'.regs.rsp.toNat →
      d'.regs.rsp.toNat + 8 ≤ bound I ctl →
      ForeignRet I ra → load64 m' d'.regs.rsp.toNat = some ra →
      d'.dmem = m' → d'.df = false →
      Step I (.wait s ctl h) (some (.callIn pc.toBitVec.toNat (argVals e.sig.args d') ops))
        (.run ⟨d', pc⟩ (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } ra e.sig.ret :: ctl) h')
  /-- The unit returns to the environment: control reaches the return
  address of the innermost call in, with the callee-saved registers and
  `rsp` as the environment left them and the direction flag clear; the
  result is in `rax` or `%xmm0` (`retVal`). The event carries the data
  memory at the return, byte by byte (`byte`; #36's snapshot part). -/
  | retOut {s sv ra w ctl h} : s.pc.toBitVec = ra → sv.Holds s.data.regs → s.data.df = false →
      Step I (.run s (.env sv ra w :: ctl) h) (some (.retOut (retVal w s.data) (byte s.data.dmem))) (.wait s ctl h)
  /-- The environment ends the process with `exit(status)`, after its
  memory operations and output. -/
  | exit {s ctl h st ops m' h'} : EnvMem I (bound I ctl) s.data.dmem h ops m' h' →
      Step I (.wait s ctl h) (some (.exit st ops)) .halted
  /-- The environment ends the process abnormally (`abort`), after its
  memory operations and output. -/
  | abort {s ctl h ops m' h'} : EnvMem I (bound I ctl) s.data.dmem h ops m' h' →
      Step I (.wait s ctl h) (some (.abort ops)) .halted
  /-- During an external call, the environment makes memory operations
  and observable I/O and keeps control: the call stays pending, and the
  memory is as they leave it. -/
  | envStep {s g sv ra w ctl h ops m' h'} : EnvMem I (sv.rsp.toNat + 8) s.data.dmem h ops m' h' →
      Step I (.wait s (.ext g sv ra w :: ctl) h) (some (.envStep ops))
        (.wait { s with data := { s.data with dmem := m' } } (.ext g sv ra w :: ctl) h')
  /-- During an external call, the environment computes without
  interacting. -/
  | envIdle {s g sv ra w ctl h} :
      Step I (.wait s (.ext g sv ra w :: ctl) h) none (.wait s (.ext g sv ra w :: ctl) h)

/-- **The open target semantics.** Final: the environment has control
with nothing pending, or the process has ended. The permitted fault is
stack exhaustion; a `ud2` traps (`Sem.Beh.trap`). With nothing pending the environment's only steps are
a call in, `exit` and `abort`, whose operations carry what it did since
the last return: its activity at the top level otherwise is in no
trace (PR 21's seventh review; docs/C-SEMANTICS.md, *Restrictions*,
10). -/
def lts (I : Image) : LTS OState Event where
  step := Step I
  final := fun | .wait _ [] _ => True | .halted => True | _ => False
  ub := fun _ => False
  fault := fun | .fault => True | _ => False
  trap := fun | .trap => True | _ => False

/-! ## The loader assumption for the boundary -/

/-- The least size of the guard below the stack: one page, the stride of
the compiled code's stack probes (`Boundary.guard`). -/
def guardMin : Nat := 4096

/-- **The boundary's addresses** (with `X64.Loaded` of `I.base`, the
loader assumption of the open process). Every foreign function our units
call has an address (`extAddr`), which holds no instruction (`extStub`),
lies in foreign code (`extForeign`) and is no other such function's
(`extInj`); every signature fits the argument registers, at most six
INTEGER and eight SSE arguments, each argument and the result of at most
64 bits (`AbiSig.fitsRegs`; `arity`, `entryArity`); every entry's label
is at an address whose directives may be fetched (`entryFetch`); the
foreign code lies inside the code range (`foreignInCode`), so a return
address of the environment is outside the guard, the stack and the data;
and the guard is at least `guardMin` bytes (`guard`). -/
structure Boundary (I : Image) : Prop where
  extAddr : ∀ g sig, I.ext g = some sig → ∃ pc, I.base.addr g = some pc
  extStub : ∀ g sig pc, I.ext g = some sig → I.base.addr g = some pc →
    ∀ d ∈ I.base.exe.directivesAtAddress pc, ∀ i, d.directive ≠ .instr i
  extForeign : ∀ g sig pc, I.ext g = some sig → I.base.addr g = some pc → InRanges I.foreignCode pc.toBitVec.toNat
  extInj : ∀ g g' sig sig' pc, I.ext g = some sig → I.ext g' = some sig' →
    I.base.addr g = some pc → I.base.addr g' = some pc → g = g'
  arity : ∀ g sig, I.ext g = some sig → sig.fitsRegs
  entryArity : ∀ e ∈ I.entries, e.sig.fitsRegs
  entryFetch : ∀ e ∈ I.entries, ∃ pc, I.base.addr e.label = some pc ∧ Fetch I.base pc
  foreignInCode : ∀ r ∈ I.foreignCode, I.base.codeLo ≤ r.1 ∧ r.2 ≤ I.base.codeHi
  /-- The guard below the stack is at least `guardMin` bytes, so that a
  function's stack probe (the prologue's, every `guardMin` bytes of its
  frame) cannot step over it (the spike's `hguard`). -/
  guard : I.base.guardLo + guardMin ≤ I.base.stackLo

/-- Every object our units declare and no unit defines (`F.objs`) has,
in the symbol table, a definition at least as large as their
declarations (`objsFit`). The C semantics gives such an object a block
of the declared size (`C.InitBlock.objEnv`), whose bytes the environment
does not change unlisted; a foreign definition smaller than the
declaration would leave bytes the units may access but the environment
owns (C11 6.2.7p2: the declarations of one object must have compatible
types, so such a program is undefined). Decidable, so a link check can
establish it. -/
def objsFit (L : Link.Linked) (F : Iface) : Bool :=
  F.objs.all fun (l, n, _) => L.symbols.all fun d => d.name != l || d.func || decide (n ≤ d.size)

/-- The address of the label `l` in the linked program, as a natural
number. -/
def addrNat (L : Link.Linked) (l : Label) : Option Nat := (L.addr l).map (·.toBitVec.toNat)

/-- **The foreign definitions of what our units declare lie where the
declarations say** (`declsFit`, milestone 3, integration round 3). The
link model does not determine where a foreign symbol lies, how it is
aligned or what kind it is: its label is anywhere in a foreign piece, and
its size is the symbol table's. The check asks:

* (a) every object our units declare, no unit defines and some unit
  uses (`F.objs`, with
  the declarations' size `n` and alignment `al`) has an address `a`, a
  multiple of `al > 0`, with `[a, a + n)` inside one foreign piece that
  is not `.text`, and its symbol is an object (`SymDef.func = false`);
* (b) the extents `[a, a + n)` of two different such objects are
  disjoint;
* (c) every foreign function the interface lists (`F.ext`: every
  function our units declare and no unit defines, used or not; an unused
  declaration still has the foreign symbol's address in the layout) and
  every external (`L.externs`: every foreign function the units may
  call; every foreign function our units refer to is one, since `link`
  fails with `LinkError.noArity` otherwise) lies, if it has an address
  `a`, inside a foreign `.text` piece (`a` before the piece's end; a
  label of `F.ext` has an address by `Boundary.extAddr`).
* (d) every object of `F.objAligns` (a declaration without a size, of an
  object `F.objs` lists from its other declarations, with alignment
  `al`) has an address that is a multiple of `al > 0`.

An image failing it is rejected, which is sound: a foreign definition
incompatible with the units' declarations (of the other kind, smaller,
less aligned, or overlapping another declared object) makes the program
undefined (C17 6.2.7p2: all declarations of an object or function shall
have compatible types; 6.7.5p7: declarations of an object in different
units with different alignment specifiers). Decidable, so a link check
can establish it. -/
def declsFit (L : Link.Linked) (F : Iface) : Bool :=
  (F.objs.all fun (l, n, al) => decide (0 < al) &&
    match addrNat L l with
    | some a => decide (a % al = 0) &&
        L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) && decide (a + n ≤ p.hi)) &&
        L.symbols.any (fun d => d.name == l && !d.func)
    | none => false) &&
  (F.objs.all fun (l, n, _) => F.objs.all fun (l', n', _) => l == l' ||
    match addrNat L l, addrNat L l' with
    | some a, some a' => decide (a + n ≤ a') || decide (a' + n' ≤ a)
    | _, _ => true) &&
  ((F.ext.map (·.1) ++ L.externs.map (·.1)).all fun g =>
    match addrNat L g with
    | some a => L.pieces.any fun p => p.foreign && p.kind == .text && decide (p.base ≤ a) && decide (a < p.hi)
    | none => true) &&
  (F.objAligns.all fun (l, al, _) => decide (0 < al) &&
    match addrNat L l with
    | some a => decide (a % al = 0)
    | none => false)

/-- **Every volatile object of no C size has the extent of a foreign
object** (`volsFit`): an array of unknown length that no declaration
completes (`VolExtent.elems k`, with element size `k`) takes its extent
from the symbol table (`volRangesOf`), and the C semantics gives it a
size the environment chooses, positive and a multiple of `k`
(`C.InitBlock.objEnv`; C17 6.2.6.1p2, 6.2.5p20, 6.7.6.2p1). Rather than
trust the symbol table, the loader assumption asks of each such object
`l`, with `n` its symbol's size (`symSize`):

* `0 < k`, `0 < n` and `n % k = 0`: a whole, positive number of
  elements (a symbol of size zero would give an empty range and leave
  the object's bytes to untagged accesses);
* its symbol is an object (`SymDef.func = false`);
* if it has an address `a`, then `[a, a + n)` lies inside one foreign
  piece that is not `.text` (so it is neither our units' storage nor the
  stack, `Link.LinkLoaded.pieces`), and is disjoint from the extent of
  every other object our units declare and no unit defines: of `F.objs`
  at its declared size, and of `F.objAligns` that `F.objs` does not list
  (an array of unknown length that no declaration completes, volatile
  or not; Codex's fifth review) at its symbol's size, and of every other
  such object. An object of `F.objAligns` whose symbol's size is zero,
  or not a whole number of the declaration's elements, fails this: the
  symbol table does not give its extent, which `C.InitBlock.objEnv`
  makes a positive whole number of elements (Codex's sixth and seventh
  reviews).

An object of the interface with a C size (`VolExtent.size n`, ours or
foreign), at an address `a`, has `[a, a + n)` disjoint in the same way
from every other such object (Codex's sixth review: a complete volatile
object and an overlapping foreign definition of an array of unknown
length that no declaration completes would otherwise pass `declsFit`,
which compares the extents of `F.objs` only, and an ordinary access to
the array would be stuck in the volatile range).

An object only one of our units defines lies in our pieces and has a C
size, so `elems` is the environment's (an object of no C size our units
define is rejected, which is sound). Codex's second, third and fourth
reviews of PR #142. Decidable, so a link check can establish it; it
holds when the units have no volatile object. -/
def volsFit (L : Link.Linked) (F : Iface) : Bool :=
  let sizeless : List (Label × Nat × Nat) := F.objAligns.filterMap fun (l, _, k) =>
    if F.objs.any (·.1 == l) then none else some (l, k, symSize L l)
  let elemExts : List (Label × Nat) := F.vols.filterMap fun (l, x) => match x with
    | .elems _ => some (l, symSize L l)
    | .size _ => none
  let apart (l : Label) (a n : Nat) : Bool :=
    ((F.objs.map fun o => (o.1, o.2.1)) ++ elemExts).all (fun ((l', n') : Label × Nat) => l == l' ||
      match addrNat L l' with
      | some a' => decide (a + n ≤ a') || decide (a' + n' ≤ a)
      | none => true) &&
    sizeless.all fun ((l', k', n') : Label × Nat × Nat) => l == l' ||
      match addrNat L l' with
      | some a' => decide (0 < n') && decide (n' % k' = 0) && (decide (a + n ≤ a') || decide (a' + n' ≤ a))
      | none => true
  F.vols.all fun (l, x) => match x with
    | .size n => match addrNat L l with
        | some a => apart l a n
        | none => true
    | .elems k => decide (0 < k) && decide (0 < symSize L l) && decide (symSize L l % k = 0) &&
        L.symbols.any (fun d => d.name == l && !d.func) &&
        match addrNat L l with
        | some a => L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) &&
              decide (a + symSize L l ≤ p.hi)) && apart l a (symSize L l)
        | none => true

/-- **The loader assumption of a linked program run as an open process**
with interface `F`, of profile `prof` (`Link.Profile`: an executable by
default, or a shared object): the linked program's (`Link.LinkLoaded`: well formed,
`X64.Loaded` of its image, its initial data), the boundary's, the fit of
the foreign objects (`objsFit`), the placement of the foreign
definitions of the units' declarations (`declsFit`), and the extents of
the volatile objects (`volsFit`). -/
structure LinkLoaded (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (s₀ : MachineState)
    (prof : Link.Profile := .exe) : Prop where
  link : Link.LinkLoaded L st s₀ prof
  boundary : Boundary (image L st F)
  objsFit : Open.objsFit L F = true
  declsFit : Open.declsFit L F = true
  volsFit : Open.volsFit L F = true

/-- **The loaded image's footprint**: the addresses the loaded linked
program occupies, from the link and the loader alone. The stack with the
16 bytes below it (`[stackLo - 16, top)`: the System V red zone of the
environment's frame below the units' stack is not the environment's to
allocate over while the units run on it), the `.text` hull (`Image.codeLo`,
`codeHi`: our functions and the foreign functions our units call), our
pieces of every kind (`.text`, `.rodata`, `.data`, `.bss`) and the extent
of every object of the symbol table (`objRanges`: a foreign object our
units declare lies there, `objsFit`, and so does every foreign object no
unit declares, which is not in `Image.visible`, so the environment may
change it unlisted, but not allocate over it). The statements take an environment
that never allocates here (`C.EnvSpec.imageArea` covers the footprint,
docs/C-SEMANTICS.md, *The environment*). So a foreign function cannot
announce such an undeclared global (`EnvOp.alloc`) when it returns its
address: the pointer has no provenance in the source, and the guarantee
ends there (PR 21's seventh review; docs/C-SEMANTICS.md, *Restrictions*,
8 (d)). -/
def footprint (L : Link.Linked) (st : Link.Linked.Stack) (_F : Iface) (x : Nat) : Prop :=
  (st.stackLo - 16 ≤ x ∧ x < st.top) ∨ ((L.hull .text).1 ≤ x ∧ x < (L.hull .text).2) ∨
    InRanges (ourRanges L ++ objRanges L fun _ => true) x

/-! ## The interface of linked C units -/

/-- The label of a symbol of internal linkage `name` of the unit tagged
`tag` (docs/design/LINKING.md: local names are qualified per unit, so that
the labels of a link are distinct). A C identifier has no `.`, so the
label is no external symbol's. -/
def localLabel (tag name : String) : Label := tag ++ "." ++ name

/-- The slot of an argument or result of type `t` (the floats slice, the
ABI, PR 2): an integer or a pointer is INTEGER, of its ABI width
(`C.abiWidth`); a `float` or a `double` is SSE, of its format's width
(`C.abiFmt`, which the C side's `ToAbi` and `OfAbi` use too: 32 or 64
bits, psABI §3.2.3); anything else (`long double`, by the slice's
policy whatever its format, `C.abiFmt`; aggregates) is outside the
slice. -/
def abiSlot (T : LeanCFrontend.Target) (t : LeanCFrontend.Ast.CType) : Option AbiSlot :=
  match t with
  | .float k => (C.abiFmt T k).map fun f => .sse (8 * f.bytes)
  | t => (C.abiWidth T t).map .int

/-- The signature of a function with parameter types `params` and result
type `ret`, when every one is of the slice (`abiSlot`). -/
def abiSig (T : LeanCFrontend.Target) (params : List LeanCFrontend.Ast.CType) (ret : LeanCFrontend.Ast.CType) :
    Option AbiSig := do
  let args ← params.mapM (abiSlot T)
  let r ← match ret with
    | .void => pure none
    | t => (abiSlot T t).map some
  pure { args, ret := r }

/-- The foreign functions linked C units call: every function declared
with external linkage that no unit defines, in a unit that refers to it
(`C.usedSyms`: as `C.unitSyms` and the lowering's declarations, an
unused declaration from a header takes no part in the program), with the
signature of its declarations that have a prototype and are not
variadic (an old-style declaration `int f();` gives no parameter widths,
and a variadic one's arguments past the fixed ones and its `%al` count
of SSE registers are not modelled, psABI §3.5.7; linked declarations
are compatible, so every prototype gives the same signature:
`Open.extOf_lookup`), if its signature fits the argument registers
(`AbiSig.fitsRegs`: at most six INTEGER and eight SSE parameters). The
loader assumption on the intercepted functions (`Boundary.arity`, the
same predicate) so asks nothing of the declarations the program does
not intercept: an unused one, or one with more parameters, which the
slice cannot call (a call has at most six arguments, `Bounds`; function
pointers are outside the slice, so a used declaration is called). -/
def extOf (S : C.Linked) : List (Label × AbiSig) :=
  S.units.flatMap fun P => P.functions.toList.filterMap fun f =>
    if f.linkage == .external && f.type.prototyped && !f.type.variadic && (S.funDefs ⟨none, f.symbol⟩).isEmpty &&
        (C.usedSyms P).contains f.symbol then
      (abiSig S.target (f.type.params.map (·.ty)) f.type.ret.ty).bind fun sig =>
        if sig.fitsRegs then some (f.symbol, sig) else none
    else none

/-- The functions of linked C units the environment may call: every
function a unit defines, at its label (its name for external linkage,
`localLabel` of its unit's tag otherwise), with its C name and the
signature of its parameters as passed (`Param.incoming`, as the C
semantics' `callIn` reads them), but for a variadic one, which the C
semantics' `CallInTarget` excludes too, and one whose signature does not
fit the argument registers (`AbiSig.fitsRegs`), which `Step.callIn`
cannot call: the loader assumption (`Boundary.entryArity`) asks every
entry to fit, so such a definition, which the environment cannot call
in the slice, must not make the whole image's assumption unsatisfiable.
`tags` are the units' tags, in order. -/
def entriesOf (S : C.Linked) (tags : List String) : List Entry :=
  (S.units.zip tags).flatMap fun (P, tag) => P.functions.toList.filterMap fun f =>
    if f.type.variadic then none else f.body.bind fun b =>
      (abiSig S.target (b.params.toList.map (·.incoming.ty)) f.type.ret.ty).bind fun sig =>
        if sig.fitsRegs then
          some { label := if f.linkage == .external then f.symbol else localLabel tag f.symbol, name := f.symbol, sig }
        else none

/-- The objects linked C units declare with external linkage, no unit
defines and some unit uses (the environment's objects, `C.InitBlock.objEnv`:
a symbol of the linked program, `C.Linked.syms`, which has an object
declared and used by some unit, as `C.unitSyms`, the lowering's globals
and `extOf`'s filter: an object only declared, by every unit that
declares it, takes no part in the program), with the size of each of
its declarations of a complete type (`C.objSize`, with the composite
table of the declaring unit; every declaration, used
or not in its own unit, as `objEnv` asks of the block) and its alignment
as the frontend gives it (`GlobalVar.align`, `_Alignas` included: the
alignment the lowering gives the object, `Lower.global`). -/
def objsOf (S : C.Linked) : List (Label × Nat × Nat) :=
  S.units.flatMap fun P => P.globals.toList.filterMap fun g =>
    if g.linkage == .external && (S.objDefs ⟨none, g.symbol⟩).isEmpty && S.syms.contains ⟨none, g.symbol⟩ then
      (C.objSize S.target P.composites g.type.ty).map fun n => (g.symbol, n, g.align)
    else none

/-- The alignments and element sizes (`Iface.objAligns`) of the
declarations without a size (an array of unknown length) of the objects
of `objsOf`: of every such declaration,
under the same filter (external linkage, no definition, a symbol some
unit uses). An unused `_Alignas(32)` declaration `int a[];` beside a
used `int a[4];` still asks the environment's `a` to be 32-aligned
(`C.InitBlock.objEnv`). -/
def objAlignsOf (S : C.Linked) : List (Label × Nat × Nat) :=
  S.units.flatMap fun P => P.globals.toList.filterMap fun g =>
    if g.linkage == .external && (S.objDefs ⟨none, g.symbol⟩).isEmpty && S.syms.contains ⟨none, g.symbol⟩ &&
        (C.objSize S.target P.composites g.type.ty).isNone then
      some (g.symbol, g.align, match g.type.ty with
        | .array e .incomplete => (C.scalarSize S.target e.ty).getD 1
        | _ => 1)
    else none

/-- The size of the object of external linkage `sym` that a declaration
of some unit gives it (C17 6.2.7p2: the declarations of one object have
compatible types, so a complete one gives the object's size), if any. -/
def completeSize (S : C.Linked) (sym : String) : Option Nat :=
  (S.units.flatMap fun Q => Q.globals.toList.filterMap fun g' =>
    if g'.symbol == sym && g'.linkage == .external then C.objSize S.target Q.composites g'.type.ty else none).head?

/-- The objects of linked C units with a volatile part (`C.hasVolatile`:
volatile-qualified, or an array of volatile elements; the slice has no
volatile member, and a structure's members are not looked at, as in the C
semantics) that a unit defines, or declares and uses (`C.usedSyms`, as
the lowering keeps declarations), at their labels (as `entriesOf`: the
symbol for external linkage, `localLabel` of the unit's tag otherwise),
with their sizes (`C.objSize`; for an array of unknown length, the size
a complete declaration of the same object in any unit gives it,
`completeSize`: `VolExtent.size`; if there is none, the element size of
the array, as `C.InitBlock.objEnv` reads it, `C.scalarSize` (`1` for an
element of no scalar size): `VolExtent.elems`; Codex's second and fourth
reviews of PR #142). `tags` are the units' tags, in order. -/
def volsOf (S : C.Linked) (tags : List String) : List (Label × VolExtent) :=
  (S.units.zip tags).flatMap fun (P, tag) => P.globals.toList.filterMap fun g =>
    if C.hasVolatile g.type && (g.status != .declaration || (C.usedSyms P).contains g.symbol) then
      some (if g.linkage == .external then g.symbol else localLabel tag g.symbol,
        match (C.objSize S.target P.composites g.type.ty).or
            (if g.linkage == .external then completeSize S g.symbol else none) with
        | some n => .size n
        | none => .elems (match g.type.ty with
            | .array e .incomplete => (C.scalarSize S.target e.ty).getD 1
            | _ => 1))
    else none

/-- The interface of linked C units with unit tags `tags`. -/
def ifaceOf (S : C.Linked) (tags : List String) : Iface :=
  { ext := extOf S, entries := entriesOf S tags, objs := objsOf S, objAligns := objAlignsOf S,
    vols := volsOf S tags }

/-! ## The closed program -/

/-- States of the whole program: before startup, or running (until it
ends, `.run .halted`). -/
inductive CState where
  | start (s₀ : MachineState)
  | run (t : OState)

/-- The pending call of `exit` that returning from `main` is (C11
5.1.2.2.3; `C.exitFrame`): the environment does its exit processing
(`atexit` handlers, which may call back, flushing) and ends the process;
the call never returns. `sv` is as at the return of `main`, but for its
`rsp`: the stack pointer at the entry of the synthetic call, `rsp - 8`
(where a `call exit` would have pushed its return address), as the
pending frame of every call out records it (`Step.extCall`), so the free
stack during `exit` (`bound`: `sv.rsp + 8`) ends at the startup code's
`rsp`, and exit processing cannot change the startup code's live stack
at and above it (PR 21's sixth review). The startup code's `rsp` is at
least `stackLo + 8` (`Step.callIn`), so `rsp - 8` does not wrap. -/
def exitCtl (s : MachineState) : Ctl := .ext "exit" { Saved.of s.data.regs with rsp := s.data.regs.rsp - 8 } 0 none

/-- The entry of `int main(void)`, the `main` the closed target
semantics boots: at the label `main` (external linkage), with no
arguments and an `int` result. The closed C semantics also boots `int
main(int argc, char *argv[])` (`C.MainDef`, `C.ArgsMem`); its target side,
the System V process entry stack with `argc`, `argv`, `envp` and the
auxiliary vector, is not modelled yet (docs/C-SEMANTICS.md, *The
program's arguments*). -/
def mainEntry : Entry := ⟨"main", "main", ⟨[], some (.int 32)⟩⟩

/-- **The steps of the closed program** (the target side of
`C.closedLTS`): the startup code calls `main` once, with no arguments and
no listed memory operation, silently (C11 5.1.2.2.1): the call in starts
at the address of the label `main`, of the entry `mainEntry` (`int
main(void)`, one of the forms `C.MainDef` boots; another `main` is not
booted), and
expects an `int` result; then every open step
but a call in with nothing pending, a return from a call of `exit`
(7.22.4.4p6) and a return to the top level; the return of `main` with
value `r` is the event of a call of `exit` with `r` (5.1.2.2.3), after
which the environment has control with that call pending (`exitCtl`). -/
inductive CStep (I : Image) : CState → Option Event → CState → Prop
  | boot {s₀ s sv ra h} : mainEntry ∈ I.entries → I.base.addr mainEntry.label = some s.pc →
      Step I (init s₀) (some (.callIn s.pc.toBitVec.toNat [] [])) (.run s [.env sv ra mainEntry.sig.ret] h) →
      CStep I (.start s₀) none (.run (.run s [.env sv ra mainEntry.sig.ret] h))
  | step {t l t'} : Step I t l t' →
      (∀ f args ops s h, l = some (.callIn f args ops) → t ≠ .wait s [] h) →
      (∀ r ops s sv ra w ctl h, l = some (.extRet r ops) → t ≠ .wait s (.ext "exit" sv ra w :: ctl) h) →
      (∀ r sn s h, l = some (.retOut r sn) → t' ≠ .wait s [] h) →
      CStep I (.run t) l (.run t')
  | mainRet {t s h r sn} : Step I t (some (.retOut (some r) sn)) (.wait s [] h) →
      CStep I (.run t) (some (.extCall "exit" [r])) (.run (.wait s [exitCtl s] h))

/-- **The whole-program target semantics.** -/
def closedLTS (I : Image) : LTS CState Event where
  step := CStep I
  final := fun | .run .halted => True | _ => False
  ub := fun _ => False
  fault := fun | .run .fault => True | _ => False
  trap := fun | .run .trap => True | _ => False

end VerifiedCC.Target.Open
