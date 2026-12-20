/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Link
import VerifiedCCSpec.Target.X64.Event
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Step

/-!
# The open target semantics, labelled by machine events (decision 50)

This file is the target semantics the theorems are about
(docs/design/COMPILER-ARCH.md, decision D7; docs/TARGET-SEMANTICS.md,
*The open semantics*). It runs the linked program on the machine
(`X64.Fetch`, `X64.Image.perms`, Kraken's step lifted by `Target.OutA`,
with the guard and failure rules) as an open process. Its labels are
machine events (`Abi.X64Event`, docs/design/ABI-MATCH.md, sections 2 and
3): facts about the machine alone. No source signature, no table the
compiler emits and no list of entries decides a step. The statements
relate these events to the C semantics' events through the one trusted
relation `Abi.EvMatch` (`Sem.RefinesBy`). There the System V psABI's
placement of arguments and results is read (`Abi.AbiMatch`), and so are
the volatile accesses (`Abi.AccsMatch`).

* **Instructions of our code** (`exec`, and the fault rules `guard`,
  `trap`, `hwFault`, `unimpl`): at an address in our units' `.text`
  pieces (`Image.ourText`) that is not the innermost call in's return
  address. A step with no data access is silent. A step with data
  accesses is labelled `.mem xchg accs`: its accesses in order, each with
  its address, width and, when they are determined, the bytes it read or
  wrote (`Abi.liftAccesses`), and whether the instruction is an `xchg`
  with a memory operand (`xchgAt`). The fault rules carry the accesses
  made before the fault the same way.
* **Calls out** (`callOut`): control in a running state at an address
  outside our code that is not the innermost call in's return address.
  The event carries the address, the whole machine data (every register,
  the direction flag, the data memory) and the end of the stack region.
  The pending frame (`Ctl.ext`) records the callee-saved registers, the
  return address the call pushed and the call's destination.
* **Returns from the environment** (`extRet`): to the return address of
  the innermost pending call out, with the callee-saved registers as at
  the call, `rsp` the caller's before its `call` (`sv.rsp + 8`, psABI
  §3.2.2) and the direction flag clear, after the
  environment's operations. The event carries the machine data at the
  return. Every `%xmm` register is caller-saved (psABI §3.2.1), so they,
  and every register outside `X64.Saved`, may hold anything.
* **Calls in** (`callIn`), *by address*: the environment transfers to any
  address of our code, after its operations, pushing a return address
  `ra` of its choice that `ForeignRet` admits, with the stack pointer
  aligned within the stack below the geometric limit (`[stackLo,
  bound)`; it is not checked against `FreeStack`) and the direction flag
  clear. The event
  carries the address, the machine data, the bottom of the stack
  (`stackLo`, which `Abi.AbiMatch` gives the C event's layout witness)
  and the geometric limit `bound` (the end of a pending call out's
  return slot, or the stack's top). Which addresses are functions the environment may call, and
  with which arguments, is the C semantics' (`C.CallInTarget`,
  `C.CallInShape`). A call in to a target the C semantics may call in
  to but `Abi.AbiMatch`'s domain does not cover matches
  `C.Event.callInUncovered` instead, the environment's violation in the
  cases `C.EnvViolation` gives (`envBad` is its only rule; a bundled read can make such a callee
  callable, `C.SemTestsCallInVis.uncovered_after_reads`). For a
  `C.Event.callIn`, the source steps are the `C.Step` rules for the
  event. It enters its target (`callIn`, `callInVol`), or goes wrong
  because its parameters cannot be placed (`callInUB`), when its
  operations are permitted (`C.Mem.EnvOps`) and the rule's other
  premises hold in the memory after them, so a call whose own read
  shares its callee can make it a target
  (`C.SemTestsCallInVis.callIn_after_reads`). It is the environment's
  violation (`envBad`, `C.EnvViolation`) when its shape holds before its
  operations and they are themselves a violation (`C.Mem.EnvBadOps`), or
  when some permitted outcome of them (one way of placing what their
  reads expose; outcomes can differ in which function an address holds)
  has the shape after them and fails the contract, target, arguments or
  stack there. It goes
  wrong at placement (`envPlaceUB`) under that rule's premises: among
  them, the contract and the target judged in the memory before the
  operations (`C.ContractOK`, `C.EnvRespOK`), a read that fails at exposure or closure
  (`C.Mem.EnvPlaceFail`), and no permitted outcome. With none of these
  it has no step, as in `C.SemTestsCallInVis.callIn_after_reads_arity`
  (an argument its callee does not take). A callback from inside an external call (`qsort` calling our
  comparator) returns into the caller's code, not to one fixed label.
* **Returns to the environment** (`retOut`): control reaching the `ra` of
  the innermost call in, with the callee-saved registers and `rsp` as the
  environment left them and the direction flag clear. The event carries
  the machine data, the data memory at the return included: the snapshot
  that `Abi.AbiMatch` matches `C.Event.retOut`'s with, and that a
  matching source return's `C.Mem.SnapOK` relates to the source's shared
  objects.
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
theorems compare traces (`Sem.RefinesBy`).

The environment's memory operations (`Ops`) are the C semantics' `EnvOp`s,
checked against the mapping: a read sees a mapped byte, a write hits a
mapped byte, an allocation `alloc a n` names `n` mapped bytes at `a`, none
of them read-only (and the state records the allocation), a free `free a` ends the recorded
allocation at `a`, and the I/O operations (`output fd v`, `input fd v`)
touch no memory: they put what the process observably does into the
trace. Besides its listed operations, while it has control the
environment may (`Scribble`):

* change any byte of the free stack below the bound (as in `X64.EnvMem`)
  and, while a call out is pending, of the stack bytes above its return
  slot up to `envBound`, its argument window: at most `argWindow` (128)
  bytes, fewer when the stack's top is nearer (the callee owns its stack
  arguments, psABI §3.2.3), but no byte of a live recorded allocation
  there (`FreeStack`: a stack buffer it announced keeps its contents but
  for listed writes, as any allocation does);
* change, map or unmap any byte that is *private* to it (`Private`): below
  `2 ^ 47` (the target's canonical lower half, `X64.Canonical`, which is
  also the bound that `C.Mem.Bounded` puts on a placement,
  `C.Mem.addrBound`; not every C placement is bounded), outside the code, the guard and the stack, outside the bytes
  the units' objects may occupy (`Image.visible`: our units' pieces, and
  the extent of every object symbol the units declare and some unit
  uses), and outside every
  live recorded allocation. This is the C library's own state (its static
  data, its heap's bookkeeping, its other mappings) and the bytes, outside
  those ranges, of every foreign object that no unit declares and uses (a
  GCC unit's `count`, which its `next()`
  increments: an unlisted change, PR 21's sixth review). `Private` is
  a condition on target ranges only; that no C object of the source
  semantics occupies such a byte is a separate correspondence, a fact of
  the related source and target states the proofs use, not of this
  predicate. For the startup blocks, `Main.ImageMem` and the loader
  checks do not establish it in every case: for an object every
  declaration of which lacks a size, the source's block has a size the
  environment chooses, which can cover bytes past the symbol's recorded
  extent that are private here; `compileObj` refuses units that use
  such an object (`Main.pin_consistent`). The ranges reserved against the environment's allocations
  (`footprint`) are wider: the extent of every object symbol the linked
  symbol table keeps (none for a symbol of size 0).

`Image.visible`, from the interface's objects, is the one input from the
source to the open steps (`Step`), and it is not about the ABI: it is the
loader's record of which objects our units share. The closed steps
(`CStep`) also read `Image.extNames`, the interface's functions: whether
a call out at `exit`'s address returns (`NoReturn`).

The loader assumption (`LinkLoaded`) is the linked program's
(`Link.LinkLoaded`: it is well formed, `X64.Loaded` of its image, its
initial data memory, `InitMem`, and its pieces' placement), this file's
`Boundary`, and the link checks `objsFit`, `declsFit` and `volsFit`.
-/

namespace VerifiedCC.Target.Open

open VerifiedCC.Sem
open VerifiedCC.Target.X64 (Saved Fetch GuardFault StackFaultAt byte load64)
open VerifiedCC.Target.Abi (X64Event liftAccesses)
open VerifiedCC.C (EnvOp)

/-! ## The interface with the environment -/

/-- The extent of an object with a volatile part (`Iface.vols`): `size n`,
the `n` bytes its type gives it (`C.objSize`), or `elems k`, for an
object of no C size (`C.objSize` is `none` and no declaration gives the
object a size, `volsOf`: for example an array of unknown length that no
declaration completes), the symbol table's size, which the loader
assumption asks to be a positive multiple of the recorded `k`
(`volsFit`, as `C.InitBlock.objEnv` asks of the environment's block).
Only an array of unknown length whose element has a scalar size
(`C.scalarSize`) records that size as `k`; every other object of no C
size records the default `1`, for which the multiple asks nothing. -/
inductive VolExtent where
  | size (n : Nat)
  | elems (k : Nat)
  deriving DecidableEq, Repr

/-- What the open process needs of the source: the names of the foreign
functions our units call, the foreign objects they declare, and their
objects with a volatile part. It carries no function signatures: how a
call appears on the machine is `Abi.AbiMatch`'s. -/
structure Iface where
  /-- The functions our units declare with external linkage, no unit
  defines and some unit uses, by label (their symbol name): the loader
  assumption places each in foreign code (`declsFit`), at its own address
  (`Boundary.extInj`). -/
  extNames : List Label
  /-- The objects our units declare, no unit defines and some unit uses
  (the environment's objects, `C.InitBlock.objEnv`), by label, with the size
  and the alignment their declarations give them (`LinkLoaded.objsFit`,
  `LinkLoaded.declsFit`). An object declared only without a size (every
  declaration's type has no size in its unit, `C.objSize` is `none`: for
  example an array of unknown length that no declaration with a size
  completes, or a structure or union type incomplete in each declaring
  unit) is not here: of the two lists of object declarations it is in
  `objAligns` only (a volatile one is also in `vols`, as
  `VolExtent.elems`), whose extent neither check establishes. -/
  objs : List (Label × Nat × Nat)
  /-- The declarations of those objects whose type has no size in the
  declaring unit (`C.objSize` with that unit's composites is `none`: for
  example an array of unknown length, C17 6.7.6.2p4, or a structure or
  union type incomplete in that unit, C17 6.2.5p22; `objAlignsOf`), by
  label, with their alignment and their element size. A declaration that
  its own unit does not use contributes a row too, when some unit uses
  the symbol: an unused non-defining declaration of `s` of type
  `struct S`, with `S` incomplete in its unit, beside another unit's use
  of `s`. The environment's block is aligned to every declaration's
  alignment (`C.InitBlock.objEnv`), the incomplete ones included
  (`LinkLoaded.declsFit`), and has a positive size, a multiple of each
  such declaration's element size when that is a scalar size
  (`objEnv`, `C.scalarSize`; for any other element, a row of
  `int rows[][2]`, say, `objEnv` asks no multiple and the row records
  `k = 1`). `LinkLoaded.volsFit` asks a row's
  `k` of the symbol's size only for a row whose label `objs` does not
  list and whose symbol has an address, when it compares that extent
  with a volatile object of another label at an address (`volsFit`'s
  `apart`); a row whose label `objs` lists is compared at the size
  `objs` gives it, and its `k` is not checked. For an object that
  only these declarations declare (none gives it a size, so `objs` does
  not list it), `declsFit` checks only the address's alignment, (d), and
  `objsFit` nothing: its block's size is the environment's choice, not
  tied to the symbol's extent (whenever volatile ranges are selected,
  `volsFit` checks the symbol's extent, whether or not the object is
  volatile, and for one with a volatile part `volRangesOf` takes that
  extent as its volatile range; it checks the block's size in neither
  case). -/
  objAligns : List (Label × Nat × Nat)
  /-- The globals whose type has a volatile part (`C.hasVolatile`) that
  our units define, or declare and use, by label (`volsOf`; it does not
  look at storage duration, and these are objects of static storage
  duration because the slice refuses `_Thread_local`), with their
  extent (`VolExtent`: the size their type gives them,
  or, for an object of no C size, the symbol table's size, a whole number
  of the recorded `k`, which is the element's scalar size for an array
  of unknown length whose element has one and `1` otherwise, `volsFit`). Their bytes are the volatile ranges of the
  boundary relation's context (`volRangesOf`, `Abi.Ctx.volRanges`), not
  an input of the steps. -/
  vols : List (Label × VolExtent)

/-- **The open process**: the linked program's `X64.Image` (its executable,
code range, read-only data and stack; its `extArity`, `exported` and
`envRet` are not used here) and the link's facts the steps and the loader
assumption read. Ranges are `[lo, hi)`. -/
structure Image where
  base : X64.Image
  /-- Our units' code: the ranges of their `.text` pieces. An instruction
  runs only here (`Step.exec`); control anywhere else, but at the
  innermost call in's return address, is a call out (`Step.callOut`). -/
  ourText : List (Nat × Nat)
  /-- The foreign code of the image: the ranges of the foreign `.text`
  pieces. -/
  foreignCode : List (Nat × Nat)
  /-- The ranges of all pieces of the linked image. -/
  pieces : List (Nat × Nat)
  /-- The addresses of the link's foreign function symbols (a symbol
  marked as a function, defined by a foreign piece). -/
  foreignFuns : List Nat
  /-- The addresses of the labels our pieces refer to (the targets of
  their relocations). -/
  ourRefs : List Nat
  /-- The labels of the foreign functions our units call (`Iface.extNames`). -/
  extNames : List Label
  /-- The bytes the units' objects may occupy: our pieces, and the
  extent of every object symbol the interface declares. -/
  visible : List (Nat × Nat)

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


/-- The address of the label `l` in the linked program, as a natural
number. -/
def addrNat (L : Link.Linked) (l : Label) : Option Nat := (L.addr l).map (·.toBitVec.toNat)

/-- The ranges of our units' `.text` pieces. -/
def ourTextOf (L : Link.Linked) : List (Nat × Nat) :=
  (L.pieces.filter fun p => !p.foreign && p.kind == .text).map fun p => (p.base, p.hi)

/-- The addresses of the link's foreign function symbols: the symbols
of the symbol table marked as functions (`SymDef.func`) whose label a
foreign piece defines. -/
def foreignFunsOf (L : Link.Linked) : List Nat :=
  (L.symbols.filter fun d => d.func && L.pieces.any fun p => p.foreign && p.labels.contains d.name).filterMap
    fun d => addrNat L d.name

/-- The labels our pieces mention (`Link.Piece.mentions`: instruction
operands, branch targets, data words). The pieces are those the link
placed in the image: a section a `--gc-sections` link discarded is not
one, and the link resolves no reference of it. -/
def ourMentionsOf (L : Link.Linked) : List Label :=
  (L.pieces.filter (!·.foreign)).flatMap Link.Piece.mentions

/-- The addresses of the labels our pieces refer to (`ourMentionsOf`:
instruction operands, branch targets and data words, plain labels and
modified symbols alike), the targets of their relocations. -/
def ourRefsOf (L : Link.Linked) : List Nat :=
  (ourMentionsOf L).filterMap (addrNat L)

/-- **The open process of a linked program** with interface `F`: the
image `L.toImage st`; our code is our `.text` pieces, the foreign code
the foreign `.text` pieces; the units' objects may lie in our units'
pieces and in the extent of every object symbol of the symbol table that
the interface declares (its address and `.size`: a foreign object our
units declare without defining it and some unit uses, `F.objs`,
`F.objAligns`). A foreign object that no unit declares and uses (a GCC
unit's own `static int count;`, a global only foreign code names, or one
our units declare but never use) contributes no visible extent under its
own name: its bytes are private to the environment where `Private` holds
of them (canonical, below `2 ^ 47`, and outside the `.text` hull
`[codeLo, codeHi)`, the guard, the
stack, our pieces, every other visible extent, such as a declared and
used alias's at the same address, and every live recorded allocation),
so the environment may change those bytes unlisted (PR 21's sixth
review). Its symbol's extent is still part of
the loaded image's footprint (`footprint`) when the linked symbol table
keeps the symbol with a nonzero size, and the statements take an
environment that never allocates over the footprint (`E.imageArea`
covers it). -/
def image (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) : Image where
  base := L.toImage st
  ourText := ourTextOf L
  foreignCode := (L.pieces.filter fun p => p.foreign && p.kind == .text).map fun p => (p.base, p.hi)
  pieces := L.pieces.map fun p => (p.base, p.hi)
  foreignFuns := foreignFunsOf L
  ourRefs := ourRefsOf L
  extNames := F.extNames
  visible := ourRanges L ++ objRanges L F.declares

/-! ## States -/

/-- Where a pending call out went: to the address `pc`, or, for the
closed model's exit processing after `main` returns (`exitCtl`), to no
address. -/
inductive Dest where
  | at (pc : Int64)
  | noReturn
  deriving DecidableEq

/-- Who is waiting for a return. -/
inductive Ctl where
  /-- Our code called out: the registers it must get back and `rsp` at
  the call, the return address the call pushed (saved: the return
  resumes there whatever the slot holds later), and where the call went. -/
  | ext (sv : Saved) (ra : BitVec 64) (dest : Dest)
  /-- The environment called in: the registers and `rsp` that must hold
  on return, and the return address the environment pushed (our code
  returns by reaching it). -/
  | env (sv : Saved) (ra : BitVec 64)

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

/-- The stack bytes the environment may change unlisted while it has
control (`Scribble`): those of `[stackLo, bound)` (the steps pass
`envBound`, the free stack and a pending call out's argument window)
outside every live recorded allocation. A stack buffer the environment
announced (`EnvOp.alloc` of stack bytes, docs/design/CODE-MODELS.md,
section 10, *The caller's objects on the same stack*) is a shared object
while it lives: it keeps its contents but for listed writes, like any
other allocation. -/
def FreeStack (I : Image) (heap : Heap) (bound : Nat) (a : Nat) : Prop :=
  I.base.stackLo ≤ a ∧ a < bound ∧ ¬ InRanges heap a

/-- What the environment may do to memory unlisted while it has control:
bytes of the free stack (`FreeStack`: the stack below `bound`, outside
the live allocations) may hold anything (staying mapped or unmapped as
they were, even if also private, which a `bound` past the stack's top
would allow; the steps' bounds never pass it); private bytes outside
`FreeStack` may hold anything, and be mapped or unmapped; every other
byte is unchanged, a live stack buffer's included. -/
def Scribble (I : Image) (heap : Heap) (bound : Nat) (m m' : DataMem) : Prop :=
  ∀ a, (FreeStack I heap bound a → (byte m' a).isSome = (byte m a).isSome) ∧
    (¬ FreeStack I heap bound a → ¬ Private I heap a → byte m' a = byte m a)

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

/-- Memory after the environment had control, changing the stack below
`bound` (the steps pass `envBound`: the free stack and a pending call
out's argument window) outside the live recorded allocations
(`FreeStack`): its unlisted changes (`Scribble`, over the heap `h`
before the operations), its listed operations in order (`Ops`), and its
unlisted changes again (over the heap `h'` the operations left). -/
def EnvMem (I : Image) (bound : Nat) (m : DataMem) (h : Heap) (ops : List EnvOp) (m' : DataMem) (h' : Heap) :
    Prop :=
  ∃ m₁ m₂, Scribble I h bound m m₁ ∧ Ops I m₁ h ops m₂ h' ∧ Scribble I h' bound m₂ m'


/-- The geometric limit of a call in's return slot while the environment
has control: the end of the pending call's return slot, or the top of
the stack (as `X64.bound`). Unlisted changes use `envBound` and
`FreeStack`. -/
def bound (I : Image) : List Ctl → Nat
  | .ext sv _ _ :: _ => sv.rsp.toNat + 8
  | _ => I.base.top

/-- The capacity of the argument window, the bytes above a call out's
return slot that the environment may change, unlisted, while the call
is pending (up to `envBound`, which also stops at the top of the stack): the callee owns its stack
arguments (psABI §3.2.3: a conforming callee may overwrite its
stack-argument area `[rsp + 8, rsp + 8 + stackSize)`), and the target,
which has no signatures, does not know `stackSize`. So it lets the
environment change a fixed window of 128 bytes above the slot, at least
the area of every call the compiler makes (at most 16 stack arguments,
`Slice.maxCallArgs`), and the compiled code keeps nothing there across a
call out (docs/design/ABI-MATCH.md §4). -/
def argWindow : Nat := 128

/-- The end of the stack bytes the environment may change, unlisted,
while it has control (`Scribble`'s stack interval, outside the live
recorded allocations, `FreeStack`; private bytes are apart): the pending call out's return slot and its
argument window (`argWindow`), but never beyond the top of the stack (a
call whose return slot ends near the top, such as the exit processing
after `main` returns, `exitCtl`, has a shorter window: the bytes at and
above the top are not the stack's, and may be objects the units see); or
the top of the stack. `bound`, the end of the geometric stack window
where the environment may place a call in's return slot (not checked
against the live recorded allocations), stays at the return slot's
end. -/
def envBound (I : Image) : List Ctl → Nat
  | .ext sv _ _ :: _ => min (sv.rsp.toNat + 8 + argWindow) I.base.top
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


/-- **The return address `ra` of a call in** (a fact of the machine and
the link alone). Either it lies in the image's foreign code and is
neither the address of a foreign function symbol (`foreignFuns`) nor
the target of a relocation in our pieces (`ourRefs`), whatever its
label's kind; or it lies outside every piece of the image, in the
environment's code (`EnvCode`: a shared library's, lane D). Other
foreign labels may be return addresses: the driver's freestanding
startup puts `__vcc_env_ret` at the return address of `call main`, and
no piece of ours refers to it.

The exclusions settle the one overlap of the boundary: control reaching
an address that is both the innermost call in's `ra` and a function our
code calls could be a return to the environment (`retOut`) or a call
(`callOut`). Real return addresses follow a `call` instruction in the
environment's code; one equal to a function's entry needs the call to be
the last instruction before that function, which a compiler emits only
for a call that does not return. So the environment's return addresses
are taken outside the functions our code may reach by a relocation, and
outside every foreign function symbol (an assumption about the
environment, docs/TARGET-SEMANTICS.md, *Known gaps*), rather than giving
either step priority. A callee in foreign `.text` whose link symbol is
not marked as a function is still excluded, as our call to it is a
relocation to its label. The bytes of a foreign piece that is not code
are no return address. -/
def ForeignRet (I : Image) (ra : BitVec 64) : Prop :=
  (InRanges I.foreignCode ra.toNat ∧ ra.toNat ∉ I.foreignFuns ∧ ra.toNat ∉ I.ourRefs) ∨
    (EnvCode I ra.toNat ∧ ¬ InRanges I.pieces ra.toNat)

/-- `pc` is the return address of the innermost call in. -/
def InnerRet (ctl : List Ctl) (pc : Int64) : Prop :=
  ∃ sv ra ctl', ctl = .env sv ra :: ctl' ∧ pc.toBitVec = ra

/-- `pc` is in our code. -/
def OurCode (I : Image) (pc : Int64) : Prop := InRanges I.ourText pc.toBitVec.toNat

/-! ## The data accesses of an instruction -/

/-- The instruction at `pc` is an `xchg` with a memory operand (the tag
of `X64Event.mem`, `Abi.AccsMatch.xchg`). -/
def xchgAt (I : X64.Image) (pc : Int64) : Bool :=
  (I.exe.directivesAtAddress pc).any fun d => match d.directive with
    | .instr (.regular _ _ (.xchg (.mem _) _) _) => true
    | _ => false

/-- The label of a step of the instruction at `s.pc` whose granted data
accesses are `accs` (`OutA`), with `m'` the memory after it if it ended
in a successor state: none if it makes no access, else its accesses in
order with their bytes (`Abi.liftAccesses`). -/
def memLabel (I : Image) (s : MachineState) (m' : Option DataMem) : List DataAccess → Option X64Event
  | [] => none
  | accs => some (.mem (xchgAt I.base s.pc) (liftAccesses s.data.dmem m' accs))

/-! ## Steps -/

inductive Step (I : Image) : OState → Option X64Event → OState → Prop
  /-- One instruction of our code (as `X64.Step.exec`), with the label of
  its data accesses (`memLabel`). -/
  | exec {s ctl h s' accs} : OurCode I s.pc → ¬ InnerRet ctl s.pc → Fetch I.base s.pc →
      OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') accs →
      Step I (.run s ctl h) (memLabel I s (some s'.data.dmem) accs) (.run s' ctl h)
  /-- Stack exhaustion witnessed by a stack access (as `X64.Step.guard`),
  after the accesses granted before it. The guard is fixed: Linux's main
  stack instead grows into the pages below its mapping, so a real
  execution is this semantics' only up to its first access below the
  initial mapping, where this step ends it (docs/C-SEMANTICS.md,
  *Restrictions*, 11; PR 21's eighth review). -/
  | guard {s ctl h f accs} : OurCode I s.pc → ¬ InnerRet ctl s.pc → Fetch I.base s.pc →
      OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) accs →
      GuardFault I.base s.data.dmem f → StackFaultAt I.base s.pc s.data.regs f →
      Step I (.run s ctl h) (memLabel I s none accs) .fault
  /-- An invalid opcode (`#UD`, Kraken's `invalid_opcode`, which only
  `ud2` raises): the process traps (`SIGILL`). -/
  | trap {s ctl h accs} : OurCode I s.pc → ¬ InnerRet ctl s.pc → Fetch I.base s.pc →
      OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault .invalidOpcode) accs →
      Step I (.run s ctl h) (memLabel I s none accs) .trap
  /-- Any other hardware fault is recorded in `failHw` (as `X64.Step.hwFault`). -/
  | hwFault {s ctl h f accs} : OurCode I s.pc → ¬ InnerRet ctl s.pc → Fetch I.base s.pc →
      OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) accs →
      ¬ (GuardFault I.base s.data.dmem f ∧ StackFaultAt I.base s.pc s.data.regs f) → f ≠ .invalidOpcode →
      Step I (.run s ctl h) (memLabel I s none accs) (.failHw s f)
  /-- An instruction Kraken does not model (as `X64.Step.unimpl`). -/
  | unimpl {s ctl h msg accs} : OurCode I s.pc → ¬ InnerRet ctl s.pc → Fetch I.base s.pc →
      OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.unimplemented msg) accs →
      Step I (.run s ctl h) (memLabel I s none accs) (.unsupported s msg)
  /-- **A call out**: control at `pc` outside our code, and not at the
  innermost call in's return address, with the return address `ra` the
  call pushed in the return slot at `rsp`, which lies in the stack. The
  event carries `pc`, the machine data and the end of the stack; whether
  it is a call of the source's, its arguments where the psABI puts them,
  the stack aligned and the direction flag clear, is
  `Abi.AbiMatch`'s. -/
  | callOut {s ctl h ra} : ¬ OurCode I s.pc → ¬ InnerRet ctl s.pc →
      load64 s.data.dmem s.data.regs.rsp.toNat = some ra →
      I.base.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat + 8 ≤ I.base.top →
      Step I (.run s ctl h) (some (.callOut s.pc.toBitVec.toNat s.data I.base.top))
        (.wait s (.ext (Saved.of s.data.regs) ra (.at s.pc) :: ctl) h)
  /-- The innermost pending call out returns, with machine data `d'`,
  after the environment's memory operations, to the return address saved
  at the call, with the callee-saved registers preserved, `rsp` just
  above the return slot and the direction flag clear (as
  `X64.Step.extRet`). The `%xmm` registers, all caller-saved (psABI
  §3.2.1), and every other register not in `Saved` hold anything. The
  environment may have changed the free stack and the call's argument
  window (`envBound`) outside the live recorded allocations
  (`FreeStack`). -/
  | extRet {s sv ra dest ctl h ops m' h' d'} :
      EnvMem I (envBound I (.ext sv ra dest :: ctl)) s.data.dmem h ops m' h' →
      d'.dmem = m' → sv.Holds { d'.regs with rsp := sv.rsp } → d'.regs.rsp = sv.rsp + 8 → d'.df = false →
      Step I (.wait s (.ext sv ra dest :: ctl) h) (some (.extRet d' ops))
        (.run ⟨d', Int64.ofBitVec ra⟩ ctl h')
  /-- **A call in**: the environment transfers to the address `pc` of our
  code, after its memory operations, with a stack pointer of its choice
  whose return slot lies in `[stackLo, bound I ctl)` (the geometric
  interval, not `FreeStack`), with
  `rsp + 8` a multiple of 16, and holds a return address `ra` that
  `ForeignRet` admits, the direction flag clear and any values in the
  other registers, the `%xmm` ones included. These are the environment's
  contract on how it calls us. Whether `pc` is a function the environment
  may call, and its arguments, is the C semantics' (`C.CallInTarget`)
  and `Abi.AbiMatch`'s. -/
  | callIn {s ctl h pc ops m' h' d' ra} : OurCode I pc →
      EnvMem I (envBound I ctl) s.data.dmem h ops m' h' →
      (d'.regs.rsp.toNat + 8) % 16 = 0 → I.base.stackLo ≤ d'.regs.rsp.toNat →
      d'.regs.rsp.toNat + 8 ≤ bound I ctl →
      ForeignRet I ra → load64 m' d'.regs.rsp.toNat = some ra →
      d'.dmem = m' → d'.df = false →
      Step I (.wait s ctl h) (some (.callIn pc.toBitVec.toNat d' I.base.stackLo (bound I ctl) ops))
        (.run ⟨d', pc⟩ (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } ra :: ctl) h')
  /-- Our code returns to the environment: control reaches the return
  address of the innermost call in, with the callee-saved registers and
  `rsp` as the environment left them and the direction flag clear. The
  event carries the machine data, whose registers hold the result. -/
  | retOut {s sv ra ctl h} : s.pc.toBitVec = ra → sv.Holds s.data.regs → s.data.df = false →
      Step I (.run s (.env sv ra :: ctl) h) (some (.retOut s.data)) (.wait s ctl h)
  /-- The environment ends the process with `exit(status)`, after its
  memory operations and output. -/
  | exit {s ctl h st ops m' h'} : EnvMem I (envBound I ctl) s.data.dmem h ops m' h' →
      Step I (.wait s ctl h) (some (.exit st ops)) .halted
  /-- The environment ends the process abnormally (`abort`), after its
  memory operations and output. -/
  | abort {s ctl h ops m' h'} : EnvMem I (envBound I ctl) s.data.dmem h ops m' h' →
      Step I (.wait s ctl h) (some (.abort ops)) .halted
  /-- During an external call, the environment makes memory operations
  and observable I/O and keeps control: the call stays pending, and the
  memory is as they leave it (with the free stack and the call's argument
  window changed as `envBound` and `FreeStack` allow). -/
  | envStep {s sv ra dest ctl h ops m' h'} : EnvMem I (envBound I (.ext sv ra dest :: ctl)) s.data.dmem h ops m' h' →
      Step I (.wait s (.ext sv ra dest :: ctl) h) (some (.envStep ops))
        (.wait { s with data := { s.data with dmem := m' } } (.ext sv ra dest :: ctl) h')
  /-- During an external call, the environment computes without
  interacting. -/
  | envIdle {s sv ra dest ctl h} :
      Step I (.wait s (.ext sv ra dest :: ctl) h) none (.wait s (.ext sv ra dest :: ctl) h)

/-- **The open target semantics.** Final: the environment has control
with nothing pending, or the process has ended. The permitted fault is
stack exhaustion; a `ud2` traps (`Sem.Beh.trap`). With nothing pending the environment's only steps are
a call in, `exit` and `abort`, whose operations carry what it did since
the last return: its activity at the top level otherwise is in no
trace (PR 21's seventh review; docs/C-SEMANTICS.md, *Restrictions*,
10). -/
def lts (I : Image) : LTS OState X64Event where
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
loader assumption of the open process): no foreign function symbol lies
in our code (`extOutside`); the functions our units call are at distinct
addresses (`extInj`); the foreign code lies inside the code range
(`foreignInCode`), so a return address of the environment in the image
is outside the guard, the stack and the data; and the guard is at least
`guardMin` bytes (`guard`). -/
structure Boundary (I : Image) : Prop where
  extOutside : ∀ a ∈ I.foreignFuns, ¬ InRanges I.ourText a
  /-- Two functions our units call are at different addresses. Foreign
  aliases at one address that no unit names are allowed. -/
  extInj : ∀ g ∈ I.extNames, ∀ g' ∈ I.extNames, ∀ pc, I.base.addr g = some pc → I.base.addr g' = some pc → g = g'
  foreignInCode : ∀ r ∈ I.foreignCode, I.base.codeLo ≤ r.1 ∧ r.2 ≤ I.base.codeHi
  /-- The guard below the stack is at least `guardMin` bytes, so that a
  function's stack probe (the prologue's, every `guardMin` bytes of its
  frame) cannot step over it (the spike's `hguard`). -/
  guard : I.base.guardLo + guardMin ≤ I.base.stackLo

/-- Every object symbol of the symbol table that has the label of an
object our units declare and no unit defines (`F.objs`) is at least as
large as each of its declarations (`objsFit`). The check asks for no
such symbol: a label with none, or with only a symbol marked as a
function, passes it; that the label resolves to an address, aligned to
the declarations' alignment, with the declared extent inside a foreign
piece that is not `.text`, and has an object symbol, is `declsFit`'s
(a). The C semantics gives such an object a block
of the declared size (`C.InitBlock.objEnv`), whose bytes the environment
does not change unlisted; a foreign definition smaller than the
declaration would leave bytes the units may access but the environment
owns (C11 6.2.7p2: the declarations of one object must have compatible
types, so such a program is undefined). Decidable, so a link check can
establish it. -/
def objsFit (L : Link.Linked) (F : Iface) : Bool :=
  F.objs.all fun (l, n, _) => L.symbols.all fun d => d.name != l || d.func || decide (n ≤ d.size)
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
* (c) every foreign function the interface lists (`F.extNames`: every
  function our units declare with external linkage, no unit defines and
  some unit uses, whatever its type) and every external (`L.externs`:
  every foreign function the units may call; every foreign function our
  units refer to is one, since `link` fails with `LinkError.noArity`
  otherwise) has an address `a` inside a foreign `.text` piece (`a`
  before the piece's end) whose labels include it, and its symbol is
  marked as a function (`SymDef.func`): so `a` is a foreign function
  symbol's (`Image.foreignFuns`), which `ForeignRet` excludes as a
  return address. A call in's return address could otherwise be the
  start of a function our units call, when a `noreturn` call ends the
  function before it, and our call there would be a return out. A unit
  that declares `f` a function while the foreign side defines `f` as an
  object in `.data` is so rejected: a jump there would be a call out
  that `Abi.AbiMatch` matches to `f` by its address alone. An external
  of a link always has an address (the label of its foreign definition,
  `LinkError.defNotLabel`), so the address asked binds `F.extNames`: a
  function our units use but only dead code names (`C.usedSyms` is
  syntactic) has one too. The image check's contract rule already
  refuses an image without one (every such function gets a contract,
  `CUnit.foreignOf`, which a foreign definition must meet), so this
  missing-address strengthening makes the driver accept no fewer images.
  (The image check's object-kind rule is a refusal of its own: a
  contract does not make a foreign `STT_OBJECT` a function.)
* (d) every entry of `F.objAligns` has an address that is a multiple of
  its alignment `al > 0`. An entry comes from a unit's merged
  declaration of a symbol (its `GlobalVar`, which the frontend merges
  over the unit's declarations: two non-defining declarations of `a` in
  one unit, of type `int[]` and then `int[4]`, are one sized entry) whose type has no size there (`C.objSize` is
  `none`, the rule: for example an array of unknown length, or an object
  of a structure or union type incomplete in that unit, C17 6.2.5p22, or
  a complete type the model gives no size, such as an enumerated type,
  which `scalarSize` does not cover), for a symbol no unit
  defines and some unit uses; that unit's declaration need not be used,
  and another unit's sized declaration may put the symbol in `F.objs`
  too.
* (e) every label our pieces mention has an address (`ourMentionsOf`),
  as a link resolving every reference of the sections it keeps gives.

An image failing it is rejected, which is sound, since the theorems
assume it. The check is the loader model's restriction, on symbol kinds,
sizes and addresses rather than C types, so a failure is not by itself
undefined C. Some failures are (a definition of the other kind, or
incompatible with a declaration, C17 6.2.7p2: all declarations of an
object or function shall have compatible types; declarations of an
object in different units with inequivalent alignment specifiers, C17
6.7.5p8), but the section rules, an object in a foreign piece that is
not `.text`, (a), and a function's label in a foreign `.text` piece,
(c), are the model's alone (C17 prescribes no ELF section), and a
misaligned address does not show which alignment specifiers the
definition was written with. Decidable, so a link check can establish
it. -/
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
  ((F.extNames ++ L.externs.map (·.1)).all fun g =>
    match addrNat L g with
    | some a =>
      L.pieces.any (fun p => p.foreign && p.kind == .text && p.labels.contains g && decide (p.base ≤ a) &&
        decide (a < p.hi)) &&
      L.symbols.any fun d => d.name == g && d.func
    | none => false) &&
  (F.objAligns.all fun (l, al, _) => decide (0 < al) &&
    match addrNat L l with
    | some a => decide (a % al = 0)
    | none => false) &&
  (ourMentionsOf L).all fun l => (addrNat L l).isSome

/-- **Every volatile object of no C size has the extent of a foreign
object** (`volsFit`): an object of no C size (`VolExtent.elems k`:
`C.objSize` is `none` and no declaration gives it a size, for example an
array of unknown length that no declaration completes; `k` is the
element's scalar size for such an array whose element has one, and `1`
otherwise, as `volsOf` records it) takes its extent from the symbol table (`volRangesOf`), and the C semantics gives it a
size the environment chooses, positive and a multiple of `k`
(`C.InitBlock.objEnv`; C17 6.2.6.1p2, 6.2.5p20, 6.7.6.2p1). Rather than
trust the symbol table, the loader assumption asks of each such object
`l`, with `n` its symbol's size (`symSize`):

* `0 < k`, `0 < n` and `n % k = 0`: a positive multiple of the
  recorded `k` (with the fallback `k = 1`, any positive size; a symbol
  of size zero would give an empty range and leave the object's bytes to
  untagged accesses);
* its symbol is an object (`SymDef.func = false`);
* if it has an address `a`, then `[a, a + n)` lies inside one foreign
  piece that is not `.text` (so it is neither our units' storage nor the
  stack, `Link.LinkLoaded.pieces`), and is disjoint from the extent of
  every other object our units declare and no unit defines: of `F.objs`
  at its declared size, and of `F.objAligns` that `F.objs` does not list
  (an array of unknown length that no declaration completes, volatile
  or not; Codex's fifth review) at its symbol's size, and of every other
  such object. Disjointness is asked only of an object of another
  label that has an address (`addrNat`). Compared with such an object
  of `F.objAligns` that `F.objs` does not list, the check fails when
  that object's symbol's size is zero, or not a multiple of the `k` its
  entry records (the element's scalar size for an array of unknown
  length whose element has one, `1` otherwise, as `objAlignsOf` records
  it): the
  symbol table does not give its extent, which `C.InitBlock.objEnv`
  makes positive and, for a scalar element, a multiple of its size
  (Codex's sixth and seventh reviews). Unlike the first item, which every `VolExtent.elems` entry
  must meet directly, this asks nothing of an object of `F.objAligns`
  that no volatile object at an address is compared with (a symbol of
  size zero passes when the interface has no volatile object).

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
the foreign objects (`objsFit`), the link checks of `declsFit` (the
placement of the foreign definitions of the units' sized object
declarations and of their functions, and, for a declaration with no
size, only that its address is a multiple of its alignment, with the
addresses of the labels our pieces mention), and the extents of
the volatile objects (`volsFit`). -/
structure LinkLoaded (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (s₀ : MachineState)
    (prof : Link.Profile := .exe) : Prop where
  link : Link.LinkLoaded L st s₀ prof
  boundary : Boundary (image L st F)
  objsFit : Open.objsFit L F = true
  declsFit : Open.declsFit L F = true
  volsFit : Open.volsFit L F = true

/-- **The loaded image's footprint**: the addresses the loaded linked
program occupies, from the link and the loader alone. For an
executable, the stack with the 16 bytes below it (`[stackLo - 16,
top)`: a modelled margin below the units' stack, which, under the
statements' premise, the environment may not allocate over at any point
of the execution); for a shared object (`Link.Linked.profile`), of the
stack term only the margin (`[stackLo - 16, stackLo)`; the other terms,
symbol extents among them, count wherever they lie): it
runs on its caller's stack, whose objects the caller may announce. That
leaves its frames to the block semantics. When no call into it is in
progress, it has no live frame. While a call into it runs, or waits on a call out, the
frames it holds (`C.ActiveCall.Holds`: `[lo, top)` while it runs,
`[sp, top)` from a pending call out's witness `sp` while it waits; the
argument window below `sp` is the environment's while it waits and
holds no live data of ours across the call, `Abi.outWitness`) lie in the environment's area
(`C.EnvSpec.area`): an announcement over them that the response's
operations reach is a bad operation (`C.Mem.EnvBadOps.allocBad`), and a
response of an admissible shape carrying it is `envBad`
(`C.EnvViolation`, `C.CallInShape` in the memory before the
operations, `C.RetShape`; an inline assembly block's reply, by
`C.AsmViolation`). A response of an
admissible shape (a call in's, in the memory after the operations)
whose operations have an outcome and that leaves a
live announcement meeting a call in's `[lo, top)` (`C.Mem.EnvMeets`),
or, at a return from a call out, `[lo, sp)` of the innermost call in
progress when that call waits on the call out, from its `lo` to the
call out's witness `sp` (`C.RetBreach`, which reads no older call), is
`envBad` too. An
executable's footprint keeps its whole stack, as before: its stack is
the process's own from startup, and the planned closed corollary calls
`main` silently (`CStep.boot`), a call no held range records. Then the
`.text` hull (`Image.codeLo`,
`codeHi`: from the first linked `.text` piece to the end of the last,
so every `.text` piece, ours and foreign, whether or not our units call
its functions, and any gap between them), our
pieces of every kind (`.text`, `.rodata`, `.data`, `.bss`) and the extent
of every object symbol the symbol table keeps (`objRanges`, the
symbol's address and size: the declared extent of a sized foreign
object our units declare and use lies there, by `declsFit`, which gives
it an object symbol at its address, together with `objsFit`, which makes
that symbol at least the declared size; a declaration with no size
reserves only what its symbol, if any, has; and a foreign object no unit
declares and uses whose symbol the link keeps lies there too, which contributes no extent to
`Image.visible` under its own name, so the environment may change its
bytes unlisted where `Private` holds of them, but not allocate over it; a symbol
of size 0 reserves no byte, and an object with no symbol in the linked
table none). The statements take an environment
that never allocates here (`C.EnvSpec.imageArea` covers the footprint,
docs/C-SEMANTICS.md, *The environment*). So when a foreign function
returns the address of such a global, the outcome depends on the
response and the contract. A response that announces a span meeting its reserved extent
(`EnvOp.alloc`) can be a target step (`Step.extRet`). In the source, for
a return of admissible shape whose operations before the allocation are
permitted, the allocation meets the image's area, so it is a bad
operation (`C.Mem.EnvBadOps.allocBad`, the source contract's `imageArea`
check), and the guarantee ends at that return (`envBad`). A response
without an announcement can itself violate a contract that requires the
announcement, and is then `envBad` at the return when it has an
admissible shape and its entire operation list is permitted
(`ForeignStaticTests.unannounced_envBad`, with no operations; a return
with a read reporting the wrong value of a determinate shared byte
before any violation has no source step, while one whose operations
fail only to place a pointer fragment is undefined, `Step.envPlaceUB`,
`Mem.EnvPlaceFail`), and a return can be
`envBad` for other reasons (its operations' verdict, `EnvBadOps`, or a
held range it breaches, `RetBreach`). A return that takes `C.Step.extRet`
decodes the returned pointer in the memory after its operations, by the
candidate rule (`C.OfAbi.ptr`, `C.Mem.Cand`), which can give a block
other than the global's; when it finds none, the pointer loses the
original's provenance, and the guarantee ends where a later use needs
it (PR 21's seventh review;
docs/C-SEMANTICS.md, *Restrictions*, 8 (d)). -/
def footprint (L : Link.Linked) (st : Link.Linked.Stack) (_F : Iface) (x : Nat) : Prop :=
  (st.stackLo - 16 ≤ x ∧ x < (if L.profile = .lib then st.stackLo else st.top)) ∨ ((L.hull .text).1 ≤ x ∧ x < (L.hull .text).2) ∨
    InRanges (ourRanges L ++ objRanges L fun _ => true) x

/-! ## The interface of linked C units -/

/-- The label of a symbol of internal linkage `name` of the unit tagged
`tag` (docs/design/LINKING.md: local names are qualified per unit, so that
the labels of a link are distinct). A C identifier has no `.`, so the
label is no external symbol's. -/
def localLabel (tag name : String) : Label := tag ++ "." ++ name


/-- The foreign functions linked C units call: every function declared
with external linkage that no unit defines, in a unit that refers to it
(`C.usedSyms`: as `C.unitSyms` and the lowering's declarations, an
unused declaration from a header takes no part in the program), whatever
its type. -/
def extNamesOf (S : C.Linked) : List Label :=
  S.units.flatMap fun P => P.functions.toList.filterMap fun f =>
    if f.linkage == .external && (S.funDefs ⟨none, f.symbol⟩).isEmpty && (C.usedSyms P).contains f.symbol then
      some f.symbol
    else none

/-- The objects linked C units declare with external linkage, no unit
defines and some unit uses (the environment's objects, `C.InitBlock.objEnv`:
a symbol of the linked program, `C.Linked.syms`, which has an object
declared and used by some unit, the filter of `C.unitSyms` and of the
lowering's globals: an object only declared, by every unit that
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
declarations without a size of the environment's objects: of every
declaration whose type has no size in its own unit (`C.objSize` with
that unit's composites is `none`: for example an array of unknown
length, or a structure or union type incomplete in that unit), under
the filter of `objsOf` (external linkage, no definition, a symbol some
unit uses; the declaration itself need not be used in its unit). The
element size is the scalar size of an array's element (`C.scalarSize`),
and `1` for an element of no scalar size or a type that is no array of
unknown length. An unused `_Alignas(32)` declaration `int a[];` beside a
used `int a[4];` still asks the environment's `a` to be 32-aligned
(`C.InitBlock.objEnv`), and an unused non-defining declaration of `s`
of type `struct S`, with `S` incomplete in its unit, contributes a row
when another unit uses `s`, whether or not some unit's declaration gives
`s` a size (then `objsOf` lists it too). -/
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
volatile-qualified, or an array of volatile elements; a structure's or
union's members are not looked at, though the C semantics treats an
access through a volatile member as volatile, `C.VolPart`: the slice has
no volatile member, `Slice.compositeOk`) that a unit defines, or
declares and uses (`C.usedSyms`, as the lowering keeps declarations),
whatever their storage duration (the slice refuses `_Thread_local`), at
their labels (the symbol for external linkage, `localLabel` of the
unit's tag otherwise),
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
  { extNames := extNamesOf S, objs := objsOf S, objAligns := objAlignsOf S, vols := volsOf S tags }

/-! ## The closed program -/

/-- States of the whole program: before startup, or running (until it
ends, `.run .halted`). -/
inductive CState where
  | start (s₀ : MachineState)
  | run (t : OState)


/-- The pending call of `exit` that returning from `main` is (C11
5.1.2.2.3; `C.exitFrame`): the environment does its exit processing
(`atexit` handlers, which may call back, flushing) and ends the process;
the call never returns (`Dest.noReturn`). `sv` is as at the return of
`main`, but for its `rsp`: the stack pointer at the entry of the
synthetic call, `rsp - 8` (where a `call exit` would have pushed its
return address), as the pending frame of every call out records it
(`Step.callOut`), so the geometric limit during `exit` (`bound`: `sv.rsp + 8`)
ends at the startup code's `rsp`, and exit processing can change the
startup code's stack at and above it only in the argument window, up to
`envBound`: `min (rsp + argWindow) top`, empty when that `rsp` is the
top, as during every call out (PR 21's sixth review; the startup code's
own stack, which holds nothing of our units once `main` has returned).
The
startup code's `rsp` is at least `stackLo + 8` (`Step.callIn`), so
`rsp - 8` does not wrap. -/
def exitCtl (s : MachineState) : Ctl := .ext { Saved.of s.data.regs with rsp := s.data.regs.rsp - 8 } 0 .noReturn

/-- A pending call out that never returns in the closed program: a call
of `exit` (C17 7.22.4.4p6), at the address of the label `exit` when the
interface names it (a unit declares and uses `exit`, which C17 7.1.3p1
reserves with external linkage for the library's function; with
`Boundary.extInj` no other function our units call shares that address,
so a foreign label `exit` our units do not name, such as a component's
own `static` function, suppresses no return), or the exit processing
after `main` returns (`Dest.noReturn`). -/
def NoReturn (I : Image) : Dest → Prop
  | .noReturn => True
  | .at pc => "exit" ∈ I.extNames ∧ I.base.addr "exit" = some pc

/-- **The steps of the closed program** (the target side of
`C.closedLTS`): the startup code calls `main` once, silently, at the
address of the label `main`, with no listed memory operation (C11
5.1.2.2.1). Which `main` this boots is no premise here: a `main` label
whose function takes parameters passes `boot` too when the machine
guards hold. Asking `int main(void)` is the planned condition of the
closed corollary, which is not proved yet (C17 5.1.2.2.1p1 also allows
the `argc`/`argv` form, which needs the System V entry stack); the
freestanding driver has its own source restriction, and `Main/Compose`
proves the open theorem. Then every open step but a call
in with nothing pending, a return from a call of `exit` (7.22.4.4p6) or
from exit processing (`NoReturn`), and a return to the top level; the
return of `main` is exit processing with the status in `%eax`
(5.1.2.2.3; `X64Event.mainExit`), after which the environment has
control with that call pending (`exitCtl`). -/
inductive CStep (I : Image) : CState → Option X64Event → CState → Prop
  | boot {s₀ s sv ra h d lo top} : I.base.addr "main" = some s.pc →
      Step I (init s₀) (some (.callIn s.pc.toBitVec.toNat d lo top [])) (.run s [.env sv ra] h) →
      CStep I (.start s₀) none (.run (.run s [.env sv ra] h))
  | step {t l t'} : Step I t l t' →
      (∀ f d lo top ops s h, l = some (.callIn f d lo top ops) → t ≠ .wait s [] h) →
      (∀ d ops s sv ra dest ctl h, l = some (.extRet d ops) → NoReturn I dest →
        t ≠ .wait s (.ext sv ra dest :: ctl) h) →
      (∀ d s h, l = some (.retOut d) → t' ≠ .wait s [] h) →
      CStep I (.run t) l (.run t')
  | mainRet {t s h d} : Step I t (some (.retOut d)) (.wait s [] h) →
      CStep I (.run t) (some (.mainExit (d.regs.rax.toBitVec.setWidth 32))) (.run (.wait s [exitCtl s] h))

/-- **The whole-program target semantics.** -/
def closedLTS (I : Image) : LTS CState X64Event where
  step := CStep I
  final := fun | .run .halted => True | _ => False
  ub := fun _ => False
  fault := fun | .run .fault => True | _ => False
  trap := fun | .run .trap => True | _ => False

end VerifiedCC.Target.Open
