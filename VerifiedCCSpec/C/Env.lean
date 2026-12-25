/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value
import VerifiedCCSpec.C.Profile

/-!
# Events, the environment's operations, and external contracts

The linked units interact with an environment (PLAN.md, *Open
semantics*): it answers external calls and runs the units' `asm`
blocks, calls into the units (also as callbacks during an external call
or an `asm` block), and reads and writes the memory shared with it;
in a block's own responses it accesses what the block's permissions
allow instead, its memory operands, shared or not, included
(`Mem.AsmOps`, `Mem.AsmBadOps`). This file defines

* the trace events (`Event`), with ABI-level values;
* the environment's operations on memory (`EnvOp`), carried by its
  responses so that what it observes and changes is in the trace, and
  their effect (`EnvOps`) or contract violation (`EnvBadOps`);
* the external-contract format (`Contract`): how the allowed behaviour of
  an external function is specified, with the contracts of `asm` blocks
  (`AsmContract`) and of the top-level caller (`EnvSpec.topLevel`).

docs/C-SEMANTICS.md, *The environment* and *External contracts*.
-/

namespace VerifiedCC.C

/-- One operation of the environment, in the order it made them: on
memory, a read of the byte at `a` that saw `v`, a write of `v` to `a`,
the allocation of an object of its own, of `n` bytes at `a`, the end of
the lifetime of its object at `a`; and its observable input and output
(C11 5.1.2.3p6: the data written to files): the byte `v` written to, or
read from, the file (descriptor) `fd`. The I/O operations do not touch
the units' memory; they put what the process observably does into the
trace, where contracts constrain it (a `putchar(c)` whose response
writes a byte other than `c` to `fd` 1 breaks its contract). -/
inductive EnvOp where
  | read (a : Nat) (v : BitVec 8)
  | write (a : Nat) (v : BitVec 8)
  | alloc (a : Nat) (n : Nat)
  | free (a : Nat)
  | output (fd : Nat) (v : BitVec 8)
  | input (fd : Nat) (v : BitVec 8)
  /-- **The dynamic loader stores the byte `v` at offset `off` of the
  object `sym`** (ledger 195 T a; docs/C-SEMANTICS.md, *Linking*): a
  loader that runs before the program (musl's `ldso/dynlink.c`, outside
  the guarantee) writes objects of the units that their code reads
  (`__malloc_replaced = 1`, dynlink.c:2055, when lookup binds a
  replacement `malloc`). The object is named by its external symbol, not
  by an address: the operation needs no earlier reveal of the address,
  and leaves the block's address, exposure and sharing as they were
  (`Mem.EnvOps.loaderWrite`). Only a listed object, and only before the
  handoff (`Block.loaderData`, `Mem.handedOff`). -/
  | loaderWrite (sym : String) (off : Nat) (v : BitVec 8)
  /-- **The handoff** (ledger 195 T a): a marker in the environment's
  operations, which by the loader premise (docs/TRUST.md, *The dynamic
  loader*) the dynamic loader performs once, before it transfers control
  to the executable's entry. Permitted only in a link that lists loader
  data objects (`Mem.loaderOn`, `Linked.loaderObjs`), and only once; no
  loader write follows it (`Mem.handedOff`, `Mem.EnvOps.handoff`). One in
  a link with no list, and a second one, break the environment's
  contract (`Mem.EnvBadOps.handoffBad`). -/
  | handoff
  -- Thread-local storage (docs/C-SEMANTICS.md, *Thread-local storage*).
  /-- The environment starts a thread of execution (C11 5.1.2.4p1):
  `thrd_create` or `pthread_create` succeeding, or a thread of a foreign
  component's own. The semantics has one thread, the main one, so the
  environment may not do this: it is a contract violation
  (`EnvBadOps.threadStart`), refused until the concurrency milestone
  gives threads their own instances of the thread-local objects
  (`C.TlsInstance`). -/
  | threadStart
  /-- The environment ends the main thread while the process goes on:
  `thrd_exit` or `pthread_exit` called on the only thread, after which
  the process terminates as if by `exit` (C17 7.26.5.5p5), with the
  main thread's instances of the thread-local objects already dead
  (6.2.4p4) while the `atexit` handlers run. The semantics, whose main
  thread ends only with the process, does not model this: it is a
  contract violation (`EnvBadOps.threadExit`). -/
  | threadExit
  deriving DecidableEq, Repr

/-- **A snapshot of memory at a return to the environment** (#36's
snapshot part, decision 61:a): for each address, a byte or `none`. On
the target it is the machine's data memory at the return (`X64.byte`,
`none` for an unmapped address). In the C semantics only the bytes of
live objects shared with the environment are constrained
(`Mem.SnapOK`): each is mapped, to its integer value where that is
defined. Elsewhere a source snapshot may hold any byte or `none`, so
`none` there is no evidence that the address is unmapped. -/
abbrev Snapshot := Nat → Option (BitVec 8)

/-- Trace events. A `none` result of a successful return (`extRet` of a
pending call, `retOut`) is that of a `void` function. -/
inductive Event where
  /-- A unit calls the external function `f`, with the layout witness
  `sp`: the end of the call's argument window, the address up to which
  the environment may change the stack unlisted while the call is the
  innermost pending one
  (on x86-64, `rsp + 8 + Open.argWindow` at the call, cut at the top of
  the stack as `Open.envBound` is: `Abi.outWitness`). The source does
  not know it: its call steps admit any `sp` (`CallStep.external`), and
  the ABI relation fixes it to the machine's call out's (`Abi.AbiMatch`).
  Against the closed machine's `X64Event.mainExit` (the return from
  `main`, `Open.CStep.mainRet`), which carries no stack pointer, the relation leaves
  it free. Contracts never see it (`Event.erase`). -/
  | extCall (f : String) (args : List AbiVal) (sp : Nat)
  /-- The pending external call at the head of the waiting stack
  returns, after the environment's operations `ops` (with an `asm` block
  at the head, an `extRet` is no return: see `EnvViolation`). -/
  | extRet (v : Option AbiVal) (ops : List EnvOp)
  /-- The environment calls the units' function at address `fa` (the
  ABI calls an address: a function exported or whose address escaped,
  `CallInTarget`; two units' static functions of one name are different
  addresses), after `ops`, with the layout witness `lo` and `top`: the
  low end of the stack the call runs on (on x86-64, the modelled stack's
  `stackLo`), and the call's stack top, the caller's `%rsp` before the
  call (the callee's `rsp + 8` at its entry: `Abi.inWitness`). The
  environment chooses them: the source's call-in steps admit any `lo`
  and `top` that no live announcement meets (`Step.callIn`), and the ABI
  relation fixes them to the machine's (`Abi.AbiMatch`). `[lo, top)` is the range the call's
  frames may use (docs/design/CODE-MODELS.md, section 10, *The caller's
  objects on the same stack*; #645 PR C2): no live announcement may meet
  it after the operations (`Mem.EnvMeets`, `EnvViolation`), and while
  the call is in progress the environment may announce nothing in the
  part of it the call holds (`activeCalls`, `EnvSpec.area`). For an
  executable the linked footprint has the whole modelled stack
  (`Open.footprint`), which the linked environment's `EnvSpec.imageArea`
  covers, so a caller may announce no stack byte (an `EnvOp.alloc` there
  is refused, `EnvOps.alloc`); a shared object's footprint keeps, of the
  stack, only the 16 bytes below it (its other terms still count, and
  its `EnvSpec.imageArea` may reserve more),
  and these rules keep the caller's announcements off the parts of the
  frames our calls in progress hold. Contracts never see the witness (`Event.erase`). -/
  | callIn (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
  /-- A function the environment called returns, with the memory `mem`
  at the return (`Mem.SnapOK`: every byte of a live object shared with
  the environment is mapped in `mem`, and is the object's byte where
  that is defined). -/
  | retOut (v : Option AbiVal) (mem : Snapshot)
  /-- The process terminates with status `status`, after the operations
  `ops`, as the contract of the head of the waiting stack (an external
  call or an `asm` block, which also limits `ops` to input and output,
  `asmRespOK`) or, with nothing pending, the top-level caller's allows
  (`Step.exit`, `ContractOK`). One case is the environment ending an
  `exit` call (C11 7.22.4.4), including the one that returning from the
  initial call of `main` is (5.1.2.2.3, `closedLTS`), after the exit
  processing its contract specifies, whose operations then include, for
  example, the output of flushing the streams (7.22.4.4p4) and the reads
  of the buffers it flushes. -/
  | exit (status : BitVec 32) (ops : List EnvOp)
  /-- The process terminates abnormally, after `ops`, as the contract of
  the head of the waiting stack (an external call or an `asm` block,
  which also limits `ops` to input and output, `asmRespOK`) or, with
  nothing pending, the top-level caller's allows (`Step.abort`,
  `ContractOK`). One case is the environment ending an `abort` call
  (C11 7.22.4.1), where whether streams are flushed is
  implementation-defined (7.22.4.1p2: the contract says). -/
  | abort (ops : List EnvOp)
  /-- During the pending external call at the head of the waiting stack,
  the environment makes the operations `ops` and keeps control: the call
  is still pending (with an `asm` block at the head, an `envStep` is no
  step of a call: see `EnvViolation`; a block's are `asmStep`). So
  a function that writes a byte and then computes for ever has the
  byte in its trace (`Step.envStep`, then `Step.envIdle`). -/
  | envStep (ops : List EnvOp)
  /-- A volatile access by the units (C11 5.1.2.3p6, 6.7.3p7): a read
  (`write` false) or a write of the object at address `addr`, with the
  value read or written as an ABI value, whose width is the access's
  (`VolAbi`: a pointer is its address, not exposed by the event;
  `Step.vol`, `Step.initVol`, `Step.initZeroVol`). A read sees the
  object's bytes in the modelled memory: changes outside the modelled
  steps (6.7.3p7) are outside the model (docs/PROFILE.md, *Volatile*). -/
  | vol (write : Bool) (addr : Nat) (v : AbiVal)
  /-- A volatile atomic read-modify-write by the units (C17 7.17.7.3,
  5.1.2.3p6): one indivisible access to the object at address `addr`,
  which reads `old` and writes `new`, as ABI values (`VolAbi`). It is one
  event, not a read and a write, since no other access can come between
  the two (`Step.atomicVol`: `AtomicVolStep.exchange`, for the
  exchanges through a volatile lvalue the C semantics supports in value
  form, and `HitEv`, for an exchange, read-modify-write or
  compare-exchange through a non-volatile lvalue that hits a volatile
  bit, a failed compare-exchange's with the value read as both). For comparison,
  GCC emits an inline exchange of a type such as `_Atomic int` as one
  locked `xchg`, and calls `__atomic_exchange_16` for a 16-byte type and
  the generic `__atomic_exchange` for a wider one. The target relation
  matches it to one instruction's read and then write of one span
  (`Target.Abi.AccsMatch.rmw`); the intake refuses every atomic operation. -/
  | volRMW (addr : Nat) (old new : AbiVal)
  -- GNU inline assembly (docs/C-SEMANTICS.md, *Inline assembly*): an
  -- `asm` statement is foreign code, an interaction with the environment.
  /-- An `asm` statement of the units starts (GCC manual, *Extended
  Asm*), with its operands evaluated: `info` identifies the block (its
  template, constraints, clobbers and position, `AsmInfo`), and `ins`
  holds what the block receives for each written operand, outputs then
  inputs, one slot each (`AsmArgs`; GCC's implicit input for a `+`
  output, numbered after the written operands, has no slot: its value is
  in the output's): the current value of a read-write (`+`)
  register output and the value of a register or immediate input, as ABI
  values (`ToAbi`: a pointer is its address, and exposes its block); the
  address of a memory operand (which exposes its object); `none` for a
  write-only (`=`) register output. The environment then has control,
  until the block ends (`asmRet`), calls back into the units (`callIn`,
  from a block with `asmMemory`; the block stays pending, and the
  callee's `retOut` gives control back to the environment during it),
  terminates the process, traps (`Step.asmTrap`), or diverges. -/
  | asm (info : LeanCFrontend.Ast.AsmInfo) (ins : List (Option AbiVal))
  /-- The innermost pending `asm` block ends, after its operations `ops`
  (on the memory its contract lets it access: `Mem.AsmOps`), with the
  values `outs` of its register outputs, in order, as ABI values, and
  the label it continues at: `none` to fall through to the next
  statement, `some i` for the `i`-th label of an `asm goto` (which the
  pinned frontend rejects: no block has labels yet, so `some i` is a
  contract violation, `AsmViolation`). -/
  | asmRet (outs : List AbiVal) (ops : List EnvOp) (label : Option Nat)
  /-- During the innermost pending `asm` block, the environment makes the
  operations `ops` and keeps control: the block has not ended (a system
  call that writes a byte, then a loop that never ends). The analogue of
  `envStep` for an `asm` block, whose operations are checked against the
  block's memory permissions (`Mem.AsmOps`), not the external calls'. -/
  | asmStep (ops : List EnvOp)
  /-- **The environment calls, at address `fa`, a definition outside the
  ABI relation's domain** (decision 50, docs/design/ABI-MATCH.md,
  section 4), after `ops`: a definition the environment may call
  (`CallInTarget`) that is not `DefCovered` (an aggregate parameter, an
  aggregate result other than one returned in memory, `retInMem`, a
  `long double`, a `va_list` parameter, ...). It carries no
  arguments: the semantics does not read them, as the call is the
  environment's violation at once (`EnvViolation`), and the theorems give
  such a call no guarantee. A call in to a covered definition is a
  `callIn`, never this event. -/
  | callInUncovered (fa : Nat) (ops : List EnvOp)
  /-- **An access the compiled code must not make** (decision 50,
  docs/design/ABI-MATCH.md, section 4): the source side of a target
  access matched by no source event that touches a static volatile
  range (`Abi.AccsMatch.forbidden`). No C step on a trace from startup
  makes this event (`openLTS_abiEvents`; for one step, from a state
  whose pending events are the units', `State.EmitsOK`,
  `Step.abiEvents`), so no execution of the source from its initial
  states has it in its trace: it only lets a target
  event with such an access chop into a block of source events that ends
  there, keeping the prefix of matched accesses before it. -/
  | forbidden

/-- **An event as the contracts see it**: its layout witness erased
(`extCall`'s `sp` and `callIn`'s `lo` and `top` set to `0`), every other event
kept. The witness is the stack layout of the calls between the units
and the environment (docs/design/CODE-MODELS.md, section 10, *The
caller's objects on the same stack*): the C semantics does not know it,
so no contract (`Contract.pre`, `Contract.allowed`, `Contract.diverge`,
the `AsmContract`'s clauses and `EnvSpec.topLevel`) may depend on it.
Every rule that consults a contract gives it the erased trace, history
and response (`ContractOK`), so a contract's answer is the same for two
witnesses with the same source-visible events. The refinement still
compares the witness against the machine's call outs and calls in
(`Abi.AbiMatch`; a `mainExit` leaves it free). -/
@[simp] def Event.erase : Event → Event
  | .extCall f args _ => .extCall f args 0
  | .callIn fa args ops _ _ => .callIn fa args ops 0 0
  | .extRet v ops => .extRet v ops
  | .retOut v mem => .retOut v mem
  | .exit status ops => .exit status ops
  | .abort ops => .abort ops
  | .envStep ops => .envStep ops
  | .vol write addr v => .vol write addr v
  | .volRMW addr old new => .volRMW addr old new
  | .asm info ins => .asm info ins
  | .asmRet outs ops label => .asmRet outs ops label
  | .asmStep ops => .asmStep ops
  | .callInUncovered fa ops => .callInUncovered fa ops
  | .forbidden => .forbidden

/-- A trace with its layout witnesses erased (`Event.erase`). The
contracts receive the history erased and projected (`Mem.histView`):
`Event.eraseLog (m.histView log)`, `ContractOK`. -/
def Event.eraseLog (log : List Event) : List Event := log.map Event.erase

@[simp] theorem Event.erase_erase (ev : Event) : ev.erase.erase = ev.erase := by
  cases ev <;> rfl

@[simp] theorem Event.eraseLog_nil : Event.eraseLog [] = [] := rfl

@[simp] theorem Event.eraseLog_append (l₁ l₂ : List Event) :
    Event.eraseLog (l₁ ++ l₂) = Event.eraseLog l₁ ++ Event.eraseLog l₂ := List.map_append ..

@[simp] theorem Event.eraseLog_cons (ev : Event) (l : List Event) :
    Event.eraseLog (ev :: l) = ev.erase :: Event.eraseLog l := rfl

/-- The block's kind as an `asm` block's contract sees it (`Mem.envView`),
which does not see its declared type: an object of a `const` declared
type (`constObj`) is read-only, as `Block.shKind` shows it to an
external contract. -/
def Block.viewKind (blk : Block) : BlockKind :=
  match blk.kind with
  | .object w => .object (w && !(match blk.ty with | .declared O => constObj O.type | _ => false))
  | k => k

namespace Mem

/-- The environment's permitted operations, for an area `A` it may not
allocate in (in the step rules, `EnvSpec.area log`: the image's fixed
area and the stack the calls in progress hold): see the constructors.
The block `EnvOps.alloc` creates has no volatile ranges, because the
event carries no type and the constructor supplies none. The block may
stand for allocated storage or for a declared object of the host's (an
`int` array, say), `const` or `volatile` ones included. The block is
writable and has no volatile bytes either way, so for a `const` or
`volatile` object the source is more defined than C17 6.7.3p7: the
original qualifiers alone make no otherwise permitted access
undefined, such as a store through a non-`const` lvalue to the `const`
object or an access through a non-volatile lvalue to the `volatile`
one; the ordinary access and sequencing rules still apply
(docs/C-SEMANTICS.md, row c17-60, and restriction 8 (a)). -/
inductive EnvOps (A : Nat → Prop) : Mem → List EnvOp → Mem → Prop
  | nil {m} : EnvOps A m [] m
  | read {m m₁ m' a v ops} : ReadOK m a v m₁ → EnvOps A m₁ ops m' → EnvOps A m (.read a v :: ops) m'
  | write {m m' a v ops b blk base} : SharedAt m a b blk base → blk.EnvWritable (a - base) →
      EnvOps A (m.update b (setBytes blk (a - base) [.int v])) ops m' → EnvOps A m (.write a v :: ops) m'
  | alloc {m m' a n ops blk} : 0 < n → (∀ i, i < n → ¬ A (a + i)) →
      (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk →
      ValidAddr (m.alloc n 1 .unknown (.object true) .envHeap false).1 m.next blk a →
      KeepsBound m ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) →
      EnvOps A ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) ops m' →
      EnvOps A m (.alloc a n :: ops) m'
  | free {m m' a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a →
      EnvOps A (m.free b blk) ops m' → EnvOps A m (.free a :: ops) m'
  | output {m m' fd v ops} : EnvOps A m ops m' → EnvOps A m (.output fd v :: ops) m'
  | input {m m' fd v ops} : EnvOps A m ops m' → EnvOps A m (.input fd v :: ops) m'
  /-- A loader write (`EnvOp.loaderWrite`): before the handoff
  (`Mem.handedOff`), an integer byte into a live block that is the
  loader's data object `s` (`Block.loaderData`), inside it and
  modifiable. Unlike `write`, the block need not be shared with the
  environment (no `SharedAt`), and the write leaves the block's address,
  exposure and sharing as they were. A pointer the loader stores is therefore
  stored as integer bytes, as every byte the environment writes is: a unit's read
  of them decodes as any integer bytes do (`Mem.IntToPtr`, the model's rule
  after TS 6010; C17 6.3.2.3p5 leaves the conversion
  implementation-defined), to a pointer into a block live and exposed at
  the read (a listed object may be from startup), or one with empty
  provenance. -/
  | loaderWrite {m m' s off v ops b blk} : m.handedOff = false → m.blocks b = some blk →
      blk.loaderData = some s → blk.alive → off < blk.size → blk.WritableBytes off 1 →
      EnvOps A (m.update b (setBytes blk off [.int v])) ops m' → EnvOps A m (.loaderWrite s off v :: ops) m'
  /-- The handoff (`EnvOp.handoff`), the first one, in a link that lists
  loader data objects (`Mem.loaderOn`): it sets the flag and changes
  nothing else. -/
  | handoff {m m' ops} : m.loaderOn = true → m.handedOff = false → EnvOps A { m with handedOff := true } ops m' →
      EnvOps A m (.handoff :: ops) m'

/-- The environment's operations break its contract: see the
constructors. -/
inductive EnvBadOps (A : Nat → Prop) : Mem → List EnvOp → Prop
  | readBad {m a v ops} : (∀ b blk base, ¬ SharedAt m a b blk base) → EnvBadOps A m (.read a v :: ops)
  | read {m m₁ a v ops} : ReadOK m a v m₁ → EnvBadOps A m₁ ops → EnvBadOps A m (.read a v :: ops)
  | writeBad {m a v ops} : (∀ b blk base, SharedAt m a b blk base → ¬ blk.EnvWritable (a - base)) →
      EnvBadOps A m (.write a v :: ops)
  | write {m a v ops b blk base} : SharedAt m a b blk base → blk.EnvWritable (a - base) →
      EnvBadOps A (m.update b (setBytes blk (a - base) [.int v])) ops → EnvBadOps A m (.write a v :: ops)
  | allocBad {m a n ops} : (n = 0 ∨ (∃ i, i < n ∧ A (a + i)) ∨
      ∀ blk, (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk →
      ¬ (ValidAddr (m.alloc n 1 .unknown (.object true) .envHeap false).1 m.next blk a ∧
        KeepsBound m ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
          { blk with addr := some a, exposed := true, shared := true }))) →
      EnvBadOps A m (.alloc a n :: ops)
  | alloc {m a n ops blk} : 0 < n → (∀ i, i < n → ¬ A (a + i)) →
      (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk →
      ValidAddr (m.alloc n 1 .unknown (.object true) .envHeap false).1 m.next blk a →
      KeepsBound m ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) →
      EnvBadOps A ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) ops →
      EnvBadOps A m (.alloc a n :: ops)
  | freeBad {m a ops} : (∀ b blk, m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr ≠ some a) →
      EnvBadOps A m (.free a :: ops)
  | free {m a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a →
      EnvBadOps A (m.free b blk) ops → EnvBadOps A m (.free a :: ops)
  | output {m fd v ops} : EnvBadOps A m ops → EnvBadOps A m (.output fd v :: ops)
  | input {m fd v ops} : EnvBadOps A m ops → EnvBadOps A m (.input fd v :: ops)
  /-- A loader write (`EnvOp.loaderWrite`) after the handoff, or to no
  live block that is the loader's data object `s` and has the byte, or
  to a byte that may not be modified (a `const` object's). -/
  | loaderWriteBad {m s off v ops} : (m.handedOff = true ∨ ∀ b blk, m.blocks b = some blk →
        blk.loaderData = some s → ¬ (blk.alive ∧ off < blk.size ∧ blk.WritableBytes off 1)) →
      EnvBadOps A m (.loaderWrite s off v :: ops)
  | loaderWrite {m s off v ops b blk} : m.handedOff = false → m.blocks b = some blk →
      blk.loaderData = some s → blk.alive → off < blk.size → blk.WritableBytes off 1 →
      EnvBadOps A (m.update b (setBytes blk off [.int v])) ops → EnvBadOps A m (.loaderWrite s off v :: ops)
  /-- A handoff (`EnvOp.handoff`) in a link that lists no loader data
  object (`Mem.loaderOn`), or a second one (`Mem.handedOff`). -/
  | handoffBad {m ops} : m.loaderOn = false ∨ m.handedOff = true → EnvBadOps A m (.handoff :: ops)
  | handoff {m ops} : m.loaderOn = true → m.handedOff = false → EnvBadOps A { m with handedOff := true } ops →
      EnvBadOps A m (.handoff :: ops)
  -- Thread-local storage (docs/C-SEMANTICS.md, *Thread-local storage*).
  /-- Starting a thread is never permitted (`EnvOp.threadStart`): the
  single-threaded semantics cannot give the new thread its instances of
  the thread-local objects, nor run the units in it. `EnvOps` has no
  rule for it. -/
  | threadStart {m ops} : EnvBadOps A m (.threadStart :: ops)
  /-- Ending the main thread before the process (`EnvOp.threadExit`) is
  never permitted either. -/
  | threadExit {m ops} : EnvBadOps A m (.threadExit :: ops)

/-- **The environment's operations fail at a read's exposure or
closure** (issue #309, R1b; docs/design/RESOURCE-FAULT.md): see the
constructors and `Step.envPlaceUB`. -/
inductive EnvPlaceFail (A : Nat → Prop) : Mem → List EnvOp → Prop
  | readExpose {m a v ops b blk base} : SharedAt m a b blk base → FragsInBlock m [blk.contents (a - base)] →
      ByteMayRead m (blk.contents (a - base)) v →
      (¬ ∃ m₁, ExposeFrags m [blk.contents (a - base)] m₁) → EnvPlaceFail A m (.read a v :: ops)
  | readClosure {m m₁ a v ops b blk base} : SharedAt m a b blk base → ExposeFrags m [blk.contents (a - base)] m₁ →
      (intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) →
      (¬ ∃ m', ExposeClosure [] m₁ m') → EnvPlaceFail A m (.read a v :: ops)
  | read {m m₁ a v ops} : ReadOK m a v m₁ → EnvPlaceFail A m₁ ops → EnvPlaceFail A m (.read a v :: ops)
  | write {m a v ops b blk base} : SharedAt m a b blk base → blk.EnvWritable (a - base) →
      EnvPlaceFail A (m.update b (setBytes blk (a - base) [.int v])) ops → EnvPlaceFail A m (.write a v :: ops)
  | alloc {m a n ops blk} : 0 < n → (∀ i, i < n → ¬ A (a + i)) →
      (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk →
      ValidAddr (m.alloc n 1 .unknown (.object true) .envHeap false).1 m.next blk a →
      KeepsBound m ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) →
      EnvPlaceFail A ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) ops →
      EnvPlaceFail A m (.alloc a n :: ops)
  | free {m a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a →
      EnvPlaceFail A (m.free b blk) ops → EnvPlaceFail A m (.free a :: ops)
  | output {m fd v ops} : EnvPlaceFail A m ops → EnvPlaceFail A m (.output fd v :: ops)
  | input {m fd v ops} : EnvPlaceFail A m ops → EnvPlaceFail A m (.input fd v :: ops)
  | loaderWrite {m s off v ops b blk} : m.handedOff = false → m.blocks b = some blk →
      blk.loaderData = some s → blk.alive → off < blk.size → blk.WritableBytes off 1 →
      EnvPlaceFail A (m.update b (setBytes blk off [.int v])) ops → EnvPlaceFail A m (.loaderWrite s off v :: ops)
  | handoff {m ops} : m.loaderOn = true → m.handedOff = false → EnvPlaceFail A { m with handedOff := true } ops →
      EnvPlaceFail A m (.handoff :: ops)

/-- **The memory as an `asm` block's contract sees it**: `m` with the record
of the execution's external calls (`Mem.extCalls`) erased. It is
the semantics' bookkeeping of the home and the calls every later
definition must match (`ExtDefAgrees`), not state of the program: no
operation of the units or of the environment reads it, and the compiled
IRs do not keep it.
The views at the last handoffs (`Mem.handoffViews`) and the per-return
masks (`Mem.retMasks`, #699) are erased too: they are the contracts'
bookkeeping, an `asm` block's contract receives no second view, and it
sees the past returns only through the projected history it is given.
So an `asm` block's contract is given this view (`AsmContract.pre`;
an external contract gets the shared view, `Mem.sharedView`), and cannot tell two
executions apart by the definitions they bound
(docs/C-SEMANTICS.md, *External contracts*). Each block's declared type
and effective-type tags (`Block.ty`, `Block.eff`) are erased too: they
are the semantics' record of the source's types, which an `asm` block
does not see, and a startup memory may pick either of two compatible
declarations' types for an environment object (`InitBlock.objEnv`), so
a contract reading them could tell equal executions apart. Whether
the declared type is `const` stays visible in the kind
(`Block.viewKind`); compatible declarations agree on it (6.7.3p10).
The mark that the environment may no longer write a returned call
out's result buffer (`Block.envNoWrite`) is erased too: during an
execution it is a premise of the environment's own write rules only
(`Block.EnvWritable`; a startup memory has it clear everywhere,
`InitMem.noEnvMark`), so two
memories that differ only in the mark give the same view (Quake Q5 PR
C2, F2): the view does not tell a returned call's buffer from the same
buffer, with the same contents, still being filled. Its contents, which
the call's return may have written, stay visible, and the projected
history the contract is also given, a separate input, does record the
call's return. -/
def envView (m : Mem) : Mem :=
  { m with extCalls := fun _ => none, handoffViews := [], retMasks := [],
           blocks := fun b => (m.blocks b).map fun blk =>
             { blk with kind := blk.viewKind, ty := .unknown, eff := fun _ => none, envNoWrite := false } }

/-- The environment's view does not depend on `extCalls`. -/
@[simp] theorem envView_extCalls (m : Mem) (d : String → Option (Nat × List ExtCall)) :
    envView { m with extCalls := d } = envView m := rfl

end Mem

/-! ### The shared view: memory as the contracts see it

The external contracts (`Contract.pre`, `Contract.allowed`) and the
top-level caller's contract (`EnvSpec.topLevel`) see memory through a
projection onto the live blocks shared with the environment
(`Mem.sharedView`; the milestone 14 plan, #236, *Memory-aware contracts*;
docs/C-SEMANTICS.md, *External contracts*). It is unlike `Mem.envView`,
which erases the ghost fields (`extCalls`, `handoffViews`, `retMasks`)
and each block's `ty` and `eff`, and still shows every private block. The
projection:

* shows no private block: a block the units have not shared, or a dead
  one, is not in it, and neither are its bytes;
* is keyed by address and has no block identifiers, so renaming blocks
  does not change it (identifiers count allocations). Removing a private
  allocation leaves it unchanged only where the shared bytes keep their
  values and definedness: a shared byte that is a fragment of a pointer
  to a private object with a revealed address has a value (`intByte`),
  which removing that object would mask;
* masks each byte that has no integer value in the source (`intByte`):
  an indeterminate byte, or a fragment of a pointer whose pointee has no
  revealed address (capturing the view is not a read: it reveals
  nothing, unlike the environment's `EnvOp.read`, `Mem.ReadOK`);
* keeps the type information of the shared `va_list` areas
  (`Mem.vaSlots`, `Mem.vaLive`), by address, which a `vprintf` contract
  needs to know the remaining arguments' types.

A precondition's arguments are given in the same form (`ArgView`): a
pointer is its address together with the shared blocks its provenance
may designate, so the precondition keeps provenance (a pointer one past
one object is not the start of the next one at the same address)
without block identifiers. The view's types (`ShKind`, `ShBlock`,
`VaSlotView`, `SharedView`) are in `VerifiedCCSpec/C/Mem.lean`, since
the memory records past views (`Mem.handoffViews`). -/

/-- A pointer as a contract sees it: its address, and the live shared
blocks its provenance may designate. The address is there for a pointer
with empty provenance (an integer converted to a pointer, the null
pointer among them) and for one into a live shared block; it is none for
a pointer into a dead or unshared block, so a pointer fragment in an
argument's bytes (in a structure's padding, which the call need not pass,
`PadStore`) does not disclose where a private object is. A pointer
argument's own block, and a fragment's that the call exposes, are shared
by the time `pre` sees them (`ExposeClosure`). There is no block for a pointer with empty
provenance (the null pointer among them) or one into a dead or unshared
block; one for a pointer into a block; two for an unresolved TS 6010
pointer whose two candidates are both live and shared (`Ptr.amb`, which
`Mem.norm` resolves where only one is alive), first the block it is one
past the end of, then the block it is the start of. -/
structure PtrView where
  addr : Option Nat
  blocks : List ShBlock
  deriving DecidableEq, Repr

/-- A byte of a value as a contract sees it (`AByte`, with each pointer
fragment's pointer as a `PtrView`). -/
inductive ByteView where
  | undef
  | int (v : BitVec 8)
  | frag (p : PtrView) (i : Nat)
  deriving DecidableEq, Repr

/-- A value as a contract sees it: `Val`, with each pointer, also each
fragment in the bytes of a partly indeterminate value or of a structure
or union, presented without block identifiers (`PtrView`). -/
inductive ArgView where
  | undef
  | int (v : Int)
  | ptr (p : PtrView)
  | mixed (bytes : List ByteView)
  | void
  | f32 (b : BitVec 32)
  | f64 (b : BitVec 64)
  | c32 (re im : BitVec 32)
  | c64 (re im : BitVec 64)
  | agg (bytes : List ByteView)
  deriving DecidableEq, Repr


/-- What the block is, as a contract sees it (`ShKind`): an object of a
`const` declared type (`constObj`, the whole object read-only, C17
6.7.3p6) is read-only to a contract, as its kind made it before the
declared type carried it; an object with some `const` part only is
writable. The kind classifies the storage; whether the environment may
write a byte is the separate premise `Block.EnvWritable` of its write
rules (`EnvOps.write`): its `WritableBytes` conjunct refuses a byte with
a bit the model classifies as `const` (`Block.ConstAt`, of the declared
type; C17 6.7.3p6, under the model's approximation for unions,
docs/C-SEMANTICS.md, *Writability*), and its `envNoWrite` conjunct a
byte of a returned call out's result buffer, which still has a writable
kind. -/
def Block.shKind (blk : Block) : ShKind :=
  match blk.viewKind with
  | .object w => .object w blk.owner
  | .function u name => .function u name

namespace Mem

/-- The block `b` as a contract sees it, if it is live, shared and
revealed. -/
def shBlock? (m : Mem) (b : BlockId) : Option ShBlock :=
  match m.blocks b with
  | some blk =>
    if blk.alive && blk.shared then
      blk.addr.map fun a => ⟨a, blk.size, blk.shKind⟩
    else none
  | none => none

/-- A pointer as a contract sees it (`PtrView`), after `Mem.norm`: its
address only through a live shared block (`shBlock?`), or with no
provenance. -/
def ptrView (m : Mem) (p : Ptr) : PtrView :=
  { addr := match m.norm p with
      | .blk b o _ => (m.shBlock? b).map (·.base + o)
      | .amb _ b₂ _ _ => (m.shBlock? b₂).map (·.base)
      | .addr a => some a.toNat,
    blocks := match m.norm p with
      | .blk b _ _ => (m.shBlock? b).toList
      | .amb b₁ b₂ _ _ => (m.shBlock? b₁).toList ++ (m.shBlock? b₂).toList
      | .addr _ => [] }

/-- A byte as a contract sees it (`ByteView`). -/
def byteView (m : Mem) : AByte → ByteView
  | .undef => .undef
  | .int v => .int v
  | .frag p i => .frag (m.ptrView p) i

/-- A value as a contract sees it (`ArgView`). -/
def argView (m : Mem) : Val → ArgView
  | .undef => .undef
  | .int v => .int v
  | .ptr p => .ptr (m.ptrView p)
  | .mixed bs => .mixed (bs.map m.byteView)
  | .void => .void
  | .f32 b => .f32 b
  | .f64 b => .f64 b
  | .c32 re im => .c32 re im
  | .c64 re im => .c64 re im
  | .agg bs => .agg (bs.map m.byteView)

/-- A byte of an argument as the precondition of an external call sees
it (`argViewAt`): as `byteView`, except that a fragment of a pointer into
a dead block whose byte resolves (`intByte`) is that integer byte, with
no provenance (part C2b of the indeterminate-read fix). -/
def byteViewRes (m : Mem) (x : AByte) : ByteView :=
  match x with
  | .frag p i => match m.norm p, intByte m (.frag p i) with
    | .blk b _ _, some v => if m.aliveB b then .frag (m.ptrView p) i else .int v
    | _, _ => .frag (m.ptrView p) i
  | x => m.byteView x

open Classical in
/-- An argument of type `t` as the precondition of an external call
sees it (`CallStep.external`, `ExtPreOK`'s first clause): as `argView`,
except that a byte of a structure or union that the argument must
preserve (one of a laid-out type, `LaidOut`, not padding, `PadAt`) is
`byteViewRes`'s. Padding keeps `byteView`'s, as `PadStore` may replace
it (C17 6.2.6.1p6), and an indeterminate byte stays `.undef`, which the
conversion may pass as any byte (C-SEMANTICS `c17-1312`, #1312; the
completions fill both, `argViewFill`). -/
noncomputable def argViewAt (T : LeanCFrontend.Target) (cs : Array LeanCFrontend.Ast.Composite) (es : Array LeanCFrontend.Ast.EnumInfo) (m : Mem)
    (t : LeanCFrontend.Ast.CType) : Val → ArgView
  | .agg bs => .agg (bs.mapIdx fun i x =>
      if LaidOut T cs es t ∧ ¬ PadAt T cs es t i then m.byteViewRes x else m.byteView x)
  | v => m.argView v

/-- The arguments `vs`, of the types `ts`, as `argViewAt` presents them. -/
noncomputable def argViewsAt (T : LeanCFrontend.Target) (cs : Array LeanCFrontend.Ast.Composite) (es : Array LeanCFrontend.Ast.EnumInfo) (m : Mem)
    (ts : List LeanCFrontend.Ast.CType) (vs : List Val) : List ArgView :=
  (ts.zip vs).map fun tv => m.argViewAt T cs es tv.1 tv.2

open Classical in
/-- **An argument of type `t` at a completion** (#1294 round 4): as
`argViewAt`, except where its conversion may pass a byte of a structure
or union argument as a byte other than its own view. Of a laid-out type
(`LaidOut`), each indeterminate byte (`.undef`, which `AbiBytes` may
pass as any byte, C17 6.2.6.1p4-6, 6.5.2.2p4) and each byte of padding
(`PadStore`, 6.2.6.1p6; a pointer fragment there included) is the byte
`d i` (0 for `none`); every other byte is `byteViewRes`'s, so a
fragment keeps its view, with its provenance, but for the integer byte
of a fragment of a dead pointee with a recorded address. Of a type with
no layout here, whose padding is not known, each byte is `.int v` where
`d i = some v` and `byteViewRes`'s where it is `none`: every view the
conversion could give it is admitted (#1294 round 5). The completions
of the argument views, as `viewCompletion` is of the shared view; the
view at a resolution (`argViewAt`) does not fill them (#1312). -/
noncomputable def argViewFill (T : LeanCFrontend.Target) (cs : Array LeanCFrontend.Ast.Composite) (es : Array LeanCFrontend.Ast.EnumInfo) (m : Mem)
    (d : Nat → Option (BitVec 8)) (t : LeanCFrontend.Ast.CType) : Val → ArgView
  | .agg bs => .agg (bs.mapIdx fun i x =>
      if LaidOut T cs es t then
        if x = .undef ∨ PadAt T cs es t i then .int ((d i).getD 0) else m.byteViewRes x
      else (d i).elim (m.byteViewRes x) .int)
  | v => m.argView v

/-- The arguments `vs`, of the types `ts`, as `argViewFill` presents
them, the `k`-th with the bytes `d k`. -/
noncomputable def argViewsFill (T : LeanCFrontend.Target) (cs : Array LeanCFrontend.Ast.Composite) (es : Array LeanCFrontend.Ast.EnumInfo) (m : Mem)
    (d : Nat → Nat → Option (BitVec 8)) (ts : List LeanCFrontend.Ast.CType) (vs : List Val) : List ArgView :=
  (ts.zip vs).zipIdx.map fun tvk => m.argViewFill T cs es (d tvk.2) tvk.1.1 tvk.1.2

/-- **The shared view of `m`** (`SharedView`): its live shared blocks
and their bytes, masked where the source has no integer value, and the
`va_list` records of those blocks, all by address. -/
def sharedView (m : Mem) : SharedView where
  blocks B := ∃ b, m.shBlock? b = some B
  byte a v := ∃ b blk base, m.SharedAt a b blk base ∧ intByte m (blk.contents (a - base)) = some v
  vaSlot a s := ∃ b B off u t gp fp bo o, m.shBlock? b = some B ∧ a = B.base + off ∧
    m.vaSlots b off = some (u, t, gp, fp, bo, o) ∧ s = ⟨u, t, gp, fp, (m.shBlock? bo).map (·.base + o)⟩ ∧
    off < B.size ∧ ∀ uo x, B.kind ≠ .function uo x
  vaLive a := ∃ b B off, m.shBlock? b = some B ∧ a = B.base + off ∧ m.vaLive b off = true ∧
    off + 24 ≤ B.size ∧ ∀ uo x, B.kind ≠ .function uo x

/-- **A completion of `m`'s shared view** (#1132): the shared view
(`sharedView`) in which every address `a` whose shared byte has no
integer value, an unresolved fragment or an indeterminate byte
(`Mem.UnresolvedAt`), also reads as the byte `c a` (the byte
relation is the disjunction of the view's and that one); its blocks and
`va_list` records are the view's. Where no two shared objects overlap,
as at a shape whose addresses could be a placement (`Mem.ShapeAddrs`),
an address holds at most one shared byte, so a completion agrees with
the view on every resolved byte and gives each unresolved one the value
`c a`, any byte, whether or not a resolution (`Mem.RevealShared`) could
give it. An indeterminate byte is filled too, though the view at a
resolution masks it (`Step.callPreUB`, less defined than C17, #1294
round 3): a completion adds the observation of `c a` at such a byte and
removes none, so for a precondition that requires a value there the
completions are the more defined of the two (one that requires the byte
to stay masked may hold at the view and at no completion). The
arguments' views at a completion fill an aggregate argument's
indeterminate bytes and known padding likewise, and every byte of one
with no layout may take a value (`Mem.argViewsFill`).
Of the calls whose preparation fails at the memory itself but whose
placement-free shape holds (`ExtPrepShape`), and that meet the rules'
other premises (among them a compatible callee with an ABI value for
every argument and the result, `noAbiTy`, and no aggregate passed to
a variadic parameter list, `VarAggs`), one whose contract's
precondition fails at every completion of every shape is undefined
(`Step.callPreCompUB`), and one whose precondition holds at some
completion is refused (`CallStep.placeRefused`); a call whose
preparation succeeds is judged at the shared view as usual
(`Step.callPreUB`). -/
def viewCompletion (m : Mem) (c : Nat → BitVec 8) : SharedView :=
  { m.sharedView with byte := fun a v => m.sharedView.byte a v ∨ (m.UnresolvedAt a ∧ v = c a) }

/-- The shared view does not depend on `extCalls`. -/
@[simp] theorem sharedView_extCalls (m : Mem) (d : String → Option (Nat × List ExtCall)) :
    sharedView { m with extCalls := d } = sharedView m := rfl

/-- Nor does a value's presentation. -/
@[simp] theorem argView_extCalls (m : Mem) (d : String → Option (Nat × List ExtCall)) :
    argView { m with extCalls := d } = argView m := by
  funext v; cases v <;> rfl

/-! ### The projected history (#699)

Each return to the environment (`Event.retOut`) carries a snapshot of
memory (`Snapshot`), which the boundary relation relates to the target's
data memory, so at an address that is private in the source it holds
the target's byte where the target maps one. The source constrains only the bytes of live
shared objects (`Mem.SnapOK`). A contract or a function specification
that read a past snapshot whole would therefore see bytes that were
private at that return. So the semantics records, at each return, the
addresses it shares (`sharedMask`, in `Mem.retMasks`, `recordRet`), and
the contracts and specifications receive the history with each
snapshot restricted to its mask (`histView`): a masked address reads as
`none`, as an unmapped one. The full snapshot stays in the trace. -/

/-- The addresses inside live objects shared with the environment: the
bytes a return's snapshot is constrained at (`SnapOK`). -/
def sharedMask (m : Mem) : Nat → Prop := fun a => ∃ b blk base, m.SharedAt a b blk base

/-- `m` after a return to the environment: its mask recorded
(`Step.retOut`), and the view at the current context's last handoff
replaced by its own (`handoffViews`, #699): control passes to the
environment again. -/
def recordRet (m : Mem) : Mem :=
  { m with retMasks := m.retMasks ++ [m.sharedMask], handoffViews := m.sharedView :: m.handoffViews.tail }

@[simp] theorem recordRet_blocks (m : Mem) : m.recordRet.blocks = m.blocks := rfl
@[simp] theorem recordRet_next (m : Mem) : m.recordRet.next = m.next := rfl
@[simp] theorem recordRet_clock (m : Mem) : m.recordRet.clock = m.clock := rfl
@[simp] theorem recordRet_ambChoice (m : Mem) : m.recordRet.ambChoice = m.ambChoice := rfl
@[simp] theorem recordRet_ambRep (m : Mem) : m.recordRet.ambRep = m.ambRep := rfl
@[simp] theorem recordRet_ambNext (m : Mem) : m.recordRet.ambNext = m.ambNext := rfl
@[simp] theorem recordRet_constraints (m : Mem) : m.recordRet.constraints = m.constraints := rfl
@[simp] theorem recordRet_extCalls (m : Mem) : m.recordRet.extCalls = m.extCalls := rfl
@[simp] theorem recordRet_vaSlots (m : Mem) : m.recordRet.vaSlots = m.vaSlots := rfl
@[simp] theorem recordRet_vaLive (m : Mem) : m.recordRet.vaLive = m.vaLive := rfl
@[simp] theorem recordRet_retMasks (m : Mem) : m.recordRet.retMasks = m.retMasks ++ [m.sharedMask] := rfl
@[simp] theorem recordRet_handoffViews (m : Mem) :
    m.recordRet.handoffViews = m.sharedView :: m.handoffViews.tail := rfl
/-- Recording a mask does not change the shared view. -/
@[simp] theorem sharedView_recordRet (m : Mem) : m.recordRet.sharedView = m.sharedView := rfl

/-! ### The view at the last handoff (#699, the second view)

A response of the environment may depend on how memory has changed
since control last passed to it: a decrement of a shared count, a
callee that must fill a buffer. So the semantics keeps, for each
context that waits for the environment, the shared view taken when
control last passed to the environment in it (`handoffViews`): a call
out and an `asm` block push it as they hand over (`pushView`), their
response pops it (`popView`), and a return to the environment replaces
the innermost (`recordRet`). The contracts receive the innermost
(`lastView`). -/

/-- The view at the current context's last handoff to the environment:
the innermost of `handoffViews`, or the empty view if there is none (no
reachable state: startup records the startup view, and the stack of
views follows the stack of waiting contexts). -/
def lastView (m : Mem) : SharedView := m.handoffViews.headD SharedView.empty

/-- `m` as a call out or an `asm` block hands control to the
environment: its view pushed as the new context's. -/
def pushView (m : Mem) : Mem := { m with handoffViews := m.sharedView :: m.handoffViews }

/-- `m` as the environment's response ends a call out or an `asm`
block: the ended context's view popped, so the enclosing context's
is innermost again. -/
def popView (m : Mem) : Mem := { m with handoffViews := m.handoffViews.tail }

@[simp] theorem pushView_handoffViews (m : Mem) : m.pushView.handoffViews = m.sharedView :: m.handoffViews := rfl
@[simp] theorem popView_handoffViews (m : Mem) : m.popView.handoffViews = m.handoffViews.tail := rfl
@[simp] theorem sharedView_pushView (m : Mem) : m.pushView.sharedView = m.sharedView := rfl
@[simp] theorem sharedView_popView (m : Mem) : m.popView.sharedView = m.sharedView := rfl
@[simp] theorem lastView_pushView (m : Mem) : m.pushView.lastView = m.sharedView := rfl
@[simp] theorem lastView_recordRet (m : Mem) : m.recordRet.lastView = m.sharedView := rfl
/-- A response that ends a context pops the view its handoff pushed. -/
@[simp] theorem popView_pushView (m : Mem) : m.pushView.popView = m := rfl
@[simp] theorem pushView_blocks (m : Mem) : m.pushView.blocks = m.blocks := rfl
@[simp] theorem pushView_next (m : Mem) : m.pushView.next = m.next := rfl
@[simp] theorem pushView_clock (m : Mem) : m.pushView.clock = m.clock := rfl
@[simp] theorem pushView_ambChoice (m : Mem) : m.pushView.ambChoice = m.ambChoice := rfl
@[simp] theorem pushView_ambRep (m : Mem) : m.pushView.ambRep = m.ambRep := rfl
@[simp] theorem pushView_ambNext (m : Mem) : m.pushView.ambNext = m.ambNext := rfl
@[simp] theorem pushView_constraints (m : Mem) : m.pushView.constraints = m.constraints := rfl
@[simp] theorem pushView_extCalls (m : Mem) : m.pushView.extCalls = m.extCalls := rfl
@[simp] theorem pushView_vaSlots (m : Mem) : m.pushView.vaSlots = m.vaSlots := rfl
@[simp] theorem pushView_vaLive (m : Mem) : m.pushView.vaLive = m.vaLive := rfl
@[simp] theorem pushView_retMasks (m : Mem) : m.pushView.retMasks = m.retMasks := rfl
@[simp] theorem popView_blocks (m : Mem) : m.popView.blocks = m.blocks := rfl
@[simp] theorem popView_next (m : Mem) : m.popView.next = m.next := rfl
@[simp] theorem popView_clock (m : Mem) : m.popView.clock = m.clock := rfl
@[simp] theorem popView_ambChoice (m : Mem) : m.popView.ambChoice = m.ambChoice := rfl
@[simp] theorem popView_ambRep (m : Mem) : m.popView.ambRep = m.ambRep := rfl
@[simp] theorem popView_ambNext (m : Mem) : m.popView.ambNext = m.ambNext := rfl
@[simp] theorem popView_constraints (m : Mem) : m.popView.constraints = m.constraints := rfl
@[simp] theorem popView_extCalls (m : Mem) : m.popView.extCalls = m.extCalls := rfl
@[simp] theorem popView_vaSlots (m : Mem) : m.popView.vaSlots = m.vaSlots := rfl
@[simp] theorem popView_vaLive (m : Mem) : m.popView.vaLive = m.vaLive := rfl
@[simp] theorem popView_retMasks (m : Mem) : m.popView.retMasks = m.retMasks := rfl

end Mem

open Classical in
/-- A snapshot restricted to the addresses of a mask: `none` elsewhere. -/
noncomputable def Snapshot.restrict (s : Snapshot) (M : Nat → Prop) : Snapshot :=
  fun a => if M a then s a else none

/-- A trace with the snapshot of its `k`-th `retOut` restricted to the
`k`-th mask; a `retOut` with no mask left shows nothing (`none` at every
address). Every other event is unchanged, and so is the length. -/
noncomputable def histViewOf : List (Nat → Prop) → List Event → List Event
  | _, [] => []
  | M :: ms, .retOut v s :: t => .retOut v (Snapshot.restrict s M) :: histViewOf ms t
  | [], .retOut v _ :: t => .retOut v (fun _ => none) :: histViewOf [] t
  | ms, e :: t => e :: histViewOf ms t

/-- **The projected history**: the trace `log` with each `retOut`'s
snapshot restricted to the mask `m` recorded at that return
(`Mem.retMasks`). The contracts and specifications receive it with the
layout witnesses erased as well, `Event.eraseLog (m.histView log)`. -/
noncomputable def Mem.histView (m : Mem) (log : List Event) : List Event := histViewOf m.retMasks log

/-- The projected history does not depend on `extCalls`. -/
@[simp] theorem Mem.histView_extCalls (m : Mem) (d : String → Option (Nat × List ExtCall)) :
    Mem.histView { m with extCalls := d } = Mem.histView m := rfl

/-! ### External contracts

A contract specifies one external function at the level of the units'
source semantics. It has two parts:

* `pre`, the units' obligation: a call whose arguments (with their
  provenance) and shared memory (`Mem.sharedView`, after the call has
  shared its arguments' blocks), after the trace so far, violate it is
  undefined behaviour of the units, also the call of `exit` that
  returning from `main` is (`CStep.mainRetUB`)
  (the library clause that makes it undefined is cited where the contract
  is defined, for example C11 7.22.3.3p2 for `free`);
* `allowed`, the environment's obligation: which response it may give,
  given the trace of the whole execution so far (`log`: every event
  before the response, so the earlier calls and their responses too: an
  `exit` can see the handlers that `atexit` calls registered, and in
  which order), the call's arguments, and the call's history (`hist`:
  the ordered events recorded for that pending frame, `Step.recordEv`:
  its earlier `envStep` responses, and, while it is the innermost
  pending frame, its callbacks' `callIn` and `retOut` events, the
  volatile accesses the units make in them and the functions they call,
  and the start and end of an `asm` block they run (the start is
  recorded before the block's frame is pushed, a successful end after
  it is popped); each event goes to the innermost pending frame only,
  an external call or an `asm` block, so `hist` omits the events
  recorded while an external call or `asm` block nested in a callback
  is pending, and is not in general a suffix of `log`), and the shared
  view of memory (`Mem.sharedView`) just before the response, or, for a
  callback (`callIn`), after the operations it carries (`ContractOK`). A
  response that is not allowed is a contract violation of the environment
  (`Beh.envBad`), not undefined behaviour.

A response is an `extRet` (the call returns, with its operations), a
`callIn` (a callback), `exit` or `abort` (non-return, with the operations
of the termination), or an `envStep` (operations, after which the call is
still pending). Besides responding, the environment may compute
silently, for a while or forever (`Step.envIdle`), whatever the contract
says: `diverge` states the environment's obligation (a function that
never returns but computes forever, or one that must respond, as `exit`,
which terminates), but a forbidden infinite idle is no finite contract
violation, which would excuse a return the environment then makes; it is
a silent divergence of the source, which only a silently diverging target
matches.
A function that never returns is one whose contract allows no `extRet`;
one that makes operations and then computes for ever makes them in
`envStep` responses. Memory effects, including on exported objects the
function was never given a pointer to, allocation and deallocation
(`EnvOp.alloc`, `EnvOp.free`) and observable I/O (`EnvOp.output`,
`EnvOp.input`, in the operations of the responses, so in the trace) are
all constraints on the responses.

The library clauses are edition-indexed (decision 70(b)): `pre`,
`allowed` and `diverge` take the edition (`Std`) of the calling unit,
`(L.profile u).std` for the unit `u` the call is made from, so a C99 unit
and a C11/17 unit calling the same function are held to the contract of
their own edition, as the environment supplies them (N1256 clause 7 for
`.c99`; N1570 clause 7 with C17's corrections, N2176, for `.c17`).
One such difference is `realloc` of a size of zero for which no new
object is allocated: C17 makes it implementation-defined whether the old
object is freed (N2176 7.22.3.5p3), where N1256 7.20.3.4p3 keeps it
whenever the new object cannot be allocated. A contract states each
edition's clause in full, from N1256 7.20.3.4 and N2176 7.22.3.5
themselves; other branches can differ too (which pointers `realloc`
accepts: those `calloc`, `malloc` or `realloc` returned in N1256, those
of any memory management function, `aligned_alloc` among them, in
C17).
A response, and the divergence clause, are judged at the edition
of the pending call they answer, the one its call was judged at. The
definition (`type`, `knr`, and the record of calls, `Mem.extCalls`) is
not edition-indexed: it is the environment's one definition of the
symbol, shared by every unit whatever its edition.

TODO (cross-repo, PLAN.md *External functions*): the format is to be
shared with lean-c-frontend's interpreter libc model, which does not
exist yet at the pinned commit; this is the proposal. -/

/-- The contract of one external function. -/
structure Contract where
  /-- The function's type as the environment defines it, if the contract
  knows it: a call through a type not compatible with it is undefined
  (C11 6.5.2.2p9; `CallStep.external`, `ExtCallOK`), and so is a
  declaration in the units not compatible with it (6.2.7p2). It has a
  prototype (a definition has a definite parameter list; for a K&R
  definition, give the prototype of its promoted parameter types,
  6.7.6.3p15, and set `knr`); a type without one makes every call
  undefined. With the type, the unit of the linked program in whose
  composite and enumeration tables it is read (the definition's home,
  `ExtDefOK`): the environment's definition belongs to no unit. -/
  type : Option (Nat × LeanCFrontend.Ast.FunType) := none
  /-- The definition is old-style (K&R), and `type` is the prototype of
  its promoted parameter types: a call through a type without a
  prototype may then pass an argument of the corresponding signed or
  unsigned type, or a `char *` for a `void *`, with a value both types
  represent (C11 6.5.2.2p6, `ArgExc`), as to a K&R definition of the
  units. Meaningful only with `type`: without one a call is checked as
  for an old-style definition (`ExtCallOK`, docs/C-SEMANTICS.md c17-46). -/
  knr : Bool := false
  /-- The units' precondition on a call (`pre std log args V`): given the
  trace of the execution before the call (`log`, as for `allowed`: a
  second call of `exit`, from an `atexit` handler during the first, is
  undefined, C11 7.22.4.4p2, and `log` has the first), the arguments, as
  unit values with their provenance presented by address (`Mem.argView`),
  and the shared view of memory (`Mem.sharedView`), both taken after the
  call has shared its arguments' blocks (`ToAbiList`, `ExposeClosure`),
  so that a local buffer passed to `strlen` is in the view. The call is
  undefined for each placement that exposure may choose at which `pre`
  fails (`Step.callPreUB`), not only when every placement fails. -/
  pre : Std → List Event → List ArgView → SharedView → Prop := fun _ _ _ _ => True
  /-- The environment's permitted responses: `allowed std log args hist V₀ V e`,
  where `V` is the shared view (`Mem.sharedView`) of the memory just
  before the response `e` (the waiting state's: after the operations of
  the call's earlier `envStep` responses), or, for a `callIn`, of the
  memory after the operations the event carries, where its arguments
  are decoded (`ContractOK`), and `V₀` the shared view when control
  last passed to the environment during the call (`Mem.lastView`, #699):
  at the call itself, after its arguments were shared, or at the last
  return of a callback into the units since. So a response can be
  judged by how the environment has changed shared memory (a decrement
  that must lower a shared count by one). -/
  allowed : Std → List Event → List AbiVal → List Event → SharedView → SharedView → Event → Prop :=
    fun _ _ _ _ _ _ _ => True
  /-- Whether the environment may, after `log` and `hist`, compute
  silently for ever instead of responding (`diverge std log args hist`): an
  obligation of the environment, part of the contract format shared with
  the frontend interpreter's libc model. The semantics does not check it
  (`Step.envIdle` needs no permission): computing for a while is never
  a violation, and a forbidden infinite idle is a silent divergence of
  the source (`Beh.diverge`), which permits only a target that diverges
  silently after the same trace, never one that returns. -/
  diverge : Std → List Event → List AbiVal → List Event → Prop := fun _ _ _ _ => True

/-- The contract of a function about which nothing is known: any
response, or none (divergence), and no precondition. -/
def Contract.any : Contract := {}

/-! ### Contracts of inline assembly

An `asm` statement is foreign code inside a function of the units
(docs/C-SEMANTICS.md, *Inline assembly*). Its meaning is not C's: the
compiler passes the template to the assembler, and GCC treats the block as
opaque, knowing only its operands, clobbers and qualifiers. The semantics
therefore treats each block as an interaction with the environment, an
external event specified by a trusted contract of the same format as an
external function's (`Contract`): `pre` is the units' obligation, and
`allowed`, `diverge` and `trap` the environment's. The memory the block may
access is fixed by the semantics, from the block's operands and its
`"memory"` clobber (`Mem.AsmOps`), and so are its effects on its outputs
(`Step.asmRet`): a contract can only narrow them. -/

/-- The contract of one `asm` block. -/
structure AsmContract where
  /-- The units' precondition on the block (`pre log args m`): given the
  trace before it, the values of its operands, outputs then inputs, as
  `Event.asm` lists them but as unit values with their provenance (a
  register or immediate input's value; a read-write register output's
  current value; a memory operand's pointer to its object; `none` for a
  write-only register output), and the memory as the environment sees it
  (`Mem.envView`). A block whose precondition fails is undefined behaviour
  of the units: the contract says what the block needs (an `asm` that
  divides needs a nonzero divisor). -/
  pre : List Event → List (Option Val) → Mem → Prop := fun _ _ _ => True
  /-- The environment's permitted responses while the block runs
  (`allowed log ins hist e`): its end (`asmRet`), its operations
  (`asmStep`), a callback (`callIn`), or the end of the process (`exit`,
  `abort`), given the trace so far (`log`), what the block received
  (`ins`, as in `Event.asm`) and what has happened during it (`hist`). A
  response that is not allowed is a contract violation. -/
  allowed : List Event → List (Option AbiVal) → List Event → Event → Prop := fun _ _ _ _ => True
  /-- Whether the block may run for ever without responding, as
  `Contract.diverge`; not checked by the semantics (`Step.asmIdle`). -/
  diverge : List Event → List (Option AbiVal) → List Event → Prop := fun _ _ _ => True
  /-- Whether the block may trap (`trap log ins hist`): end the process
  abnormally by an instruction that traps (`ud2`, as `__builtin_trap()`
  does, `Step.asmTrap`). A block whose contract does not allow it has
  no trap. -/
  trap : List Event → List (Option AbiVal) → List Event → Prop := fun _ _ _ => True

/-- The contract of an `asm` block about which nothing is known beyond
its operands and clobbers. -/
def AsmContract.any : AsmContract := {}

/-- The contracts of the environment's functions, of the units' `asm`
blocks and of the top-level caller, and the image's area. -/
structure EnvSpec where
  contract : String → Contract := fun _ => Contract.any
  /-- The contract of each `asm` statement of the units, by the block
  (`AsmInfo`: its template, operands' constraints, clobbers and position,
  so two blocks with the same text at different places may have
  different contracts). -/
  asm : LeanCFrontend.Ast.AsmInfo → AsmContract := fun _ => AsmContract.any
  /-- **The image's area**: the addresses the program occupies once it
  is linked and loaded, at which the environment never allocates. The
  linked theorems ask it to include the footprint (`Target.Open.footprint`:
  the stack term, an executable's stack with the 16 bytes below it and a
  shared object's 16 bytes alone; the whole `.text` hull; our pieces of
  every kind; and the extent of every object symbol the link keeps, also
  a foreign object no unit declares), and it may include more. C11 7.22.3p1: a successful allocation of nonzero size yields an object disjoint
  from every other object; Linux: absent `MAP_FIXED` (which may replace
  an existing mapping), `mmap` returns no range already mapped, and
  `brk` only moves the program break, which starts after the
  executable's data segment. That keeps allocations off mapped
  segments, but not off every address of the footprint, which may
  include unmapped bytes (below the stack): the area is an explicit
  premise, not a consequence of Linux's behaviour. An allocation
  meeting it is a contract violation (`Mem.EnvBadOps.allocBad`), also
  over a block of the units whose address the semantics has not
  revealed, and, for an executable, over the stack, which the semantics
  does not know (a shared object's stack is kept per call instead,
  `area`; docs/C-SEMANTICS.md, *The environment*). It restricts nothing else:
  blocks are placed as before (`Mem.Consistent`). -/
  imageArea : Nat → Prop := fun _ => False
  /-- **The top-level caller's contract** (PR 21's third review): which
  responses the environment may make while nothing is pending (no
  external call and no `asm` block: `ContractOK`'s case of the empty
  stack; `topLevel log V₀ V ev`, after the trace `log`, with `V` the shared view): its calls into the units
  (`callIn`, with their arguments and operations), and `exit` and
  `abort`. As `Contract.allowed` for the responses during an external
  call and `AsmContract.allowed` for those during an `asm` block, a
  response it forbids is a contract violation of the environment
  (`Beh.envBad`), not undefined behaviour (which responses are
  violations and which have no step: `EnvViolation`, `AsmViolation`):
  so an exported
  `int f(int x) { return 1 / x; }` is safe in an environment whose
  top-level caller never passes `0` (`C.ContractOK`). It sees memory as
  `Contract.allowed` does (`topLevel log V₀ V ev`, with `V` the shared
  view, `Mem.sharedView`): for a `callIn`, after the operations the
  event carries, so that it can require a valid object behind a pointer
  argument; for `exit` and `abort`, before theirs. `V₀` is the shared
  view when control last passed to the environment with nothing pending
  (`Mem.lastView`, #699): at the last return to the top level, or at
  startup. Any response, by default. -/
  topLevel : List Event → SharedView → SharedView → Event → Prop := fun _ _ _ _ => True

/-- The most general environment: no contract restricts it, and its
image's area (`imageArea`) is empty. Its area after a trace
(`EnvSpec.area log`) still holds the stack the trace's calls in progress
hold. -/
def EnvSpec.any : EnvSpec := {}

/-! ### The units' calls in progress and the stack they hold

#645 PR C2 (docs/design/CODE-MODELS.md, section 10, *The caller's
objects on the same stack*). The stack the units' calls in progress
hold is read off the trace from the layout witnesses the events carry
(`Event.callIn`'s `lo` and `top`, `Event.extCall`'s `sp`): the
environment may not announce storage there (`EnvSpec.area`), and two of
its responses that would leave an announcement where the units' frames
go are violations (`Mem.EnvMeets`, `C.EnvViolation`, judged after the
response's operations, for a response of an admissible shape whose
operations have an outcome). An executable's linked footprint has the
whole modelled stack (`Target.Open.footprint`), which its environment's
`EnvSpec.imageArea` covers, so no caller may announce storage of its
stack (as before: the stack is the process's own from startup, and the
planned closed corollary calls `main` silently, a call no held range
records). A shared object's footprint drops the stack term but for the
16 bytes below it (symbol extents still count wherever they lie), so its caller may announce storage of its own stack
outside its own `imageArea`, and these rules are what keep the
announcements off our frames: when no call into the library is in
progress it has no live frame; while a call into it runs or waits on a call out, the
frames it holds lie in `EnvSpec.area` (`ActiveCall.Holds`: `[lo, top)`
while it runs, `[sp, top)` from a pending call out's witness `sp` while
it waits). Two rules apply, each to a
response of an admissible shape (a call in's shape is judged in the
memory before its operations for the first rule, after them for the
second, `EnvViolation`). An announcement there that a
permitted prefix of the response's operations reaches is a bad
operation (`EnvBadOps.allocBad`), and the response a violation; and a
response whose whole operation list has an outcome and leaves a live
announcement meeting the callee's `[lo, top)` at a call in, or, at a
return from a call out, `[lo, sp)` of the innermost call in progress
when that call waits on the call out (no older call is read), is a
violation (`Mem.EnvMeets`, `RetBreach`). An inline
assembly block's reply is judged by its own rules (`Mem.AsmBadOps`,
`AsmViolation`). -/

/-- **A call of the units in progress**, read off the trace: its call
in's witness (`lo`, the stack's bottom, and `top`, the caller's stack
pointer before the call) and, while it waits for one, the witness of its
pending call out (`out`: the end of that call's argument window,
`Event.extCall`'s `sp`). -/
structure ActiveCall where
  lo : Nat
  top : Nat
  out : Option Nat
  deriving DecidableEq, Repr

/-- The calls in progress after one more event, innermost first: a call
in starts one, a call out of the innermost makes it wait, the return
from that call out (`.extRet`) ends the wait, and a return out ends the
innermost. Every other event leaves them, an `.envStep` turn during the
wait included. -/
def ActiveCall.next (cs : List ActiveCall) : Event → List ActiveCall
  | .callIn _ _ _ lo top => ⟨lo, top, none⟩ :: cs
  | .extCall _ _ sp => match cs with
    | c :: cs => { c with out := some sp } :: cs
    | [] => []
  | .extRet _ _ => match cs with
    | c :: cs => { c with out := none } :: cs
    | [] => []
  | .retOut _ _ => cs.tail
  | _ => cs

/-- **The units' calls in progress after the trace `log`**, innermost
first (`ActiveCall.next`, from none): the calls entered through a
`callIn` of `log`. A closed program's `main`, which starts with no
`callIn`, is none of them, and its calls out are not read. -/
def activeCalls (log : List Event) : List ActiveCall := log.foldl ActiveCall.next []

/-- **The stack a call in progress holds**: from its pending call out's
witness up to its top while it waits for one (the frames of the
suspended activations and their outgoing arguments' area above the
window), from the stack's bottom up to its top while it runs (an `asm`
block's responses). -/
def ActiveCall.Holds (c : ActiveCall) (x : Nat) : Prop :=
  match c.out with
  | some sp => sp ≤ x ∧ x < c.top
  | none => c.lo ≤ x ∧ x < c.top

/-- **The environment's forbidden area after the trace `log`**: the
image's area and the stack every call in progress holds
(`ActiveCall.Holds`). An allocation meeting it is a contract violation
(`Mem.EnvBadOps.allocBad`). -/
def EnvSpec.area (E : EnvSpec) (log : List Event) (x : Nat) : Prop :=
  E.imageArea x ∨ ∃ c ∈ activeCalls log, c.Holds x

/-- **A live announcement meets `[lo, hi)`**: some live block the
environment announced (`Owner.envHeap`) has a byte there, `[lo, hi)`
and the block both nonempty. -/
def Mem.EnvMeets (m : Mem) (lo hi : Nat) : Prop :=
  ∃ b blk a, m.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .envHeap ∧ blk.addr = some a ∧
    lo < hi ∧ 0 < blk.size ∧
    a < hi ∧ lo < a + blk.size

/-- **A return from a call out leaves an announcement in the stack
below it** (#645 PR C2, ruling Q4): after the trace `log`, whose
innermost call in progress waits for a call out with witness `sp`, a
live announcement meets `[lo, sp)`, from that call's `lo`, after the
return's operations, whenever it was announced. The units' frames grow
there once the call resumes. An announcement at or above `sp` (an older
host frame's buffer, say) may stay live. -/
def RetBreach (log : List Event) (m : Mem) : Prop :=
  match activeCalls log with
  | ⟨lo, _, some sp⟩ :: _ => m.EnvMeets lo sp
  | _ => False

/-- No announcement meets an empty range ending at `0`. -/
theorem Mem.not_envMeets_zero (m : Mem) (lo : Nat) : ¬ m.EnvMeets lo 0 := by
  rintro ⟨_, _, _, _, _, _, _, h₁, -, h₂, -⟩; omega

/-- With no call in progress, a return breaks nothing. -/
theorem RetBreach.nil (m : Mem) : ¬ RetBreach [] m := by
  simp [RetBreach, activeCalls]

end VerifiedCC.C
