/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Value

/-!
# Events, the environment's operations, and external contracts

The linked units interact with an environment (PLAN.md, *Open
semantics*): it answers external calls, calls into the units (also as
callbacks during an external call), and reads and writes the memory
shared with it. This file defines

* the trace events (`Event`), with ABI-level values;
* the environment's operations on memory (`EnvOp`), carried by its
  responses so that what it observes and changes is in the trace, and
  their effect (`EnvOps`) or contract violation (`EnvBadOps`);
* the external-contract format (`Contract`): how the allowed behaviour of
  an external function is specified.

docs/C-SEMANTICS.md, *The environment* and *External contracts*.
-/

namespace VerifiedCC.C

/-- One operation of the environment on memory, in the order it made
them: a read of the byte at `a` that saw `v`; a write of `v` to `a`; the
allocation of an object of its own, of `n` bytes at `a`; the end of the
lifetime of its object at `a`. -/
inductive EnvOp where
  | read (a : Nat) (v : BitVec 8)
  | write (a : Nat) (v : BitVec 8)
  | alloc (a : Nat) (n : Nat)
  | free (a : Nat)
  deriving DecidableEq, Repr

/-- Trace events. `none` values are the results of `void` functions. -/
inductive Event where
  /-- A unit calls the external function `f`. -/
  | extCall (f : String) (args : List AbiVal)
  /-- The innermost pending external call returns, after the
  environment's operations `ops`. -/
  | extRet (v : Option AbiVal) (ops : List EnvOp)
  /-- The environment calls the units' function `f`, after `ops`. -/
  | callIn (f : String) (args : List AbiVal) (ops : List EnvOp)
  /-- A function the environment called returns. -/
  | retOut (v : Option AbiVal)
  /-- The process terminates with status `status`: the environment
  ends an `exit` call (C11 7.22.4.4), including the one that returning
  from `main` is (5.1.2.2.3, `closedLTS`), after the exit processing its
  contract specifies. -/
  | exit (status : BitVec 32)
  /-- The process terminates abnormally (`abort`, C11 7.22.4.1). -/
  | abort
  deriving DecidableEq, Repr

namespace Mem

/-- The environment's operations, applied in order, each in the memory
the earlier ones left (the spike's `EnvAccesses`, with allocation):
* a read sees a byte of a live shared object (`ReadOK`);
* a write hits a byte of a live, shared, writable object;
* an allocation creates an object owned by the environment (`.envHeap`),
  of positive size, at an address valid for it, shared and exposed from
  the start: the units can reach it only through the addresses the
  environment gives them;
* a free ends the lifetime of a live object the environment allocated,
  given its address. -/
inductive EnvOps : Mem → List EnvOp → Mem → Prop
  | nil {m} : EnvOps m [] m
  | read {m m₁ m' a v ops} : ReadOK m a v m₁ → EnvOps m₁ ops m' → EnvOps m (.read a v :: ops) m'
  | write {m m' a v ops b blk base} : SharedAt m a b blk base → blk.isWritable →
      EnvOps (m.update b (setBytes blk (a - base) [.int v])) ops m' → EnvOps m (.write a v :: ops) m'
  | alloc {m m' a n ops blk} : 0 < n → (m.alloc n 1 (.object true) .envHeap).1.blocks m.next = some blk →
      ValidAddr (m.alloc n 1 (.object true) .envHeap).1 m.next blk a →
      EnvOps ((m.alloc n 1 (.object true) .envHeap).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) ops m' →
      EnvOps m (.alloc a n :: ops) m'
  | free {m m' a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a →
      EnvOps (m.free b blk) ops m' → EnvOps m (.free a :: ops) m'

/-- The environment's operations break its contract: the first operation
that is not permitted (a read or write outside live shared memory, a
write to a read-only object, an allocation with no valid address, a free
of something that is not a live object it allocated) comes after
operations that were. As in the spike, a read that disagrees with the
memory before any violation makes the response impossible: it is neither
accepted nor a violation. -/
inductive EnvBadOps : Mem → List EnvOp → Prop
  | readBad {m a v ops} : (∀ b blk base, ¬ SharedAt m a b blk base) → EnvBadOps m (.read a v :: ops)
  | read {m m₁ a v ops} : ReadOK m a v m₁ → EnvBadOps m₁ ops → EnvBadOps m (.read a v :: ops)
  | writeBad {m a v ops} : (∀ b blk base, SharedAt m a b blk base → ¬ blk.isWritable) →
      EnvBadOps m (.write a v :: ops)
  | write {m a v ops b blk base} : SharedAt m a b blk base → blk.isWritable →
      EnvBadOps (m.update b (setBytes blk (a - base) [.int v])) ops → EnvBadOps m (.write a v :: ops)
  | allocBad {m a n ops} : (n = 0 ∨ ∀ blk, (m.alloc n 1 (.object true) .envHeap).1.blocks m.next = some blk →
      ¬ ValidAddr (m.alloc n 1 (.object true) .envHeap).1 m.next blk a) → EnvBadOps m (.alloc a n :: ops)
  | alloc {m a n ops blk} : 0 < n → (m.alloc n 1 (.object true) .envHeap).1.blocks m.next = some blk →
      ValidAddr (m.alloc n 1 (.object true) .envHeap).1 m.next blk a →
      EnvBadOps ((m.alloc n 1 (.object true) .envHeap).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) ops →
      EnvBadOps m (.alloc a n :: ops)
  | freeBad {m a ops} : (∀ b blk, m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr ≠ some a) →
      EnvBadOps m (.free a :: ops)
  | free {m a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a →
      EnvBadOps (m.free b blk) ops → EnvBadOps m (.free a :: ops)

end Mem

/-! ### External contracts

A contract specifies one external function at the level of the units'
source semantics. It has two parts:

* `pre`, the units' obligation: a call whose arguments (with their
  provenance) and memory violate it is undefined behaviour of the units
  (the library clause that makes it undefined is cited where the contract
  is defined, for example C11 7.22.3.3p2 for `free`);
* `allowed`, the environment's obligation: which response it may give,
  given the call's arguments and everything that has happened during the
  call so far (`hist`: the earlier responses, `callIn` events, and the
  units' `retOut` events of the callbacks). A response that is not allowed
  is a contract violation of the environment (`Beh.envBad`), not undefined
  behaviour.

A response is an `extRet` (the call returns, with its memory operations),
a `callIn` (a callback), `exit` or `abort` (non-return). A function that
never returns is one whose contract allows no `extRet`; the environment
may also compute silently forever (`Step.envIdle`). Memory effects,
including on exported objects the function was never given a pointer
to, allocation and deallocation (`EnvOp.alloc`, `EnvOp.free`) and
observable I/O (as the response's events) are all constraints on the
responses.

TODO (cross-repo, PLAN.md *External functions*): the format is to be
shared with lean-c-frontend's interpreter libc model, which does not
exist yet at the pinned commit; this is the proposal. -/

/-- The contract of one external function. -/
structure Contract where
  /-- The function's type as the environment defines it, if the contract
  knows it: a call through a type not compatible with it is undefined
  (C11 6.5.2.2p9; `CallStep.external`). -/
  type : Option LeanCFrontend.Ast.FunType := none
  /-- The units' precondition on a call: the arguments, as unit values
  with their provenance, and the memory at the call. -/
  pre : List Val → Mem → Prop := fun _ _ => True
  /-- The environment's permitted responses: `allowed args hist e`. -/
  allowed : List AbiVal → List Event → Event → Prop := fun _ _ _ => True

/-- The contract of a function about which nothing is known: any
response, no precondition. -/
def Contract.any : Contract := {}

/-- The contracts of the environment's functions. -/
structure EnvSpec where
  contract : String → Contract := fun _ => Contract.any

/-- The most general environment: no contract restricts it. -/
def EnvSpec.any : EnvSpec := {}

end VerifiedCC.C
