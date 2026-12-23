/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc

/-!
# The memory management contracts: `malloc` and `free`

Contracts in the format of `C.Contract` (`VerifiedCCSpec/C/Env.lean`)
for the two memory management functions of `<stdlib.h>` that the
tracker's sample theorems use (docs/design/TRACKER-THEOREMS.md sections
4.1, 4.7 and 4.9), beside `putchar` and the hosted caller
(`VerifiedCCSpec/C/Libc.lean`), whose general premises they share
(section 4.1, rule 6): foreign code that runs during a call (a signal
handler) adds no operation to the call's response, enters no unit,
does not end the process and changes neither the call's result nor its
operations; a signal that ends the process during a call is outside
the contract, and the guarantee ends there; and the library's own state
is not modelled memory (below). The premises `putchar` adds on
`stdout`, its buffer and its orientation are not about these functions.

* `malloc`, C17 7.22.3.4 (with 7.22.3p1; C99 7.20.3.3 and 7.20.3p1).
  The editions word the alignment of the result differently: C99
  7.20.3p1 has it suitably aligned for a pointer "to any type of
  object", C17 7.22.3p1 for one "to any type of object with a
  fundamental alignment requirement" (6.2.8p2). The contract does not
  read the edition: for both it takes the pinned ABI's rule, a multiple
  of 16 (`malloc`), which meets both on x86-64, where no C99 object
  type and no fundamental alignment needs more than 16.
* `free`, C17 7.22.3.3 (C99 7.20.3.2, the same for both editions).
* `heapOps`, `mallocLive`: which blocks are live `malloc` blocks, read
  off the trace.

*What a response is.* Each of these functions must return: `diverge`
is `False` (rule 7). That is an obligation on the library, not a
promise that an execution leaves the call: the open semantics still
lets the environment compute for ever without responding
(`Step.envIdle`), and such a run diverges silently in the pending call,
which the theorems' facts admit. A call's one response is its `extRet`,
which lists the call's whole effect on modelled memory: an allocation
(`EnvOp.alloc`) for `malloc`'s non-null result, a release
(`EnvOp.free`) for `free` of a non-null pointer, and no operation (an
empty list) for `malloc(0)` and for `free(NULL)`; nothing else. No
`envStep` is admitted
(rule 8's second named premise: a real call does its work before it
returns, and its effect is listed with the return), no read or write of
the units' memory, no input or output, no callback, and no termination.

*Premises on the library.* Beside the inherited ones:
* **Memory enough** (section 4.9): for a size `n > 0`, `malloc` does
  not return a null pointer. A real call that does (glibc's, when the
  heap cannot grow) is outside the contract, and the guarantee ends
  there; so a theorem stated with these contracts reads "with memory
  enough". C17 7.22.3.4p3 permits the null result.
* **`malloc(0)` returns a null pointer**, with no operation (section
  4.9). C17 7.22.3p1 makes the result of a zero-size request
  implementation-defined: a null pointer, or a pointer as if the size
  were nonzero, which may not be used to access an object. The
  environment's operations cannot announce a block of size 0
  (`Mem.EnvOps.alloc` asks `0 < n`), so the contract takes the null
  result and excludes the other, a named premise. glibc's `malloc(0)`,
  when it succeeds, returns a non-null pointer to a minimum-size chunk
  (a zero-size request can also fail, and then returns null), so a
  program whose `malloc(0)` succeeds on glibc is outside the contract
  from that call, and the guarantee ends there.
* **The heap's own state is not modelled memory.** The allocator's
  bookkeeping (glibc's arenas, bins and the chunk headers beside each
  block) is the library's private state (rule 6): no operation lists its
  accesses, and a block's bytes are exactly the `n` it announces. A
  program that accesses a chunk header has undefined behaviour already
  (the access is outside the block, C17 6.5.6p8).
* **`errno` is not modelled memory.** The calling thread's `errno`
  object, which glibc's `malloc` may set on a successful call (C17
  7.5p3) and `free` reads and restores, is library state outside
  modelled memory: no unit calls `__errno_location` or names `errno`,
  and no foreign code exposes its address to the units. A run where it
  is modelled has `malloc` or `free` responses outside the contract,
  and the guarantee ends there.
* **Every allocation the units can free was announced.** A `malloc`
  result is the block of the response's `EnvOp.alloc`; `free` accepts
  only a block whose last announcement, in the trace, is a `malloc`
  response's (`mallocLive`). Storage `calloc`, `realloc` or
  `aligned_alloc` returned, or that foreign code announced, is refused by
  `free.pre`, stricter than C17 7.22.3.3p2 and sound (rule 1): a theorem
  stated with it proves the program frees no such block.

*Views.* Neither function reads the units' memory, so neither depends on
the shared view's bytes: `free.pre` reads only the argument's provenance
(the candidate blocks of its `PtrView` and their kinds) and the trace.
-/

namespace VerifiedCC.C.Libc

open LeanCFrontend LeanCFrontend.Ast

/-! ### `malloc` blocks in the trace -/

/-- The operations an event carries, in order: those of every response of
the environment (an external call's return or partial response, a call
in, a termination, an `asm` block's end or partial response, a call in
outside the ABI relation's domain); none for the units' events. -/
def evOps : Event → List EnvOp
  | .extRet _ ops | .callIn _ _ ops _ _ | .exit _ ops | .abort ops | .envStep ops
  | .asmRet _ ops _ | .asmStep ops | .callInUncovered _ ops => ops
  | .extCall .. | .retOut .. | .vol .. | .volRMW .. | .asm .. | .forbidden => []

/-- **The environment's operations in the trace `log`, in order, each
marked with whether it is in a `malloc` response**: the operations of an
`extRet` that directly follows a call of `malloc` (`.extCall "malloc"`)
are marked `true`, every other event's `false`. The event after a call's
`extCall` is a response to that call: the call is the innermost pending
one until the environment responds, and the units make no event while
it is pending. So the adjacency identifies a compliant `malloc` response
in a continuing execution in which `malloc`'s installed contract governs
the call: that contract admits no `envStep` and no call in, so the
response is the `extRet`, and its operations were applied to the
memory the execution continues from. Elsewhere it identifies less: a
return of a `malloc` with another contract that follows an `envStep`
is one the recogniser deliberately ignores (its operations are marked
`false`), and a response that ends the execution in a breach can carry
operations never applied to a continuing memory. -/
def heapOps : List Event → List (Bool × EnvOp)
  | [] => []
  | .extCall "malloc" _ _ :: .extRet _ ops :: t => ops.map (true, ·) ++ heapOps t
  | e :: t => (evOps e).map (false, ·) ++ heapOps t

/-- The operation is an allocation (`EnvOp.alloc`) at `a`, or a release
(`EnvOp.free`) of the object at `a`. -/
def atBase (a : Nat) : EnvOp → Bool
  | .alloc a' _ => a' == a
  | .free a' => a' == a
  | _ => false

/-- **The block at `a` is a live `malloc` block after the trace `log`**
(section 4.7): the last allocation at `a` in the trace (`EnvOp.alloc a
n`, of any response) is in a `malloc` response (`heapOps`: an `extRet`
directly after `malloc`'s `extCall`, under its installed contract a
compliant response), and no
release of `a` (`EnvOp.free a`) follows it. Equivalently, of the
allocations at `a` and the releases of `a`, the last is a `malloc`
response's allocation. -/
def mallocLive (log : List Event) (a : Nat) : Bool :=
  match ((heapOps log).reverse.find? fun x => atBase a x.2) with
  | some (true, .alloc _ _) => true
  | _ => false

/-! ### The contracts -/

/-- `malloc`'s type, `void *malloc(size_t)` (C17 7.22.3.4p1), in unit 0
(it names no structure type, so the unit is immaterial): `size_t` is
`unsigned long` on x86-64 Linux (LP64), where the pinned GCC's
`<stddef.h>` defines it as the target's `__SIZE_TYPE__`, `long unsigned
int`; `Library.check` checks this type compatible with the declaration
of `malloc` in the elaborated `<stdlib.h>` of the header unit
(`Glibc.header`). -/
def mallocTy : FunType :=
  .mk (.mk (.pointer (.mk .void {} none)) {} none) [.mk (.int .ulong) {} (some "size_t")] false true

/-- `free`'s type, `void free(void *)` (C17 7.22.3.3p1), in unit 0. -/
def freeTy : FunType :=
  .mk (.mk .void {} none) [.mk (.pointer (.mk .void {} none)) {} none] false true

/-- **`malloc`'s contract** (C17 7.22.3.4p2-3, 7.22.3p1; section 4.7):
`pre` is `True` (every size is valid). For a `size_t` argument `n`
(`AbiVal.mk 64 n`), the call returns a pointer `p` (`AbiVal.mk 64 p`)
after one of:
* for `n > 0`: `p` is not null, is a multiple of 16, and the response's
  operations are exactly `[.alloc p n]`. The allocation
  (`Mem.EnvOps.alloc`) gives a new block of `n` bytes at `p`, of the
  environment's heap (`Owner.envHeap`), live, writable, shared and
  exposed, its bytes indeterminate (7.22.3.4p2: "whose value is
  indeterminate"), outside the image's area and every stack the units'
  calls in progress hold (`EnvSpec.area`), and disjoint from every block
  whose lifetime overlaps it (7.22.3p1: each allocation yields an object
  disjoint from any other). This placement deliberately
  over-approximates glibc's: any 16-aligned block that does not overlap
  a live block is allowed, though glibc's chunk headers and 32-byte
  minimum chunk keep real blocks further apart; allowing more responses
  than glibc gives is sound. 16 is glibc's `MALLOC_ALIGNMENT` on x86-64,
  a multiple of every fundamental alignment (`alignof (max_align_t)` is
  16, 7.22.3p1). The block's recorded alignment is 1: the semantics
  checks an access's alignment against its address (`Mem.Aligned`), so
  the address fact is what an access through the result needs;
* for `n = 0`: `p` is null and there is no operation (the named premise,
  module documentation).
A null result for `n > 0` is not admitted (the memory-enough premise,
module documentation). No other response is allowed: no `envStep`, no
read, write, input or output, no callback, no termination; and the
call may not compute for ever (`diverge`, an obligation on the library,
module documentation).

*Type.* The contract gives `malloc`'s type (`mallocTy`), so a call is
checked against it (`ExtDefOK`): a unit that declares `malloc` with an
incompatible type has no definition of it to call (C17 6.2.7p2,
7.1.4p2). -/
def malloc : Contract where
  allowed _ _ args _ _ _ ev := ∃ n : BitVec 64, args = [.mk 64 n] ∧ ∃ p : BitVec 64, ∃ ops,
    ev = .extRet (some (.mk 64 p)) ops ∧
    ((n = 0 ∧ p = 0 ∧ ops = []) ∨ (n ≠ 0 ∧ p ≠ 0 ∧ p.toNat % 16 = 0 ∧ ops = [.alloc p.toNat n.toNat]))
  diverge _ _ _ _ := False
  type := some (0, mallocTy)

/-- **`free`'s contract** (C17 7.22.3.3p2; section 4.7).

`pre`: the argument `p` is a null pointer (its address is 0; "no action
occurs"), or some block `B` among its candidates (`PtrView.blocks`: one,
or two for an ambiguous pointer; each a live shared block, `Mem.ptrView`)
is a block of the environment's heap (kind `.object true .envHeap`), `p` is at its start
(offset 0: its address is `B.base`), and `B` is a live `malloc` block
(`mallocLive`: the last allocation at `B.base` in the trace is a
`malloc` response's, and no `free` of it follows). Provenance decides,
not the address alone (section 4.1, rule 4):
* a pointer whose only candidate is a block one past whose end it
  points designates no byte of it, and so is refused, though its address
  may be the start of a `malloc` block that follows (C17 6.5.6p8); an
  ambiguous pointer at the start of a `malloc` block is accepted through
  its second candidate;
* an interior pointer (`p` at `B.base + i`, `i > 0`) is refused
  (7.22.3.3p2: "does not match a pointer earlier returned");
* a pointer into a block already freed has no candidate (the block is
  dead, `Mem.ptrView`), and so is refused, and so is a block whose last
  announcement was freed (a double free, 7.22.3.3p2: "the space has been
  deallocated by a call to free");
* owner `.envHeap` alone is not enough (every block the environment
  announces has it): a block of another response (a `calloc`'s, or one
  the startup announced) is refused, stricter than C17 and sound
  (section 4.1, rule 1; module documentation).
A call `pre` refuses is the units' undefined behaviour
(`Step.callPreUB`).

*The two views of one argument.* `pre` and `allowed` see the same
argument in different forms, as for every contract (`Contract.pre`
takes `List ArgView`, `Contract.allowed` `List AbiVal`): the call step
(`CallStep.external`, `VerifiedCCSpec/C/Step.lean`) gives `pre` the C
values as `Mem.argViewsAt` presents them, so the pointer is `.ptr p`
with its address and candidates (`Mem.ptrView`), and records in the
pending frame, for `allowed` (`ContractOK`), the ABI values
`ToAbiList` makes of them, so the pointer is `.mk 64 a`, its address
(`ToAbi.ptr`).

`allowed`: for the pointer argument's address `a` (`AbiVal.mk 64 a`),
the call returns with no value (`void`, `extRet none`), with no
operation when `a` is 0, and otherwise with exactly `[.free a]`: the end
of the lifetime of the environment's heap block at `a`
(`Mem.EnvOps.free`). No other response is allowed: no `envStep`, no
other operation, no callback, no termination; and the call may not
compute for ever (`diverge`, an obligation on the library, module
documentation). Whether `a` is a live `malloc` block is
`pre`'s check, which the semantics makes before any response.

*Type.* The contract gives `free`'s type (`freeTy`), checked as
`malloc`'s is. -/
def free : Contract where
  pre _ log args _ := ∃ p, args = [.ptr p] ∧
    (p.addr = some 0 ∨
      ∃ B ∈ p.blocks, p.addr = some B.base ∧ B.kind = .object true .envHeap ∧ mallocLive log B.base = true)
  allowed _ _ args _ _ _ ev := ∃ a : BitVec 64, args = [.mk 64 a] ∧ ∃ ops, ev = .extRet none ops ∧
    ((a = 0 ∧ ops = []) ∨ (a ≠ 0 ∧ ops = [.free a.toNat]))
  diverge _ _ _ _ := False
  type := some (0, freeTy)

end VerifiedCC.C.Libc
