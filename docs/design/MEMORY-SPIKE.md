# The memory-bridge spike (milestone 2)

PLAN.md, *The memory bridge*: before `docs/C-SEMANTICS.md` is frozen, prove
one toy pass end to end down to Kraken, and use the spike to fix the memory
model and the uninitialised-read rule. This note records the decisions and
where each is exercised. The code is under `VerifiedCC/Spike/`.

## The chain

```
Spike source program  ──constprop──▶  Spike program  ──(identity)──▶  same program,      ──codegen──▶  x86-64 (Kraken)
(provenance memory)       ConstProp     (provenance)      Bridge         flat memory (Flat)    CodegenProof
```

* `Sem/Behaviour.lean`: behaviours (termination, divergence, reactive,
  UB after a prefix, environment contract violation after a prefix,
  stuck, permitted fault after a source-producible prefix), `Refines`, and the backward-simulation theorem `BSim.refines`.
* `Spike/ConstProp*.lean`: the pass and its proof (lockstep backward
  simulation).
* `Spike/Bridge.lean`: the memory bridge, isolated: the program text is
  unchanged, only the memory model changes (blocks with provenance → flat
  bytes and a machine stack). Codegen to Kraken then needs no change of
  memory model. Proved: `Spike/Bridge/Proof.lean`, `bridge`; the
  invariant is `StateRel` in `Spike/Bridge/Invariant.lean`.
* `Spike/Codegen.lean`, `Spike/CodegenProof.lean`: the code generator and
  `compile_correct` (backward simulation from flat memory to `Target/X64`),
  with `tiny_correct` showing its hypotheses are satisfiable.
* `Target/Lift.lean` (`Target/X64/Lift.lean` before R2, and `VerifiedCC/Target/Lift.lean` at the spike): Kraken's effect trees as a relation, with access
  permissions checked and faults kept apart from unimplemented
  instructions.

## Decisions

### Provenance: TS 6010 PNVI-ae-udi
Pointer values are `blk b off` (provenance `b`), `addr a` (empty
provenance), or `amb b₁ b₂ i` (an integer-to-pointer cast of an address one
past the end of exposed `b₁` and at the start of exposed `b₂`; the first
use that distinguishes them picks one). Pointer-to-integer conversion
exposes; integer-to-pointer conversion finds exposed live blocks only.

*First use picks one.* Each cast that yields an ambiguous pointer takes a
fresh ambiguity identifier `i` (`Mem.ambNext`); the value carries it, and
copies of the value (whole-pointer loads and stores, assignments) share it.
Memory records the pick (`Mem.ambChoice i`). The uses that tell `b₁` and
`b₂` apart are pointer arithmetic by a nonzero offset (positive picks `b₂`,
negative picks `b₁`) and accesses (only `b₂` can be accessed, so an access
picks `b₂`); they record the pick if none is recorded (`Mem.commit`). Every
operation first interprets a pointer value through `Mem.norm`, which turns
a resolved `amb` into `blk b₁ (size b₁)` or `blk b₂ 0`, so later uses of
the value and of all its copies agree with the first. Comparison and
pointer-to-integer conversion do not tell the blocks apart (both have the
same address) and pick nothing.

*The environment's uses.* The unit's uses pick for every copy; the
environment's accesses pick nothing (`Mem.EnvAccesses` leaves
`ambChoice` unchanged), even when the environment holds a copy of the
pointer. This limits first-use disambiguation at the environment boundary,
deliberately. The environment is seen only through its accesses, which
carry addresses, not provenance. An access to `B` (or to `A`) is
explained equally by an environment that used the copy it was passed
(which in C would pick `B` for every copy, the unit's included) and by
one that cast the integer it received to a pointer of its own: that is
a fresh ambiguity, or `B`'s provenance outright, and it resolves nothing of
the unit's (`amb_recast_sub`). Both candidates are exposed, since `amb`
needs them exposed, so the second environment is always possible. For it
the unit's later `q - 1` is defined, and the trace is the same for both.
A rule that resolved the unit's copies at an environment access would
make that `q - 1` undefined for both environments, so it would excuse a
miscompilation against the second, legitimate one. Not resolving makes
the source defined in the first environment's executions too, which C
leaves undefined. That only adds behaviours the compiler must preserve,
and the theorems are proved with it. The cost is for future
optimisations: none may assume that an environment's access resolved an
ambiguity. `env_write_upper_keeps_amb` (`Spike/SemTests.lean`) checks
this: after a response that writes the first byte of `B`, the unit's
`q - 1` is the last byte of `A`.

*Lifetimes of the candidates.* An unresolved ambiguous pointer is usable
while at least one candidate is alive. `Mem.norm` reads an unresolved
`amb b₁ b₂ i` whose candidates are not both alive as the pointer to the one
that is: one past the end of `b₁` once `b₂` has died, the start of `b₂`
once `b₁` has died (if both have died, one past the end of the dead `b₁`:
dangling). Lifetimes never restart, so this reading is permanent, exactly
as if the use had recorded the pick, and every use agrees: liveness,
comparison, integer conversion, pointer arithmetic (by zero, back into
`b₁`, forward into `b₂`) and dereference all see the same pointer. The
`amb` rules of `Mem` therefore only meet unresolved pointers with both
candidates alive. Checked in `Spike/Examples.lean` (`amb_norm_dead` to
`amb_no_load`): with `B` dead and `A` alive, the pointer is live, converts
to its address, compares equal to one past the end of `A`, steps back into
`A`, and can neither step forward nor be dereferenced.

### Addresses are revealed lazily
Every object has an address (TS 6010), but the semantics chooses it only
when it is first observed: pointer-to-integer conversion, reading a
pointer's representation bytes as integers, passing it to the environment
(exposure closure). The choice is nondeterministic and must be aligned,
nonzero, non-wrapping (one past the end fits), and disjoint from every
revealed block whose lifetime overlaps, and it must be the block's address
in some placement consistent with the comparisons made so far (*One
placement explains every observation*).

*Why:* an address that is never observed never constrains the layout, so
the compiler may keep such objects in registers, merge their slots, or
remove them, and the bridge can choose for every revealed block the
address where the target actually keeps it.

*Disjointness against dead blocks:* a block revealed late must also avoid
blocks that were alive at the same time and revealed earlier, even if they
are now dead (otherwise two simultaneously live objects could have shared
an address, which no machine does). Only lifetimes that overlap matter, so
dead stack slots may be reused.

### Pointer equality never reveals
Equality of pointers into different blocks compares addresses when both are
revealed. Otherwise it is `false` unless the pointers could share an address,
in which case it is unspecified. "Could share" (`Mem.MayAlias`) means that
some consistent placement (`Mem.Consistent`) makes the two addresses equal.
A consistent placement puts every block ever allocated, dead or alive, at
an aligned, nonzero, non-wrapping address, revealed blocks where they are,
blocks whose lifetimes overlap disjoint, and agrees with every comparison
recorded so far. For two unrevealed blocks with nothing recorded this
amounts to one pointer one past the end of its block, the other at the
start of its block, and the first block's size a multiple of 8; so one past
the end of a 1-byte block never equals the start of another (1 and 0
modulo 8). So `&x == &y` can be folded
to `false` and `x` still promoted. Relational comparison of pointers into
different blocks is undefined (C11 6.5.8p5).

*One placement explains every observation.* The result of an unspecified
comparison must be the outcome of some consistent placement
(`Mem.PlaceWith`), and the step records it as a placement constraint
(`Mem.observe`, `Mem.constraints`; every comparison is recorded, which is
harmless for the determined ones). Later comparisons and revelations see
it: `MayAlias` and `PlaceWith` quantify over consistent placements, and
`ValidAddr` (hence `Reveal`) asks that the chosen address be the block's
address in some consistent placement. So comparing one past the end of
`A` with the start of `B` twice, with neither lifetime ending, gives the
same result both times (`ptrEq_repeats`), and a later revelation of `A`
and `B` puts them where the first result says: after a real `ptrEq` step
from two live unrevealed 8-byte objects returns `true`
(`ptrEq_step_true`) and `A` is revealed at 8, `B` can be revealed at 16
but not at 24 (`reveal_B_consistent`, `no_reveal_B_inconsistent`), which
it could have been without the comparison (`reveal_B_without_eq`). Constraints are kept when
a block dies: the placement covers dead blocks, and a block allocated
later never has a lifetime overlapping a dead one, so they never restrict
it, while they remain true facts about what the program observed. In the
bridge the target placement is consistent (`Inv.consistent`; the new
invariant `Inv.cons` says every recorded comparison holds of the target
addresses, as flat comparisons are real), so the source can always follow
the target's comparison results and revelations. `InitRel.unobserved`: the
initial memory records no comparison.

### Bytes and the uninitialised-read rule
Bytes are `undef`, `int v`, or `frag p i` (byte `i` of pointer `p`).
* A character-type read of an indeterminate byte yields an indeterminate
  value. Indeterminate values may be copied and stored (so byte-wise and
  word-wise copies of partly uninitialised objects are defined) but any
  other use — arithmetic, branching, dereferencing, passing to the
  environment, passing to or returning from a function of the unit — is
  undefined (`Val.Indet`; `Step.callArgUB`, `Step.retUB`, as `Step.extUB`
  and `Step.retTopUB` at the boundary). "Copied" means assigned to a local
  variable or stored to memory; argument passing and returning are not
  copies in this sense, although C converts arguments as if by assignment
  (C11 6.5.2.2p4, 6.8.6.4p3). For an uninitialised local variable this is
  the standard's rule: the spike's locals never have their address taken,
  and reading such an automatic object while uninitialised is undefined
  (6.3.2.1p2). For an indeterminate value loaded from memory (an `undef`
  from a character read, or a `mixed` word) C would pass or return an
  indeterminate value, defined if the callee or caller only copies it;
  making that undefined is an explicit restriction of the supported
  source domain (PLAN.md, *Undefined behaviour must be justified*), chosen
  so that the unit's internal calls and the environment boundary treat
  indeterminate values alike. A dangling pointer is not `Val.Indet`: it is
  passed and returned inside the unit as a pointer, and every use of it
  that needs its object is undefined.
* A non-character (word) read containing an indeterminate byte yields a
  partly indeterminate value, `Val.mixed bs`, which carries its eight bytes
  read as integers (integer bytes and the bytes of live pointer fragments,
  whose blocks the read revealed, are kept, the others are indeterminate;
  `Mem.intAByte`; a read as an integer exposes those blocks, a read as a
  pointer does not, *Pointers through bytes*). Like
  an indeterminate value it may only be stored, and storing it as a word
  writes the bytes back unchanged (as a character, its low byte), so a
  word-wise copy of a partly uninitialised object keeps its initialised
  bytes (`word_copy_keeps_byte`: copying a word whose byte 0 is 42 and
  whose other bytes are indeterminate with a 64-bit load and store, then
  reading the copy's byte 0 as a character, gives 42). Any other use is
  undefined. The fragments of a pointer whose object has died are
  indeterminate as integers; so are all eight intact fragments of such a
  pointer read as a 64-bit integer: the load is defined and yields a value
  all of whose bytes are indeterminate (so a word-wise copy of a struct
  holding a dangling pointer is defined), and using the value is
  undefined. Read whole as a pointer, the eight fragments give the
  dangling pointer itself, with its provenance.
* Justification: C11 6.2.6.1 (representations), 6.2.4p6 and 6.7.9p10
  (indeterminate initial values), 6.3.2.1p2, J.2; the rule is a concrete
  choice within the latitude of DR 451 ("wobbly" values), chosen so that
  copies are defined and uses are not.

### Pointers through bytes
The spike follows TS 6010 PNVI-ae-udi here, deliberately:
* a whole-pointer copy (`load .ptr` of the pointer's eight fragments in
  order, then `store .ptr`), like a `memcpy` that moves fragments, keeps
  the provenance (`Decode.ptrWhole`);
* reading a pointer's representation bytes as integers (`load .u8`, or
  `load .i64` of the whole pointer) exposes the pointer's block, exactly as
  a pointer-to-integer cast does (`ExposeFrags`);
* a pointer reassembled from integer bytes (a `load .ptr` of bytes that are
  not one pointer's fragments in order) gets its provenance as by an
  integer-to-pointer cast of the integer they spell (`Decode.ptrInts`,
  `IntToPtr`): the exposed live block containing the address, or the
  user-disambiguation ambiguity between two distinct blocks (one ending
  and one starting there; twenty-first review), or empty provenance;
* that pointer-typed load itself exposes nothing (twentieth review). The
  fragments among its bytes stand for their integer value, so their blocks
  get an address (`RevealFrags`: revealed, not exposed), and the cast
  finds only blocks exposed *before* the load, by a character (or integer)
  read of the representation or a pointer-to-integer cast. Overwriting one
  byte of a stored pointer to an unexposed object and reloading it gives no
  access to the object (`overwrite_reload_no_access`); a byte-wise copy
  through `unsigned char` reads exposes the object first, so its reload
  does (`bytecopy_reload_access`). The same holds when some of the bytes
  are indeterminate (`Decode.ptrIndet`: a partly indeterminate value,
  exposing nothing).

So the provenance a byte-wise copy ends up with need not be the original's.
Example: exposed blocks `A` and `B`, with `B` starting where `A` ends. Copy
`p = &A[size A]` (one past the end) byte by byte through `unsigned char`,
and read the copy back as a pointer `q`. The byte reads expose `A` (already
exposed); `q`'s address is the end of `A` and the start of `B`, so `q` is
ambiguous between them (`amb A B i`), and dereferencing `q` accesses `B`,
which `p` could not. This is permitted: both blocks are exposed, and an
integer-to-pointer cast may yield a pointer to any exposed object at that
address (TS 6010's user-disambiguation rule); a byte-wise copy is
an integer round trip. Once a use picks `B` (the dereference), every later
use of `q` and its copies agrees (*First use picks one*). Only a copy that
moves the pointer whole keeps its provenance exactly.

### Effective types
Not enforced: the compiler must never use type-based aliasing.

### The environment
The unit is open: it calls external functions; while one is in progress,
the environment may call exported functions back; it may read and write the
memory shared with it. Events carry ABI-level values (pointers as
addresses). The environment's accesses to memory are part of its response
events (`extRet v acc`, `callIn f args acc`, with `acc` an ordered list of
`read a v` and `write a v`), so what it observes is in the trace. Reading or writing outside shared memory, or
calling a non-exported function, breaks the contract and the source goes
to `envWrong`: an environment contract violation, not UB of the program
(see *Environment contract violations*).

*Accesses are taken in order* (`Mem.EnvAccesses`, `Mem.EnvBadAccess`):
in list order, each read seeing the memory as left by the earlier writes
of the same response, so an environment that writes a byte and reads it
back is recorded as it happened (`read_after_write`). This is the order on
all three machines (source `Mem.EnvAccesses`, flat `Flat.EnvAccesses`, x86
`X64.Accesses`). A response is a violation only if its first access
outside shared memory comes after reads that each saw the source's byte
(or an indeterminate byte) and writes that each hit shared memory. A read of shared memory that
disagrees with the source's byte before any violation makes the response
impossible for the source: there is no step for it, neither `extRet` nor
`envBad`, so a source execution that chose, say, a different address for
an object whose pointer the environment has just read cannot use the
violation to excuse the rest of the target's trace. Calling a non-exported
function, or with the wrong arity, depends on the event alone and is a
violation whatever the response read. An event is a violation only
where the environment may make it at all (twenty-fourth review): a
return (`extRet`) only to a pending external call, as `Step.extRet`
requires, and a call in (`callIn`) only when the unit is not inside an
internal call, as `Step.callIn` requires; so an unsolicited return, from
the quiescent state say, has no step whatever its accesses
(`unsolicited_extRet_no_step`). The flat machine's reserved-byte
violations (`Flat.EnvBadAccess`) are ordered the same way: the first
access to a reserved byte, after reads that saw the mapped bytes and
writes to mapped bytes; `Flat.EnvWrong` has the same prerequisites.

*Reads choose addresses* (`Mem.ReadOK`). The environment reads a byte as
the unit's character reads do (`ExposeFrags`): a fragment of a live
pointer whose block is unrevealed reveals the block, at an address some
consistent placement gives it and whose byte is the one read, and exposes
it (reading a pointer's representation as integers exposes it). The read
carries the memory after that choice to the rest of the response, and the
sharing closure is taken again after it (the block may now be exposed,
*What reaches the environment*), so later reads of the same pointer's
fragments, and everything after the response, agree with the address the
first read chose. Two reads of one unchanged fragment byte that see 0 and
then 1 are therefore rejected, and cannot excuse a later violation either
(`lone_frag_reads_inconsistent`, `lone_frag_reads_not_envBad`); a single
read of 1 from the low byte of a pointer to an aligned block is rejected
(`lone_frag_read_misaligned`); two reads that agree are accepted
(`lone_frag_reads_consistent`).

*Guessed addresses.* A read of one fragment byte fixes the whole address
of the pointer's block in the source execution, but the trace records only
the byte. An environment that then accesses an address it computed from
bytes it never read (it read the low byte 16 of a pointer and writes
address 16, guessing the other bytes are zero) is inside shared memory in
the source executions that revealed the block at 16 and outside it in
those that revealed it at `0x110`, so the response is both accepted and a
contract violation from the same source state (`guess_write_ok`,
`guess_write_bad`). This is a limit of refinement over these traces, not
of the rules: the source state and the event are the same whichever
address the target used, and a target that put the block at `0x110` and a
private object at 16 does let the environment overwrite that object, so the
source must have the violation for that target, hence for every target.
The theorems' guarantee therefore covers environments whose accesses are
inside shared memory under every placement consistent with what they have
observed, as an environment that reads a whole pointer before using it is
(its eight reads pin the address). An environment that guesses, and is
lucky, is treated as one that broke its contract: in C terms, its access
is undefined in some execution the unspecified placement allows (*Seventh
review*).

*Returning to the environment* (`Step.retTop`, `Step.retOut`). A `return`
from an activation that returns to the environment converts the value to
its ABI bits (`ToAbi`) while the activation's objects are still alive, and
only then ends their lifetimes; the sharing closure is taken after the
unwinding (`retOut`), so a dead object is not shared. Returning the address
of a local object is thus defined: the environment receives a dangling
address, which it may discard (`dangling_return_spike`, `ret_local_top`).
Returning an indeterminate value, including a pointer to an object that
died before the `return`, is undefined (`Step.retTopUB`). Returning into
the unit (`Step.ret`) passes the value on unconverted; returning an
indeterminate or partly indeterminate value into the unit is undefined
(`Step.retUB`; *Bytes and the uninitialised-read rule*).

At every transfer of control to the environment,
everything reachable from the passed values, from the exposed blocks and
from shared memory is shared, and exposed (`ExposeClosure`).

*What reaches the environment* (`Mem.Reachable`, `Mem.ValReach`,
`Mem.WordReach`). Only live blocks are shared. A live block is reachable
when:
* it is exposed. The environment is like other C code under PNVI-ae-udi:
  it may cast any integer to a pointer, and that yields the provenance of
  the exposed live object at that address. So an address that escapes as
  an integer, however disguised (`addr | 7` with the tag stripped by the
  environment, `addr ^ k`, split across words; `tagged_int_escape`), gives
  the environment the object, and so does a pointer-to-integer cast whose
  result never leaves the unit (`exposed_shared_at_call`): exposure is the
  condition, not the route the integer took. Exposure is the PNVI
  condition in the other direction too: a block that was never exposed is
  not found by any integer, whatever its address (`int_root_unexposed`).
  This rule was chosen by the human over two alternatives, tracking which
  integers carry an address, and sharing only through pointers and
  in-range integers with an explicit scope exclusion (ledger decision 7,
  2026-12-12). Its cost: an exposed object is never optimised across an
  external call.
* one of the values crossing the boundary (the external call's arguments,
  the value returned to the environment) is a pointer to it, as read by
  `Mem.norm`. An unresolved ambiguous pointer `amb A B i` designates both
  candidates: the environment's first use may tell them apart either way
  (subtracting one selects `A`, an access selects `B`), so the boundary
  crossing is not a pick, and both are shared (`amb_escape_both`). (Passing
  a pointer also exposes its block, `ToAbi`.)
* a pointer to it is stored whole in shared memory: its eight fragments
  `frag p 0`, ..., `frag p 7`, in order, at eight consecutive bytes of a
  shared live block. Any offset will do, aligned or not (the environment
  may copy bytes as it likes; requiring alignment would only add contract
  violations). A lone fragment, fragments out of order, or fragments of
  different pointers carry no provenance and share nothing through it
  (`lone_fragment_private`, `whole_pointer_reaches`); the integer a word
  spells only designates exposed blocks, reachable anyway. The same rule
  defines the initial sharing (`ExportReach`, `InitRel.closed`).

The closure (`ExposeClosure`) is taken at every transfer of control to the
environment, and again after every environment read (which may expose a
block, *Reads choose addresses*); environment writes store integer bytes
and so never make more blocks reachable.

*Sharing and exposure.* Each block has two flags. `exposed` is TS 6010
exposure: it governs which blocks an integer-to-pointer cast can find, and
a pointer-to-integer cast (or reading a pointer's bytes as integers) sets
it. `shared` says the environment can reach the block (PLAN.md, *Open
semantics*: through exported symbols, escaped pointers, or memory
reachable from either; an exposed address is an escaped pointer, since the
environment can cast); the exposure closure and the initial memory set
it, together with `exposed`, and the environment may access shared blocks
only (`Mem.SharedAt`). The two differ only while the unit runs: a block
the unit exposes is shared from the next transfer of control to the
environment on. The flat machine's reserved-byte rules are unaffected.

On the flat machine the environment behaves as System V code does. It calls
in with a 16-byte-aligned stack pointer of its choice, at or below the
wait-state stack pointer (and, during a pending external call, at or
below the aligned stack pointer `frameBase sp` the call was made at: below
its pad; the callback may push its return address into the call's popped
return slot, twenty-third review); returning hands control back at the wait-state stack
pointer. Whenever it has control it may use the free stack below that
bound: on `callIn` and `extRet` the bytes of `[stackLo, sp)` may hold
anything (the mapping is unchanged), and the response's accesses are
applied after that use of the free stack (`Flat.EnvMem`, then
`Flat.EnvAccesses`; likewise `X64.EnvMem`). Reading or writing reserved
stack bytes (the first such access, in the order above), or calling a
non-exported function or with the wrong arity, is a contract violation
(`Flat.envWrong`), as in the source; a program
access to reserved bytes stays UB (`Flat.wrong`). On x86 the free stack of
an `extRet` ends at the call's `rsp + 8`, so it includes the return slot
the callee popped (twenty-second review); that slot lies below the flat
`sp`, inside the flat machine's free stack.

*Environment-owned memory is outside the supported domain* (twenty-second
review). The source memory holds only the unit's objects: initially its
globals (`InitRel.onlyGlobals`), then its locals. Memory that the
environment owns, such as a live static buffer of its own, has no block.
If the environment passes the integer address of such a buffer to a
callback (`callIn`) or returns it (`extRet`), and the unit casts it to a
pointer and dereferences it, the target accesses the buffer but the source
finds no block (no exposed block at that address, `IntToPtr`), so the
access is undefined and the theorem permits any target behaviour from
there: the guarantee is vacuous for that use. Per PLAN.md (*Undefined
behaviour must be justified*) this is an explicit restriction of the
supported source domain, stated in the docstrings of `spike_correct` and
`spike_no_stuck` and in `docs/TRUST.md`. Supporting it needs a source model
of environment-owned objects (blocks the environment allocates, shared from
their creation), which waits for the external-contract format.

### The initial memory
The initial source memory is exactly the program's globals (`InitRel`):
each declared global has a block of its size holding its initializer,
padded with zero bytes up to the size (static storage is zero-initialised,
C11 6.7.9p10), at its layout address in flat memory. Initializers are
integer bytes and bytes of the address of a symbol plus an offset
(`InitByte`); a symbol is resolved through `genv` (`InitByte.resolve`), so
which block an initializer points to is decided by name, not by the block
identifiers the loader happened to assign; an exported global is
shared and exposed, at its layout address, from the start (memory is
exposed to the environment through exported symbols); `genv` names declared globals only,
injectively, and there are no other blocks. Every global has a positive size
(`InitRel.positive`): a zero-sized global could sit at the start of another
exposed global and become a third candidate for an integer-to-pointer cast
at that address, which `IntToPtr` (one object ending, one starting) does
not resolve. Initially exposure and sharing coincide
(`InitRel.sharedExposed`: the unit has not run). The initial memory is
closed under sharing (`InitRel.closed`): every block reachable through
pointers stored whole in shared memory, transitively, is shared, hence
revealed at its loader address. This is the fixed point `ExposeClosure` reaches at
every transfer of control (its `done` condition with no roots), so the
initial wait state is like any other: the environment can follow an
exported pointer to a private static object before the unit runs, and the
source sees that object's bytes. Conversely, the initial exposure is the least
such set (`InitRel.least`): every exposed block is reachable from an
exported global through pointers stored whole (`ExportReach`), so a private
global that no exported global reaches starts unexposed and an
integer-to-pointer cast cannot find it before the unit has run.
`initRel_chain` checks both directions on an image with an exported
global `g` holding a pointer to a private global `h`, which holds a pointer
to a private global `j`, and an unrelated private global `k`: before the
unit runs, the environment can read `h`'s address out of `g`, `j`'s out of
`h`, and then read `j` (`chain_env_follows`), and reading `k` is a contract
violation that no source response accepts (`chain_env_private`). Every
image of this program, whatever identifiers `genv` assigns, has `g`
pointing to `genv`'s block for `h` and `h` to its block for `j`
(`chain_points_by_symbol`), so an image with the blocks of `h` and `k`
swapped under `g`'s pointer is rejected (`swapped_image_rejected`), and so
is an image leaving `j` unshared (`chain_end_unshared_rejected`). No ambiguity identifier from `ambNext` on has a pick
recorded (`InitRel.ambFresh`), so an integer-to-pointer cast that yields an
ambiguous pointer starts unresolved.

### Environment contract violations
PLAN.md's theorems quantify over environments that keep their contracts.
An LTS may mark states `envBad` (the environment broke its contract), and
an execution reaching one has behaviour `Beh.envBad tr`. For refinement it
is treated like UB (`Beh.Improves`: any target behaviour with prefix `tr`
is permitted, because the theorem says nothing about such environments),
and `BSim` has an `envBad` clause like its `ub` clause (a source that
silently reaches either leaves the target unconstrained, `SilentBad`). But
it is not UB: `Safe S s` says no execution reaches `Beh.ub`, and
`Beh.envBad` executions do not count, so a unit can be safe even though
every unit has executions in which the environment misbehaves. The source
(`State.envWrong`) and the flat machine (`FState.envWrong`) have such
states; x86 has none (the machine cannot tell).

### Objects that cannot be placed
An object that no placement can hold is UB at its allocation: "object too
large to place" (`MemOpUndefined` for `scope`). Allocation succeeds only
if some placement of every block, the new one included, is consistent
(`Mem.Consistent`); that fails when the object is too large for the
address space at all (size `≥ 2^64 - blockAlign`: the lowest valid
address is `blockAlign` and one past the end must be representable,
`scope_too_large`, `scope_largest_fits`), and when the objects alive with
it, the revealed addresses and the recorded comparisons leave no room
(a genuinely exhausted address space).

*Why UB, and not a separate outcome:* PLAN.md (*Undefined behaviour must
be justified*) admits UB that cites the standard or "is listed as an
explicit restriction of the supported source domain". The standard has no
clause for this (C11 5.2.4.1 only bounds the object size an implementation
must support), so it is listed here as a restriction: programs that
allocate objects which cannot be placed are outside the supported domain.
A separate exhaustion behaviour would be a new kind of outcome in
`Sem.Beh` for a case that no compiled program reaches before the target's
own stack check (the flat machine faults first, `scopeFault`; the bridge
uses the target placement, `Inv.consistent`, as the witness).

*No hidden UB at later uses.* Previously `scope` always succeeded, and an
unplaceable object's later pointer-to-integer conversion (or exposure, or
passing to the environment) failed `ValidAddr` and was UB there
(`MemOpUndefined.ptrToInt`). Now, while a consistent placement exists,
revealing a live block always succeeds (`Mem.reveal_of_consistent`).
Allocation establishes one, and the other steps keep it: revelation puts
the block where the witnessing placement does, comparisons are recorded
with an outcome some consistent placement gives (determined outcomes hold
in every consistent placement), deallocation only ends lifetimes (no
existing block is born after it), and the other steps change neither
sizes, addresses, lifetimes nor constraints. Since review 10 this
preservation is proved, as part of source progress (*Source progress*
below: `Mem.WF`, `SInv.step` in `Spike/Progress.lean`). So the remaining
`ptrToInt` UB is for dangling pointers only.

*Objects of size zero.* A `scope` of size `0` is UB too (C11 6.7.6.2p5: a
variable length array's size must be greater than zero; a constant size
of zero is a constraint violation, 6.7.6.2p1). Before review 10 it had no
step at all (neither `Step.scope`, which needs `0 < n`, nor `memUB`), so
the source was stuck there; code generation rejects it in any case.
`scope_zero_only_ub` checks the rule (mutation `lang-scope-zero`).

### Conditions

`if` and `while` test their controlling expression with `evalCond`
(`Spike/Lang.lean`): an integer is true when nonzero; a pointer is true
when it compares unequal to the null pointer (C11 6.8.4.1p2, 6.8.5p4,
6.3.2.3p3), as `Mem.ptrTruth` gives it, on the pointer as memory reads it
(`norm`). A pointer with provenance into a live object (one past the end
included, and an unresolved ambiguous pointer whose candidates are alive)
is true; a pointer with empty provenance is null exactly when its address
is `0`; a pointer to an object whose lifetime has ended is indeterminate,
and branching on it is UB (C11 6.2.4p2), as are `undef` and `mixed`
values (`Step.condUB`). This is the comparison against null of
`Mem.PtrEq`: `Mem.ptrTruth_ptrEq` (`Spike/Progress.lean`) proves that, in
a memory with a consistent placement, `PtrEq m p (.addr 0) r` holds
exactly when `ptrTruth m p = some (!r)` (both need a live pointer, and no
consistent placement puts a block at address `0`). Testing a condition
records nothing and resolves no ambiguity: the result does not depend on
the placement. The flat machine and the generated code already test the
64-bit value for zero (`test rax, rax`), and a pointer's value there is its
target address, which is nonzero for a placed block (`evalCond_rel` in
`Bridge/Proof.lean`), so only the source changed. Before review 10,
`evalInt` rejected every pointer condition, and the UB excused any target
branch.

### Source progress

`Refines` permits a target behaviour `.stuck tr` when the source has the
same behaviour, so it only rules out unexpected stuck target states if the
source has none (PLAN.md, *Requirements on the lifting*). `Spike.no_stuck`
(`Spike/Progress.lean`) proves that no execution of the source from a
well-formed initial memory gets stuck, and `spike_no_stuck`
(`Spike/EndToEnd.lean`) turns this into the end-to-end statement: every
machine behaviour is permitted by a source behaviour that is not `.stuck`,
so a stuck machine is only possible after a prefix after which the source
reaches UB or the environment breaks its contract.

The invariant `SInv` has two parts.

* `Mem.WF`: every block is below `next`, live blocks have not died, live
  blocks have a positive size (`WF.pos`, twenty-first review; a scope
  allocates a positive size, `Step.scope`, and every global has one,
  `InitRel.positive`), and some placement is consistent. The bridge's `Inv` implies it at the
  initial state (`initRel_wf`). Every memory operation keeps it
  (`Mem.Pres`): steps that change only contents, flags or ambiguity
  choices keep the same placement (`Mem.Shape`); revelation moves to the
  placement that witnessed the address; a comparison's outcome is that of
  some consistent placement (`Mem.ptrEq_place`); allocation requires one;
  deallocation of a live block only ends a lifetime.
* `ScopesOK`: the blocks that the current activation and the suspended
  ones free when leaving their scopes (`Cont.scopes`, `stkScopes`) are
  distinct and alive. `freeAll` frees whatever block it is given, and
  freeing a dead block again would move its death later and could make a
  consistent placement inconsistent; the invariant rules that out.

From `Mem.WF` the source's choices always exist: an integer-to-pointer
cast has a result (`Mem.intToPtr_exists`: two live blocks are disjoint in
a consistent placement), revelation succeeds (`reveal_of_consistent`), and
the sharing closure exists (`Mem.exposeClosure_exists`, by well-founded
recursion on the number of unshared blocks). Every other rule has a UB
counterpart that holds when it does not apply (`progress`). States where
the environment has control always have a step: the environment may break
its contract (a call of an unexported function, or with the wrong arity,
is `Step.envBad`), and a pending external call may return. Since the
twenty-fourth review a call in is a violation only outside an internal
call, so the invariant `SInv` of a `wait` state also says the unit is not
inside one (every `wait` state is reached by `ext`, which pushes a
pending frame, or by `retOut`, which requires it). The only stuck
source construct found was a `scope` of size zero, now UB.

### Finite stack
The flat machine's stack grows down from `sp₀` to `stackLo`; an object
that would reach below `stackLo` probes the guard and faults. A fault is a
permitted target behaviour only after a trace the source can also produce
(`Beh.Improves`).

Each call reserves the compiled function's frame (`Layout.overhead f`
bytes: return address, saved registers, spills) below the 16-byte-aligned
stack pointer, `frameBase sp - overhead f`, and faults (`callFault`,
`callInFault`) if that reaches the guard. These bytes, and the alignment
pad of a pending external call (`[frameBase sp, sp)`, between its stack
pointer and the aligned one the call is made at; the 16 bytes below `sp`
until the twenty-third review, which freed the call's return slot for the
callee to pop and reuse), are reserved for the
code generator: a program load or store touching them is undefined
(`Flat.wrong`). The bridge shows that they never hold a live object.

## Exercised by the spike (PLAN.md list)

| Requirement | Where | Checked trace (`Spike/Examples.lean`) |
|---|---|---|
| returning an exposed `uintptr_t` | `ptrToInt` then `ret`/`retOut` | `exposed_spike`, `exposed_flat` |
| copying a pointer through bytes | `Mem.Decode` (`ptrInts`, fragment exposure) | `bytecopy_spike` |
| reusing a dead stack slot | `scope` in a loop; lifetimes in `ValidAddr`, `Overlap` | `reuse_spike`, `reuse_flat` |
| re-entering the unit through a callback | `callIn` while `ext` is pending | `callback_spike`, `callback_flat` |
| observable NaN bits | `fop` within `FloatModel.Permitted`; constprop folds with `FloatModel.eval` | `nan_spike_a`, `nan_spike_b`, `nan_folded`, `nan_flat_b` |

The traces are built step by step from the rules (`Star`), so a semantics
that lost one of these behaviours would break them; `not_mayAlias_one_byte`
and `ptrEq_one_byte` check the placement condition on pointer equality.

Mutation checks (PLAN.md, *Validation*): `scripts/mutation-check.sh`
applies deliberate changes to the definitions of `Spike/Mem.lean`,
`Spike/Lang.lean` and `Target/X64/Machine.lean`, one at a time in a scratch copy,
and checks that a named regression test rejects each. The tests it names
live in `Spike/SemTests.lean` and `Spike/TargetTests.lean`, which import
only the definitions (the bridge proofs reject most source mutations
first, so a test behind them is never reached), and in
`CodegenProof/Guard.lean`. The mutations and results are in
[MUTATIONS.md](MUTATIONS.md).

## Findings so far

* `BSim` needed an explicit UB clause (a target state both final and UB
  slipped through), a "both stuck" disjunct (states with no rule, such as
  exhausted address space, are stuck on both sides), and a fault disjunct.
* Memory views in events cannot work against flat memory (the target does
  not know what is exposed); reads on response events can.
* `scope` with size 0 had a flat rule but no source rule; the flat rule now
  needs a positive size too.
* The initial-state relation must require every pointer fragment in the
  initial image to name an existing block, in bounds or one past the end.
  Without it there are counterexamples: a fragment naming a block that is
  only allocated later lets flat memory return an address the source can
  never reveal; a fragment with offset `2^64` compares equal in flat
  memory but not in the source. A real loader only emits such pointers.
* Releasing a scope must leave no live block in the freed region; this
  relies on alignment (padding cannot hold a block start) and on size-0
  blocks never lying strictly inside the stack.
* Frames at function boundaries (overhead, environment-chosen stack
  pointer, environment use of the free stack, reserved bytes) needed these
  extra conditions, each met by a real process:
  * frame overheads are multiples of 8 (otherwise `scope` objects in the
    callee are misaligned, and a revealed address is one the source cannot
    choose);
  * `stackLo ≤ sp₀`, and no initial object lies within 16 bytes below
    `stackLo` (the guard page): an external call made with the stack nearly
    exhausted has its reserved pad partly below `stackLo`, and an object
    there that the environment legitimately reads would make the flat
    machine go wrong where the source does not;
  * a callback during an external call must start below that call's pad
    (`envTop`, `frameBase sp`; its frame may cover the call's return slot,
    which is not reserved since the twenty-third review). With `sp' ≤ sp` only, a callee with 8 bytes of overhead
    would place a `scope` object inside the pad, and a store to it would be
    undefined on the flat machine but defined in the source.
* The invariant keeps live blocks out of `[stackLo - 16, sp)` and out of
  each activation's frame overhead (`ContRel.stop`), and records that an
  activation called in from a pending external call lies below that call's
  pad (`PadOK`). New live blocks only appear below the current stack
  pointer (`MemLe.back`).

* Floating point stops at flat memory: Kraken has no scalar SSE, so the
  code generator rejects `fop`, and the NaN-bits requirement is exercised
  in the constprop and bridge steps only (decided by the human, ledger
  decision 4). It reaches the target with the floats slice, once Kraken
  has SSE (`lean-verified-asm` milestone 3).
* The permitted NaN results come from a toy model, `nanFM` (Examples.lean),
  which admits the fixture payloads by definition. PLAN.md requires them to
  be those `lean-x86-float`'s C view allows, which doesn't exist yet. So
  this part of the NaN item is **blocked**: the folded result (`nanA` for
  `0.0 / 0.0`) must be re-checked against the C view once it lands
  (requested in kim-em/lean-x86-float#6). The compiled fixtures prove only
  that the bits `nanFM` selects are preserved exactly.

Review of the spike (PR #6):

* `MayAlias` admitted equality of one past the end of a block and the start
  of another whatever the sizes; with 8-byte alignment that is impossible
  when the first size is not a multiple of 8, so refinement accepted a
  comparison result no placement produces. It now asks for a valid
  placement; the bridge shows the target's own placement is one.
* An ambiguous pointer did not remember which block its first
  distinguishing use picked, so a copy could later pick the other one. Casts
  now allocate an ambiguity identifier, and memory records the pick
  (`Mem.ambChoice`, `Mem.norm`). The bridge is unaffected beyond plumbing:
  both readings of an ambiguous pointer have the same target address.
* A 64-bit integer load of the eight intact fragments of a dangling
  pointer had no `Decode` rule, so the load itself was undefined, against
  the uninitialised-read rule (copies defined, uses not). It now yields an
  indeterminate value.
* `InitRel` did not tie the initial memory to `P.globals`: an empty memory
  satisfied it for every program, so a declared global could be missing,
  wrongly initialised, or unexposed although exported (making a legitimate
  environment read source UB). It now pins the memory to the globals
  (*The initial memory*); `initRel_example` has one exported global.
* Environment contract violations were source UB (`wrong`), so every unit
  had UB behaviours (an environment calling an unknown function from the
  initial state), and a safety statement over the semantics would hold for
  no unit. They are now a separate behaviour, `Beh.envBad`, permitted like
  UB in refinement but not counted by `Safe`.

Second review of the spike (PR #6):

* `EnvViolation` classed a whole response as a contract violation as soon
  as one access lay outside exposed memory, ignoring earlier reads that
  disagreed with the source's memory. A source execution that put an
  object at another address than the one the environment read through an
  exported pointer could then use the violation to excuse the rest of the
  target's trace. Accesses are now taken in order (*Accesses are taken in
  order*, `Mem.EnvBadAccess`; the flat machine's reserved-byte violations
  likewise, `Flat.EnvBadAccess`). `envBad_after_match` and
  `no_step_after_mismatch` check both sides of the rule.
* `InitRel` exposed the exported globals but not the objects their
  initializers point to, so the environment could follow an exported
  pointer to a private static object before the unit ran while the source
  classed the read as a violation. `InitRel.closed` now requires the
  initial memory to be closed under exposure (*The initial memory*);
  `initRel_example` and `tiny_initRel` have no pointers in initializers,
  so it holds trivially there.
* An unresolved `amb A B i` whose `B` had died while `A` was alive was
  dangling for liveness, comparison, integer conversion and adding zero,
  but subtracting one committed it to `A` and made every copy usable
  again. `Mem.norm` now reads such a pointer as one past the end of the
  candidate still alive (*Lifetimes of the candidates*), so all uses
  agree.

Third review of the spike (PR #6):

* `PtrEq.unknownMay` let one past the end of an unrevealed 8-byte block
  compare equal to the start of another and then, with neither pointer
  nor lifetime changed, unequal; and the first result did not constrain a
  later `Reveal`. Refinement thus accepted traces that no single placement
  produces. Comparison outcomes are now recorded as placement constraints
  and every later comparison and revelation must be explained by one
  consistent placement of all blocks (*One placement explains every
  observation*; `ptrEq_repeats`). The bridge's invariant gains `Inv.cons`
  (recorded comparisons hold of the target addresses), and `InitRel`
  gains `unobserved`.
* `InitRel` admitted zero-sized globals. One at the start of another
  exposed global, with a third exposed object ending at that address, let
  `IntToPtr.two` pick the ending object and the zero-sized one, so a load
  that the two-candidate rule resolves to the nonempty global was UB.
  Globals must now have a positive size (`InitRel.positive`).
* `InitRel` required the exported globals to be exposed and exposure to be
  closed, but allowed more: an unexported global with no pointer to it
  could start exposed at its loader address, and `IntToPtr` could then give
  provenance to a guessed address before the unit ran. The initial exposure
  is now the least closed set containing the exported globals
  (`InitRel.least`, `ExportReach`).
* The environment's accesses were checked against the PNVI `exposed` flag,
  which a local pointer-to-integer cast sets: after casting a stack
  object's address to an integer and calling an external function without
  passing it, the environment could legitimately access the object by
  guessing its address. Blocks now carry a separate `shared` flag
  (*Sharing and exposure*; the fifth review shares every exposed block at
  each transfer of control); the bridge needed no new invariant (the
  source has more violations, never fewer steps).
* Responses carried the environment's reads (checked against the memory
  before its writes) and its writes separately, so an environment that
  wrote a byte and read it back before returning could be recorded neither
  by the source nor by the target. Responses now carry one ordered list of
  accesses on all three machines (*Accesses are taken in order*); the
  free-stack use comes first on the flat and x86 machines. This changes the
  x86 event format and `X64.EnvMem` (human review; `docs/TARGET-SEMANTICS.md`):
  `ReadsOK` and `ApplyWrites` are replaced by `X64.Accesses`.

Fourth review of the spike (PR #6):

* An unresolved `amb A B i` passed to the environment shared only `B`, so
  an environment that subtracted one from the address it received and read
  `A`'s last byte was classed as a contract violation, excusing the rest of
  the target's trace. Both candidates are now shared (*What reaches the
  environment*; `amb_escape_both`).
* `Mem.Reachable` (and `ExportReach` for the initial memory) shared a
  block through any single fragment of a pointer to it in shared memory,
  even one byte left after the other seven were overwritten, so the
  environment could access a guessed address legitimately although no
  usable address had escaped. Sharing through memory now needs the
  pointer's eight fragments in order at consecutive bytes (*What reaches
  the environment*). `InitRel.closed` is weaker and `InitRel.least`
  stronger accordingly (a change to `bridge`'s and `spike_correct`'s
  hypotheses; both examples satisfy them unchanged).
* Only pointers were roots of the sharing closure (`ptrsOf` dropped
  integers), and only pointer fragments were followed in shared memory.
  A unit that cast a private object's address to `uintptr_t` and passed
  the integer to an external function, which cast it back and read the
  object, was classed as having an environment that broke its contract,
  excusing the rest of the target's trace. Integers crossing the boundary
  (arguments, return values to the environment, words of shared memory)
  now share the exposed live blocks whose range, one past the end
  included, contains them (*What reaches the environment*;
  `int_escape_shares`; replaced by the exposed roots in the fifth
  review). The closure's roots are now the values themselves
  (`ExposeClosure vs`). The bridge needed no new invariant: such blocks
  are already revealed, at their target address. `InitRel.closed` now
  also covers integers in shared initial memory, which it does for free
  (initially an exposed block is shared, `InitRel.sharedExposed`).
* `Step.scope` succeeded for any positive size, even `2^64`, for which no
  placement exists; the object's later pointer-to-integer conversion then
  failed `ValidAddr` and was UB at that use, an undocumented UB case.
  Allocation now requires a consistent placement of every block, the new
  one included, and is otherwise the explicit, documented UB "object too
  large to place", a restriction of the supported source domain (*Objects
  that cannot be placed*). The bridge uses the target placement as the
  witness; when the flat machine faults on the stack check, the source
  either allocates or is UB. ConstProp passes the new UB through.
* `ptrEq_repeats` started from a memory built with `Mem.observe` directly,
  so no test checked that `Step.ptrEq` records the outcome or that a later
  `Reveal` must obey it. `ptrEq_step_true` takes the step from two live
  unrevealed objects, and `no_reveal_B_inconsistent`,
  `reveal_B_consistent` and `reveal_B_without_eq` check the revelations
  it allows and rejects. (Test only; no semantic change.)

Fifth review of the spike (PR #6):

* `ReadOK` treated a fragment of an unrevealed live pointer as an
  indeterminate byte, so an environment could read 0 and then 1 from the
  same unchanged byte (1 cannot even be the low byte of an aligned
  pointer), and `EnvBadAccess` could accept such reads before excusing a
  later access. An environment read of a live pointer's fragment now
  reveals and exposes the pointer's block at an address consistent with
  the byte read, and the response carries that choice
  (`Mem.ReadOK m a v m'`, *Reads choose addresses*). The bridge chooses
  the target address (`Inv.readOK`).
* `IntEscape` shared only the blocks whose range contained an integer
  crossing the boundary, so a tagged address (`addr | 7`) that the
  environment untagged and dereferenced was classed as a contract
  violation. Following PNVI-ae-udi, every exposed live block is now
  reachable by the environment at each transfer of control, whatever
  crosses the boundary (*What reaches the environment*; `IntEscape` is
  gone, and integers designate nothing beyond the exposed blocks). This
  reverses the third review's "exposure is not sharing" for transfers of
  control: a unit that casts a stack object's address to an integer and
  then calls an external function has given the environment the object.
  The bridge needed no new invariant (exposed blocks are revealed at their
  target addresses).
* `InitRel` allowed a pick to be recorded for an ambiguity identifier not
  yet allocated, so the first cast to use it would start resolved.
  `InitRel.ambFresh` requires the identifiers from `ambNext` on to be
  unassigned (a new hypothesis of `bridge` and `spike_correct`). That the
  steps keep every identifier from `ambNext` on unassigned (`commit` only
  records picks for identifiers of existing ambiguous pointers, all below
  `ambNext`) is argued, not proved.
* A word-wise copy (`load .i64`, `store .i64`) of a partly uninitialised
  word made every destination byte indeterminate, so a character read of
  an initialised byte of the copy no longer saw its value. Word reads with
  an indeterminate byte now yield `Val.mixed`, which stores back byte for
  byte (*Bytes and the uninitialised-read rule*; `word_copy_keeps_byte`).
  The bridge relates such a value to the flat word with related bytes.
* No test checked the initial image with a pointer chain. `initRel_chain`,
  `chain_env_follows` and `chain_env_private` do (*The initial memory*).

Sixth review of the spike (PR #6):

* `InitRel.declared` copied the bytes of `Global.init`, including the raw
  block identifiers of pointer fragments, into the initial memory, while
  `genv` could assign those identifiers to any declared globals. Swapping
  the blocks of `h` and `k` in the chain fixture admitted an image in which
  `g` points to `k`. Initializers now name pointer targets by symbol
  (`InitByte.sym name off i`, byte `i` of the address of `name` plus
  `off`), and `declared` requires each byte of the block to be the
  initializer byte resolved through `genv` (`InitByte.resolve`).
  `Global.init` is now a `List InitByte` (integer bytes and symbol bytes;
  indeterminate initializer bytes are gone: static storage is never
  indeterminate, C11 6.7.9p10). This changes `bridge`'s and
  `spike_correct`'s hypothesis `InitRel`; `initRel_example` and
  `tiny_initRel` are unchanged. `chain_points_by_symbol` and
  `swapped_image_rejected` check it.
* `PtrAdd.addrZero` let null plus zero step normally. C11 6.5.6p8 defines
  `p + 0` only for a pointer into or one past an array object, which a
  pointer with empty provenance (null or not) is not, so the rule is gone:
  adding anything to an `addr` pointer, zero included, is UB
  (`addr_add_no_result`, `addr_add_zero_ub`; null: `null_add_zero_ub`,
  `null_cast_then_add`; non-null: `addr_add_zero`). The bridge lost one
  case (the source has fewer normal steps).
* `lone_frag_reads_inconsistent` and `lone_frag_reads_not_envBad` used 1 for
  the second read, which no single read can see, so they did not show that
  the pair is what is rejected. They now read 16 and then 24, each feasible
  on its own (`lone_frag_read_at`, `lone_frag_read_16`,
  `lone_frag_read_24`), and the pair is rejected both as a normal response
  and before a later access outside shared memory, which is a violation
  after one feasible read (`lone_frag_read_then_bad`). (Test only.)
* The chain fixture had one pointer edge, and `chain_env_follows` read `g`
  first. It now has two (`g → h → j`), the environment follows both, and an
  image leaving `j` unshared is rejected by `InitRel` itself, before any
  environment read (`chain_end_unshared_rejected`). (Test only.)
* `scope_too_large` proved only the UB predicate. `scope_too_large_only_ub`
  shows the normal `scope` rule has no successor for the unplaceable size
  (every step goes to `wrong`), `scope_too_large_step` that the UB step is
  taken, and `scope_largest_step` and `scope_largest_not_ub` that a size
  that fits steps normally and is not UB. (Test only.)

Seventh review of the spike (PR #6):

* With the lone fragment of `loneFragBlk`, the response `[read 8 16,
  write 16 7]` is both valid (the read revealed block 1 at 16, and the
  write hits it) and a contract violation (the read revealed it at `0x110`,
  with the same low byte, and the write misses), so `Beh.Improves` can use
  the violation to excuse the continuation of a target that put block 1 at
  16. Not fixed, and not fixable by changing which source derivations
  exist: the source state and the event are the same for a target that put
  block 1 at 16 and one that put it at `0x110` (with, say, a private object
  at 16, or reserved stack bytes there; the environment chooses the stack
  pointer it calls in with, so the same source state is reached with both
  layouts). The second target really lets the environment overwrite the
  private object (or its own frame), so the source must have the violation
  from that state (the bridge, `Inv.envAccess` and `Inv.envBadAccess`, uses
  it); then the first target can use it too. The suggested rules (a
  violation only when the access is outside shared memory under every
  placement consistent with the constraints, or only when no derivation of
  the prefix accepts it) remove that violation, and so make `bridge` and
  `spike_correct` false for the second target. Making the read's address
  choice deterministic for a placement fixed earlier (at allocation, say)
  only moves the choice: the source still has one execution with each
  placement, and `Beh.Improves` may still pick the one that disagrees with
  the target. The guarantee
  is stated instead (*Guessed addresses*): it covers environments whose
  accesses are inside shared memory under every placement consistent with
  what they observed. `guess_write_ok` and `guess_write_bad` check that
  both derivations exist. A semantics that accepted such a response only
  when no derivation is a violation (and otherwise only the violation)
  would give the same guarantee with a single outcome per response; that
  is left to a human decision.
* An exported function returning the address of a local object (`return
  x;` inside `x`'s scope) went wrong: `Step.ret` ended the object's
  lifetime before `retOut` converted the pointer, and `ToAbi` of a dead
  pointer has no result, so `retOutUB` made the source UB even if the
  caller discarded the result. `Step.ret` is now for returns into the unit
  only; a return to the environment (`Step.retTop`) converts the value
  while the objects are alive, then ends their lifetimes, and `retOut`
  takes the sharing closure after the unwinding (*Returning to the
  environment*; `Step.retTopUB` for an indeterminate value).
  `dangling_return_spike` checks the trace `callIn main, retOut 0x1FE8`
  and that the dead object is not shared; `ret_local_top` checks the step.
  The bridge converts with the target address before freeing the frame;
  constant propagation passes the new rules through. The closure's root is
  now the converted integer, not the pointer: every block a pointer
  designates is exposed by then (`ToAbi` exposes its block; both
  candidates of an ambiguous pointer were exposed when it was cast), so
  the shared set is unchanged under the current rule that exposed blocks
  are shared at handoffs (argued, not proved; if that rule changes, the
  pointer must stay a root).
* No test checked the ambiguity invariant across copies. `amb_cast_copy`
  casts 16, the end of `A` and the start of `B` (both live and exposed),
  and copies the result; `amb_deref` dereferences one copy, picking `B`;
  `amb_copy_sub_only_ub` shows that subtracting one through the other copy
  then has no normal successor; `amb_recast_sub` shows that a second cast
  of 16 is a fresh ambiguity and subtracting one from it picks `A`
  (`Spike/SemTests.lean`; mutations `mem-commit`, `mem-bumpamb`, and
  `lang-ret-order` for the return rule). (Test only.)

Ninth review of the spike (PR #6):

* `Step.call` accepted an indeterminate (`undef`) or partly indeterminate
  (`mixed`) argument, so `f(u)` with `u` uninitialised returned normally
  when `f` ignored its parameter, and `Step.ret` passed such a result to a
  caller in the unit, although the uninitialised-read rule allows only
  copies and stores, and the same values were already undefined at the
  environment boundary (`extUB`, `retTopUB`). Decision: argument passing
  and returning into the unit are uses, not copies, so both are now
  undefined (*Bytes and the uninitialised-read rule*, for the
  justification and the part that is a source-domain restriction).
  `Val.Indet` (in `Spike/Lang.lean`) is `undef` or `mixed`; `Step.call`
  gains the premise `∀ v ∈ vs, ¬ v.Indet` and the new `Step.callArgUB`
  goes to `wrong` when some argument value is `Val.Indet`; `Step.ret`
  gains `¬ v.Indet` and the new `Step.retUB` goes to `wrong` when the value
  returned into the unit is `Val.Indet`. Assignment and stores are
  unchanged. Constant propagation passes the new premises and rules
  through (the transformed arguments evaluate to the same values); the
  bridge, where the flat machine has no indeterminate values, matches the
  flat call or return with source UB (`callArgUB`, `retUB`) when a value is
  `Val.Indet`. `call_undef_arg_only_ub`, `call_undef_arg_ub`,
  `call_int_arg_steps`, `ret_mixed_only_ub` and `copy_undef_defined`
  (`Spike/SemTests.lean`) check the rules; mutations `lang-call-indet` and
  `lang-ret-indet`.

Tenth review of the spike (PR #6):

* `spike_correct` concludes only `Refines`, and `Beh.Improves` accepts a
  target `.stuck tr` matched by an equal source behaviour, although the
  source has neither UB nor an environment violation there; PLAN.md
  (*Requirements on the lifting*) requires a no-unexpected-stuck
  guarantee. Decision: prove source progress and derive the end-to-end
  corollary (*Source progress*). `Spike.no_stuck` (`Spike/Progress.lean`):
  from a well-formed initial memory, no source execution is `.stuck`.
  `spike_no_stuck` (`Spike/EndToEnd.lean`), under the hypotheses of
  `spike_correct`: every machine behaviour is improved by a source
  behaviour that is not `.stuck`, and a machine `.stuck tr` implies
  `BadAfter` the source for a prefix of `tr`. The one genuinely stuck
  source construct, `scope` of size `0`, is now UB (`MemOpUndefined`,
  C11 6.7.6.2p5; *Objects that cannot be placed*); the bridge, which used
  to match it with a stuck source, now matches it with UB. The
  preservation of a consistent placement, argued before, is now proved.
  Mutations `lang-scope-zero` (SemTests `scope_zero_only_ub`) and
  `lang-no-retout-ub` (Progress `progress`).
* Branching on a live pointer (`if (p)` with `p = &local`) was UB:
  `Step.iteT` and friends used `evalInt`, which rejects pointers, while
  C11 6.8.4.1 allows pointer conditions and code generation compiles them,
  so the UB excused a wrong target branch. Decision: implement pointer
  truth (*Conditions*). `evalCond` and `Mem.ptrTruth` (`Spike/Lang.lean`)
  replace `evalInt` in `iteT`, `iteF`, `loopT`, `loopF` and `condUB` (the
  rules now take `evalCond env m c = some true` / `some false` / `none`);
  `Mem.ptrTruth_ptrEq` proves it agrees with `== NULL`. The flat machine
  and code generation were already right; the bridge proves the
  correspondence (`evalCond_rel`), constant propagation passes it through
  (`evalCond_simp`). `ite_live_ptr_only_true`, `ite_null_only_false` and
  `loop_dangling_ptr_only_ub` (`Spike/SemTests.lean`) check it; mutations
  `lang-ptrcond-ub`, `lang-ptrcond-null`, `lang-ptrcond-dangling`.

Twelfth review of the spike (PR #6), source side:

* When an external function dereferences the ambiguous pointer it was
  passed, C (first use picks one) selects the upper block for every copy,
  but `EnvAccesses` leaves `ambChoice` unchanged, so after a foreign write
  to `B` the unit could still subtract one from its copy and select `A`.
  Decision: keep it, and state the limit (*First use picks one*, *The
  environment's uses*; `spike_correct`'s docstring). Under PNVI-ae-udi,
  committing at environment accesses is unsound for the guarantee wanted.
  The trace carries addresses only, and every such access is also made by
  an environment that cast the received integer itself. For that
  environment the unit's later `q - 1` is defined, so making it undefined
  would excuse a miscompilation against a legitimate environment. Not
  committing defines a behaviour C leaves undefined (for the environment
  that did use the copy), which only strengthens what the compiler must
  preserve. No definition or theorem changed. New test:
  `env_write_upper_keeps_amb` (`Spike/SemTests.lean`). The extRet
  response writes address 16, the start of `B`, and `q - 1` then steps
  normally to the last byte of `A`, pinning the decision: a change that made
  environment accesses commit would break it. There is no mutation for
  it: committing at an environment access is not a small textual change
  of `EnvAccesses`. The argument that committing would weaken the theorem
  is argued, not proved.
* The ninth review's mutations `lang-call-indet` and `lang-ret-indet`
  deleted a constructor argument, so their named tests failed on the
  changed arity ("too many variable names provided", unknown `hdet`), not
  on the meaning. They now weaken the premise in place, to
  `∀ v ∈ vs, True` and `True`. Every source-side mutation (`mem-*`,
  `lang-*`) was run with `--keep` and its failure inspected; the kind of
  failure is recorded per mutation in `docs/design/MUTATIONS.md`.

Twentieth review of the spike, source side:

* A pointer-typed load of bytes that were not one pointer's fragments in
  order (`Decode.ptrInts`) exposed the blocks of the fragments among them
  (`ExposeFrags`) before the integer-to-pointer conversion, so storing one
  byte over a stored pointer to an unexposed object, without reading the
  representation, and reloading it as a pointer gave a usable pointer to
  that object. TS 6010 PNVI-ae-udi exposes an object when its address is
  cast to an integer or its representation bytes are read as integers,
  before the reassembled pointer is formed, not as a side effect of
  forming it. Decision: the pointer-typed load only reveals the fragments'
  blocks (`Mem.RevealPtr`, `Mem.RevealFrags`, new in `Spike/Mem.lean`:
  `Reveal` without `Expose`), so the bytes have their integer value and
  the cast finds only blocks exposed before the load. Definition changes
  (human review): `Decode.ptrInts` takes `RevealFrags` instead of
  `ExposeFrags`; `Decode.indet` is now for non-pointer chunks only
  (premise `c ≠ .ptr`, was `c = .ptr → wholePtr bs = none`), and the new
  `Decode.ptrIndet` covers a pointer-typed load of non-whole bytes some of
  which are indeterminate, with the same `mixed` value as before but
  revealing instead of exposing (the old `indet` had the same exposure
  side effect). Character and integer reads still expose (`ExposeFrags`),
  so the byte-wise copy fixtures keep their provenance:
  `bytecopy_spike` (`Spike/Examples.lean`), and p05/p06 of
  `Spike/WitnessProbes.lean`, whose verdicts are unchanged (their copies
  read the bytes as characters, then reload integer bytes). The bridge
  reveals the fragments' blocks at their target addresses
  (`Inv.reveal_exists`, `Inv.revealPtr_exists`,
  `Inv.revealFrags_exists`, `Bridge/Ops.lean`) for pointer-typed loads;
  `decode_pres` (`Spike/Progress.lean`) covers the new rules. New tests
  (`Spike/SemTests.lean`): `overwrite_reload_no_access` (byte 0 of a
  stored `&X`, `X` revealed at `0x1000` and unexposed, overwritten by 4
  and reloaded: every access through the result is undefined, although
  `0x1004` is inside `X`) and `bytecopy_reload_access` (the same pointer
  copied byte by byte through `unsigned char` reads and writes, then
  reloaded: `&X`, and `X` can be read through it). Mutation
  `mem-ptrload-exposes` (`RevealPtr` takes `Expose` instead of
  `Reveal`).

Twenty-first review of the spike, source side:

* With one live exposed zero-size block at address 8, `IntToPtr.one`
  (the block is the unique candidate) and `IntToPtr.two` (the same block
  as both candidates: it ends and starts at 8) both applied, so casting 8
  could give `.amb b b`, an ambiguity of a block with itself. Decision:
  `IntToPtr.two` requires distinct candidates (premise `b₁ ≠ b₂`, new),
  and `Mem.WF` (`Spike/Progress.lean`) has a new field `pos`: every live
  block has a positive size. That is consistent with the rest: `Step.scope`
  allocates only a positive size (`0 < n`; a zero-size scope is UB), so
  `alloc_pres` now takes `0 < n`; and the initial memory holds only the
  globals, each of positive size (`InitRel.positive`, `declared`,
  `onlyGlobals`, `onlyDeclared`), which `initRel_wf` (`EndToEnd.lean`)
  now uses. Every other memory operation keeps sizes and only ends
  lifetimes. `intToPtr_exists` (`Progress.lean`) and
  `Inv.intToPtr_exists` (`Bridge/Ptr.lean`) already built `two` from two
  distinct candidates; they now pass the distinctness on. The verdicts of
  `spike_no_stuck`, the bridge and `Spike/WitnessProbes.lean` are
  unchanged (the probes' ambiguous casts are between distinct blocks,
  0 and 1, or `lo` and `hi`, whose revealed addresses differ). Definition
  changes (human review): `Mem.IntToPtr.two` gains the premise
  `b₁ ≠ b₂` (first); `Mem.WF` gains the field
  `pos : ∀ b blk, m.blocks b = some blk → blk.alive = true → 0 < blk.size`
  (third). New test `zero_block_cast_one` (`Spike/SemTests.lean`): the
  only cast of 8 in that memory is the block itself. Mutation
  `mem-inttoptr-distinct` (`b₁ ≠ b₂` becomes `True`).

Twenty-second review of the spike, semantics:

* `Boundary` accepted an external's label (or `envRet`'s) at an address
  in the guard or the stack, as long as no instruction was there; a jump
  there was then intercepted by `extCall` (or `retOut`) with no guard
  check. Decision: `Boundary.offStack`, an intercepted address lies outside
  `[guardLo, top)`. `envRet` is not a sentinel: it is a stub in the code
  like the externals'. Test `extGuard_not_boundary`; mutation
  `tgt-bnd-offstack`.
* `Boundary` accepted externals of seven or more arguments, at whose
  address `Step.extCall` (which requires `n ≤ 6`) has no step. Decision:
  `Boundary.arity`, every external has at most six. For compiled images
  `externs_le` (`Spike/CodegenProof/Compile.lean`) proves it from
  `callSeq`, which rejects more than six arguments. Test
  `extSeven_not_boundary`; mutation `tgt-bnd-arity`.
* `extRet` required the return slot to still hold the return address after
  the environment's response; a SysV callee may pop the address, reuse the
  slot and jump to the saved address, so that was an extra restriction on
  the environment. Decision (the preferred fix of the review): `extRet`
  resumes at the saved address with `rsp = sv.rsp + 8` and the callee-saved
  registers preserved, without the slot check; the slot is dead after the
  return (below `rsp`), so it joins the free stack of the return
  (`EnvMem I (sv.rsp + 8)`). The compiled code never reads it, and the flat
  machine already counted it in the free stack, so the proof
  (`step_extRet`) only drops the slot's reload. Test `extRet_slot_reused`
  (replaces `extRet_slot_rewritten`); mutation `tgt-extret-slot`. The
  abstract interpreter of `Spike/CodegenProof/Trace.lean` still checks the
  slot on return; it is sound, only stricter than the semantics.
* A callback can receive the integer address of an environment-owned live
  static buffer, which the target can dereference and the source cannot
  (no block). Decision: an explicit restriction of the supported source
  domain (*The environment*, *Environment-owned memory is outside the
  supported domain*), stated in the docstrings of `spike_correct` and
  `spike_no_stuck`; no statement changes.
* Definition changes (human review): `Boundary` gains `offStack : ∀ pc,
  Intercepted I pc → ¬ (I.guardLo ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat
  < I.top)` and `arity : ∀ g n, I.extArity g = some n → n ≤ 6`;
  `Step.extRet` drops its premise `load64 m' sv.rsp.toNat = some ra` and
  its free stack bound becomes `sv.rsp.toNat + 8` (was `sv.rsp.toNat`).
  `boundary_of_compile` takes `hsep : I.codeHi ≤ I.guardLo ∨ I.top ≤
  I.codeLo`.

Twenty-third review of the spike, semantics:

* `Step.extRet` (twenty-second review) lets the external callee pop the
  return address and reuse its slot, but `callIn` still required a
  callback's whole return slot below the call's `rsp`; a callee that pops
  the address and then makes an ABI-aligned callback pushes into the
  vacated slot, and the target had no step. Decision: `X64.bound` of a
  pending call is its `rsp + 8`, the end of the return slot, for the free
  stack and for the callback's slot (`extRet` already used `rsp + 8`).
  The flat machine follows, so the refinement still holds: a pending
  call reserves only its alignment pad `[frameBase sp, sp)`, not the
  return slot (`Flat.StackReserved`), and the environment may call in at
  or below `frameBase sp` (`Flat.envTop`, was `sp - 16`). The bridge's
  `PadOK` now says an activation called in lies below `frameBase` of the
  pending call's stack pointer (was 16 bytes below it). In the codegen
  proof a pending activation no longer keeps its return address in
  memory (`Pend`; the `ext` frame saved it); the machine's return slot,
  which differs from the flat memory between the `call` and the
  environment's first response, is excluded from the memory relation by
  `RetSlot` in `ExtRel` and `WaitSlot` in `WaitRel`; a callback's frame
  ends at or below `frameBase` of the pending call's `sp` (`Chain.pending`,
  was 16 bytes below `sp`); and `env_flat` takes the flat machine's
  reserved bytes `R₀` apart from the bytes `R` on which the memories may
  differ. Test `callIn_vacated_slot`; mutation `tgt-callin-slot`.
* `Boundary.offStack` let a raw image put `envRet` (or an external) at a
  label in mapped non-executable data outside the guard and the stack;
  `callIn` pushed it and `retOut` accepted a jump there with no fetch
  check. Decision: `Boundary.inCode`, an intercepted address lies in
  `[codeLo, codeHi)`, replacing `offStack`, which follows from it and
  `codeSep` (`Loaded.offStack`, `Target/Loaded.lean`). For compiled images
  `boundary_of_compile` proves it (the stubs are in the code) and no
  longer takes `hsep`. Test `envData_not_boundary`; mutation
  `tgt-bnd-incode`; `tgt-bnd-offstack` now weakens `inCode` to `True`.
* Definition changes (human review): `X64.bound` (`.ext sv _ :: _ =>
  sv.rsp.toNat + 8`, was `sv.rsp.toNat`); `Boundary.offStack` replaced by
  `inCode : ∀ pc, Intercepted I pc → I.codeLo ≤ pc.toBitVec.toNat ∧
  pc.toBitVec.toNat < I.codeHi`; `Flat.StackReserved` (a pending call's
  first disjunct `frameBase sp ≤ a ∧ a < sp`, was `sp - 16 ≤ a ∧ a < sp`);
  `Flat.envTop` (`.pending .. :: _, sp => frameBase sp`, was `sp - 16`);
  `Flat.frameBase` moved before `StackReserved`, unchanged.

Twenty-fourth review of the spike, semantics:

* `Loaded` checked the declared code range but not that the
  executable's directives, laid out from its start address, fit inside
  it: an oversized directive could wrap a later instruction round the
  address space onto an external's stub, and Kraken's
  `directivesAtAddress` returns only the first group of directives at an
  address, so `Boundary.stub` did not see it. Decision: `Loaded.extent`,
  the start address plus the sum of the directives' sizes is at most
  `codeHi` (and the start at least `codeLo`; with `codeHi < 2 ^ 64` it
  does not wrap). For a compiled image it follows from the code range
  `compile_correct` already takes (`extent_of_compile`,
  `Spike/CodegenProof/Compile.lean`). `wrapImage` (eleventh review) is no
  longer loaded (`wrapNop_not_loaded`); `Fetch` still refuses its
  directive. Test `wrapStub_not_loaded`; mutation `tgt-loaded-extent`.
* `EnvViolation` ignored the call stack, so `Step.envBad` could take an
  `extRet` with an access outside shared memory from the quiescent state,
  where the same return without accesses has no step. Decision: an
  `extRet` violation requires a pending external call (as `Step.extRet`),
  and a `callIn` violation requires that the unit not be inside an
  internal call (as `Step.callIn`); `Flat.EnvWrong` likewise. `retOut`
  and `extCall` are the unit's events and are never violations. The
  bridge (`step_wait`), the constant-propagation proof
  (`envViolation_transf`, now given the related stacks) and the codegen
  proof carry the prerequisites over; `progress` uses the strengthened
  `SInv`. No verdict changed (`scripts/cerberus-witness.sh`). Tests
  `unsolicited_extRet_no_step`, `pending_extRet_bad`,
  `callIn_internal_no_step`; mutations `src-envbad-extret`,
  `src-envbad-callin`.
* `docs/TARGET-SEMANTICS.md` listed a refused fetch among the `failHw`
  outcomes; `hwFault` requires `Fetch`, under which every fetch at `pc` is
  granted, and at a non-intercepted `pc` outside the code the machine is
  stuck with no `failHw` step. Fixed there and in `docs/TRUST.md`.
* Definition changes (human review): `Loaded` gains `extent :
  I.codeLo ≤ I.exe.startAddr.toBitVec.toNat ∧
  I.exe.startAddr.toBitVec.toNat + (I.exe.program.map (·.size)).sum ≤
  I.codeHi`; `EnvViolation` (`.extRet _ acc => (∃ x k env stk', stk =
  .pending x k env :: stk') ∧ Mem.EnvBadAccess m acc`, was
  `Mem.EnvBadAccess m acc`; `.callIn f args acc => (∀ x k env stk', stk ≠
  .internal x k env :: stk') ∧ (…)`, was `…`); `Flat.EnvWrong` the same
  prerequisites on `FFrame`; `SInv` of `.wait stk m` gains `∀ x k env
  stk', stk ≠ .internal x k env :: stk'`.

Twenty-fifth review of the spike, semantics:

* `Fetch` checked sizes and bounds but not the labels an instruction
  references, and `Loaded.boundary` required only the boundary's labels
  to resolve: a taken `jcc` to a missing internal label passed `Fetch`,
  and `Step.exec` continued at Kraken's opaque `unresolvedLabel` value.
  Decision: a loader premise, `Loaded.labels : LabelsResolve I`, every
  label any directive of the executable references (Kraken's
  `Directive.usedLabels`) has an address (`Image.addr`). For a compiled
  image it is a theorem (`labels_of_compile`, by `compiles_labels` and
  `labels_mem_of_compile` in `Spike/CodegenProof/Compile.lean`). Test
  `missJcc_not_loaded`; mutation `tgt-loaded-labels`.
* The model had no canonical-address restriction: an image could put its
  code, stack or data at a non-canonical address, where the hardware
  raises `#GP` and the model would run on. Decision (the preferred
  option, a loader premise rather than documentation alone):
  `Loaded.canonical : Canonical I s₀.data.dmem`, `codeHi ≤ 2 ^ 47`, `top ≤
  2 ^ 47` and no byte at or above `2 ^ 47` mapped (user space, the lower
  canonical half). With `Step.unmapped` it holds in every reachable state
  (`Loaded.canonical_star`, `Target/Loaded.lean`), so a non-canonical
  access is refused and a non-canonical `pc` fails `Fetch`. Every compiled
  fixture satisfies it directly (addresses below `0x20000`). Test
  `highCode_not_loaded`; mutation `tgt-loaded-canonical`.
* `docs/TARGET-SEMANTICS.md`'s summary of the stuck and failed states
  still said that a fetch execute permission refuses reaches `failHw`;
  fixed to match **hwFault** (a refused fetch is stuck with no fault
  recorded, `noExec` only in the standalone `Out`). No other doc stated
  it (grep of `docs/` for `noExec`, `refused fetch`, `execute permission`).
* Definition changes (human review): new `X64.LabelsResolve I := ∀ d ∈
  I.exe.program, ∀ l ∈ Directive.usedLabels d.directive, (I.addr l).isSome`;
  new `X64.Canonical I m := I.codeHi ≤ 2 ^ 47 ∧ I.top ≤ 2 ^ 47 ∧ ∀ a, 2 ^
  47 ≤ a → byte m a = none`; `Loaded` gains `labels : LabelsResolve I`
  and `canonical : Canonical I s₀.data.dmem`.
