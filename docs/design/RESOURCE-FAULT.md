# Running out of address space at a call (issue #309)

Status: option (iii) chosen, refined into a conservative extension
(`Mem.Placement`, section 2.3). These are the coordinator's rulings of
2026-12-17. They are within its delegation, because no
`Correctness.lean` text changes. The rejected options are kept in
section 2 as short paragraphs, each with the reason that decided it.
The follow-up for R1b is #313. Phase 2, the TRUSTED semantics change and
then the proofs, is section 6.

Declarations are cited by name. The note was last reviewed against `origin/main` 969c92002,
the implementation's merge base. The phase-2 claims cover that base;
integration with later `main` is checked when the implementation
merges it.

## 1. The problem

Today an automatic object that no placement can hold is undefined
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*, 1). The
units' allocations ask for a placement of the memory with its new
blocks, `∃ pl, Mem.Consistent m' pl`. An environment allocation asks
more: a placement that puts the new block at the requested address
(`ValidAddr`). The relations are:

* `C.AllocLocals.cons`, one block per local. `Step.block`, `Enter`
  (`goto`, `switch`) and `Step.stmtExprS` use it. A block-scope compound
  literal is such a local too.
* `C.BindParams.cons`, `consFlt` and `consAgg`, one block per
  parameter. Internal calls (`CallStep.internal`, `internalVol`,
  `internalVa`), callbacks (`Step.callIn`, `callInVol`) and `main`'s
  parameters (`CStep.boot`) use them. Binding allocates the parameters;
  the volatile entry rules then write the volatile ones (`volEntry`),
  and those writes may need a reveal (`initVolUB`).
* `CallStep.internalVa`: the register-save area and the overflow area of
  a variadic call, checked together.
* `Step.vlaAllocV` and `Step.alloca`.
* `ArgsMem` (`VerifiedCCSpec/C/Args.lean`): the argument strings and
  `argv`, checked together. These blocks are revealed at the addresses
  the environment chose.
* `ThreadStart` (`VerifiedCCSpec/C/Tls.lean`): a thread's instances of
  the thread-local objects the units define (a foreign definition's
  instances are the environment's).
* `EnvOps.alloc` (`VerifiedCCSpec/C/Env.lean`): an environment
  allocation, through `ValidAddr` of the memory with the new block.
  When the `asm` block's memory permission allows allocation,
  `AsmOps.alloc` delegates to it and `AsmBadOps.allocBad` to
  `EnvBadOps.allocBad`.
* `InitMem.placed` (`VerifiedCCSpec/C/Program.lean`): the startup
  memory's symbols, strings and environment statics.

`Mem.Consistent` puts every block, revealed or not, inside
`(0, addrBound]`, with `addrBound = 2 ^ 47`, and disjoint from every
block whose lifetime overlaps.

When the placement fails, the outcome depends on the site:

* **An undefined-behaviour transition** for an otherwise-valid
  allocation. The rules are `Step.blockUB`, `gotoUB`, `switchEnterUB`,
  `stmtExprUB`, `gotoInUB`, `vlaAllocUB`, `allocaUB`, `callUB` (through
  `¬ ∃ CallStep`), `callInUB` and `CStep.bootParamsUB`. Some of them
  also fire for failures that have nothing to do with placement:
  * `vlaAllocUB`, for a size that fails its size check (`VlaSizeOk`);
    an invalid bound is `vlaBoundUB`, earlier;
  * `allocaUB`, for an indeterminate size. A wrapped argument is just a
    smaller size: `__builtin_alloca(ULONG_MAX + 1UL)` receives 0 by
    unsigned arithmetic (C17 6.2.5p9), and the model requests a one-byte
    block, which still needs a placement;
  * `callUB`, for a call with no `CallStep` once its guards hold (see
    `Step.callUB`), among them a call whose type is incompatible with its definition (C17
    6.5.2.2p9) and a false precondition in an external call's contract.

  `callInUB` needs `ContractOK`, a covered target (`CallInTarget`,
  `DefCovered`), permitted operations (`EnvOps`) and the decoding of the
  arguments (`OfAbiList`) first. A callback its contract refuses is never
  `callInUB`. It is the environment's violation (`EnvViolation`) when its
  arguments have an admissible shape (`CallInShape`) and its operations
  are `EnvBadOps` or `EnvOps`; otherwise it is impossible (a response
  whose read disagrees with memory before any violation has neither). Those cases stay as
  they are. Only the placement component is at issue here.
* **No startup memory.** A candidate startup memory whose statics
  cannot be placed together fails `InitMem.placed`, so it is no initial
  state (see `openInit`, `closedInit`); other layouts may still be.
* **An inadmissible start.** Given a startup memory, an `ArgsMem` that
  cannot be placed is not an initial state (`closedInit`). A start that
  exists can still be undefined at once, when `StartupOK` fails
  (`CStep.bootUB`).
* **An unavailable judgment.** There is no multithreaded semantics yet,
  and the open semantics refuses a thread-start event. So a failed
  `ThreadStart` is a relation that does not hold, not a transition.
* **An environment violation.** See `EnvBadOps.allocBad`.

So the live objects of an execution may total at most about `2 ^ 47`
bytes.

The issue's first example, `int f(int n) { return f(n + 1); }`, overflows
`n` (C17 6.5p5), from `f(0)` after `2 ^ 31` calls with a 32-bit `int`. This note uses an unsigned counter instead. On x86-64 LP64, the
target, `unsigned long` has 64 bits.

```c
/* A: unbounded recursion; each activation keeps a four-byte parameter */
unsigned f(unsigned n) { return f(n + 1u); }
int main(void) { return (int)f(0); }
```

```c

/* B: deep recursion that terminates */
unsigned long g(unsigned long n) { if (n == 0) return 0; unsigned long r = g(n - 1); return r; }
int main(void) { return (int)g(1UL << 50); }
```

In C17's abstract machine, A runs for ever. B's `main` returns 0. In
lvcc's source semantics both are undefined once their live parameters
and locals fill `2 ^ 47` bytes: about `2 ^ 45` frames for A and `2 ^ 43`
for B when the environment has left the address range free.

In the open semantics, `tr₀` is the trace up to the environment's
accepted call of `main`. That call is the event `callIn` at `main`'s
loaded address, carrying the operations before it. Closed startup emits
no such event, and there `tr₀` is empty. Undefined behaviour after `tr₀`
has two consequences:

* `Beh.Improves` releases every target continuation of `tr₀`, and also
  permits a target fault at any prefix of it.
* `SafeAt`'s premise fails. That premise asks for `Safe` at **every**
  `ImageStart` of the image, for the same `E`, so a single execution
  from one of those `ImageStart`s that `E` admits and that reaches the
  undefined behaviour defeats it.
  An `E` that refuses every call of `main` makes an attempted call with
  `main`'s argument shape and permitted (or `EnvBadOps`) operations its
  own violation (`envBad`), which `Safe` permits; other attempts are
  impossible.

### 1.1 What the target does, and what the theorems already allow

* **The target's stack.** It is fixed (`Link.Linked.Stack`), with an
  unmapped guard below it. The only permitted fault is
  `Open.Step.guard`, a stack access into the guard. That rule also asks
  for `FaultOk`, `GuardFault` and `StackFaultAt`, and the fetch and
  interception premises. The code generator grows each frame in steps of
  at most 4096 bytes, each followed by a probe (`Frame.grow`), and the
  guard is at least that large. So, under the loader's conditions,
  exhaustion is seen in the guard by a stack access of the generated
  code: a probe, or another access such as a `call` pushing its return
  address when `rsp` is already at `stackLo`.
* **Target faults are permitted after a source prefix.** `Beh.Improves`
  permits a target fault after any trace prefix the source can produce
  (its third clause). `SafeAt`'s conclusion has the same clause, and
  also the release after an `envBad` prefix. `LTS.fault` is the target's
  own: "Source semantics have none".
* **`BSim`.** It releases the target where the source can silently
  reach `ub ∨ envBad` (`SilentBad`). In the other arm of
  `BSim.refines`, a target fault first matches the target's prefix
  (`sim.star`), and `Behaves.exists_of_star` then supplies a source
  behaviour extending that prefix. That behaviour may take further
  source steps, but none has to match the fault.
* **Today related states are bounded.** The
  bridge's memory invariant gives every source block a target address
  below `2 ^ 47` (`MemInv.consistent`: the target addresses are a
  consistent placement). The block-based languages (C, Lc, Cfg) share
  `C.Mem` and the same allocation premise (`BindParams`, the slot
  allocations). The flat side assigns addresses by frame geometry, and
  its frames also hold spills and other areas that are no source object.
* **The bridge's source-UB branches.** The bridge takes the source's
  undefined behaviour at a failed allocation in several branches, all at
  the Cfg-to-flat boundary: `SlotStep.allocSim` (`Bridge/StepSlot.lean`),
  `callIn_case` and `callInFault_case` (`Bridge/StepWait.lean`), and the
  `¬ ∃ CallStep` branch of `callSim` (`Bridge/StepCall.lean`). Each
  decides whether the source allocation exists (`by_cases`), and takes
  the UB rule (`callInUB` in both callback cases) when it does not. Their
  target-side premises differ:
  * `SlotStep.allocSim` starts from a flat allocation step;
  * `callIn_case` already has the flat parameter stores (`hbp`) when it
    tests for a Cfg `BindParams` witness;
  * `callInFault_case`: see its `EnvResp` premise and
    `FStep.callInFault` (the callback's frame is not allocated);
  * `callSim` decides `∃ CallStep` for the whole call, which covers more
    than allocation, including real contract failures of external calls,
    so that arm is reachable.

  That the placement component of a source allocation cannot fail where
  the target allocated is an argument from `MemInv`'s bounded target
  placement, and no lemma proves it in these branches. In
  `callInFault_case` the target allocated no frame for the callback, so
  even the argument is missing.

## 2. The options

### Rejected: (i), a source resource fault that releases the target

This option adds a source state `exhausted`, splits every allocation's
UB rule into a fault rule and a UB rule, and adds `bs = .fault tr` to
the release clause of `Beh.Improves`.

Rejected because:

* **The relation does not compose.** Take `bs = .term [e]`,
  `bm = .fault []` and `bt = .term []`. The early-fault clause gives
  `bm.Improves bs`, and the release clause gives `bt.Improves bm`, but no
  clause gives `bt.Improves bs`. So `Beh.Improves.trans` fails, and with
  it the pass-by-pass proof: one pass's permitted early fault becomes the
  next pass's release.
* **It gains little even if repaired.** It releases the target after
  the fault, as undefined behaviour does.
* **Carrying the release through to `SafeAt` would require changing its
  statement text.**

### Rejected: (ii), a source resource fault that the target must match

This option adds the same state and split, with no change to
`Behaviour.lean`. A source `fault tr` is an outcome, which the target
matches or precedes by an earlier fault.

Rejected because:

* **It forbids optimisations on executions that cross the fault
  point.** A source fault justifies only a target fault at its trace or
  a prefix, not another target behaviour; only another source witness
  can justify one, by a compatible `.ub` or `.envBad`
  prefix or by equality. So a
  transformation that lets a frame hold less than the source's live
  objects (register promotion, dead-object elimination, scalar
  replacement), or a tail call that would make A loop, is blocked
  wherever it lets the target produce another behaviour past a source
  allocation fault. In a
  function whose executions never reach exhaustion it is unaffected.
* **The theorem says the wrong thing for A and B.** For a behaviour
  matched to an accepted invocation of A or B that reaches its source
  fault, it says that the compiled code faults (or faulted earlier, as
  permitted), not that A runs for ever and B returns 0. Executions that
  end before the call of `main`, or are released by a compatible `.ub` or
  `.envBad` prefix, are as under any option.

### Rejected: (iii′), refinement against some bound

The source semantics takes the bound as a parameter, and the statement
asks for a source run at some `B ≥ 2 ^ 47`.

Rejected because:

* **It does not reject what it is meant to.** With the existing
  allocation UB at every finite `B`, the source witness `.ub tr₀` already
  improves a diverging target. So it only works if exhaustion at `B` is
  also a matched fault, as in (ii).
* **It changes the statement text of `RefinesAt`, `NoStuckStatement`
  and `SafeAt`.** `B` would have to be quantified, together with the
  image start's `StartupOK`.

### Rejected: (iv), the source may fault at any allocation

This option is a premise-free fault rule at allocations.

Rejected because:

* **It removes no undefined behaviour.** The failed placement still
  fires the UB rule.
* **Where it adds a fault, it does not help.** At a site that was
  stuck, a source `.fault tr` is a witness only for a target guard fault
  at `tr` or a prefix, not for a target `.stuck tr`.

### 2.3 Option (iii): no bound on where an unrevealed block is placed

An address that is never revealed
is never printed, never passed to the environment and never converted to
an integer. So nothing requires it to be below `2 ^ 47`. But an
unrevealed block still constrains what can be observed. It can occupy
the only aligned hole that another object's reveal or an alignment check
needs, and a pointer to it can take part in a recorded comparison. That
is why option (iii) needs the conservative extension below.

**Definitions** (`VerifiedCCSpec/C/Mem.lean`):

```lean
/-- `blk` fits the address space on its own, and below the bound where
it is revealed. -/
def Block.Fits (blk : Block) : Prop :=
  0 < blk.align ∧ blk.align + blk.size ≤ addrBound ∧ ∀ a ∈ blk.addr, a + blk.size ≤ addrBound

def Consistent (m : Mem) (pl : BlockId → Nat) : Prop :=
  (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧ blk.Fits ∧
    ∀ a, blk.addr = some a → pl b = a) ∧
  (disjointness, unchanged) ∧ (recorded comparisons, unchanged)

/-- Every block below the bound: the placements before #309. -/
def Bounded (m : Mem) (pl : BlockId → Nat) : Prop :=
  ∀ b blk, m.blocks b = some blk → pl b + blk.size ≤ addrBound

/-- While any bounded placement exists, only bounded placements count. -/
def Placement (m : Mem) (pl : BlockId → Nat) : Prop :=
  Consistent m pl ∧ ((∃ pl', Consistent m pl' ∧ Bounded m pl') → Bounded m pl)
```

Notes on the definitions:

* **Deciding `Block.Fits`.** It has a `Decidable` instance, built by
  `unfold` and `infer_instance`.
  `Block.fits_of_le` and `Block.placed_of_le` turn the old numeric bound
  into the new conjuncts. The first two conjuncts say exactly that some
  nonzero multiple of the alignment has the whole block below the bound,
  and the least such multiple is the alignment.
* **`Consistent` with `Bounded` is the old `Consistent`.** The old
  definition is `Consistent ∧ Bounded`. Given `Bounded`, `Block.fits_of_le`
  derives `Fits` from the old nonzero, modulus and revealed-address
  conjuncts together with the bound.
* **The observations range over `Placement`.** A fresh reveal
  (`ValidAddr`'s `∃ pl, Placement m pl ∧ pl b = a`), a comparison whose
  outcome depends on the placement (for its premises see `PtrEq`,
  `MayAlias` and `PlaceWith`) and an alignment check
  (`Aligned`'s `∀ pl, Placement m pl → …`) all do. Through `ValidAddr`,
  so do `RevealMore` and therefore `RedUB.placed`, `volUB`, `atomicUB`,
  `atomicVolUB`, `volRMWUB`, `exprAggUB`, the asm rules,
  `EnvOps.alloc`/`allocBad` and `StartupOK`.
* **The allocation premises still ask `∃ pl, Consistent m' pl`.** A
  placement that counts exists exactly when a consistent one does
  (`placement_of_consistent`). So no memory that `Consistent` admits is
  stranded.
* **Two allocations that are not the units' own keep the bound.** An
  environment allocation (`EnvOps.alloc` asks `ValidAddr` and `KeepsBound`
  of its address; `allocBad` fires for a zero size, an overlap with the
  image, or when that conjunction fails) and the
  placement of the program's arguments (`ArgsMem`) also ask
  `Mem.KeepsBound m m'`: if the memory before them has a bounded
  consistent placement, so does the memory after. This is the same
  principle as `Placement`, applied to the memory before the step.
  Without it, an environment allocation could take the only bounded hole
  that an unrevealed local needs, and `argv` could take the only bounded
  slot of a private static. Either would push the unit's object above
  the bound out of a bounded memory. A later reveal could then fail, or
  a cast through `Aligned` could become undefined, where the old
  semantics had an `allocBad` or no such `ArgsMem`.

What this means:

* **Observations in a bounded memory are as before.** In a memory with
  a bounded placement, the placements that count are the bounded ones,
  so a reveal (`ValidAddr`), a comparison (`PlaceWith`) and an alignment
  check (`Aligned`) mean what they meant before #309 in that memory.
  Every memory the semantics reached before #309 had a bounded
  placement. Allocations are not observations: an allocation of a
  fitting block that a bounded memory cannot hold below the bound used
  to fail its placement premise, which now succeeds; the step then
  depends on its other premises. In a call `v(1, 1.0)` to an internal
  variadic definition, binding used to fail and the call was `callUB`;
  now binding succeeds, `VaCallOut` holds for the floating argument, and
  the call is a refusal (stuck), as it is in a bounded memory. An environment allocation and
  `ArgsMem` instead keep a bounded memory bounded (`KeepsBound`).
* **The rest is new, not lost.** A memory with no bounded placement is
  reached only by an allocation of the units' own objects that used to be
  undefined, or at abstract startup, where `InitMem.placed` (see that
  definition: a consistent placement of the whole memory) can now hold
  where before there was no initial state at all. The test is a bounded consistent placement of all the
  recorded blocks and comparisons, not of the live bytes alone: blocks
  that have died keep their records and their lifetime intervals, and a
  recorded equality can force an unrevealed block high. (`asm`'s
  `AllPlaced` is different: it asks an address only of the live blocks.)
  Only in such a memory may a placement put unrevealed blocks above the
  bound. So the change never makes an execution less defined. It
  defines executions that used to be undefined, or that had no initial
  state.
* **An unrevealed block** may be placed at any nonzero multiple of its
  alignment, provided that:
  * it fits on its own (`Block.Fits`);
  * it is disjoint from the blocks whose lifetimes overlap it;
  * the recorded comparisons still hold;
  * while a bounded placement exists, it is below the bound.
* **A revealed block stays below the bound**, the whole block, so
  `base + size ≤ 2 ^ 47`. A pointer one past its end may equal `2 ^ 47`,
  and so may the base of a zero-sized block (a GNU zero-length object).
  A raw `.addr` pointer carries any 64-bit address, as before.
* **`(long)&x` keeps the bound.** For a live object `x` of positive
  size, a successful conversion of `&x` gives its base, below `2 ^ 47`.
  For a pointer into or one past the block it gives at most `2 ^ 47`
  (`ptrToInt_below_bound`: `base + size ≤ 2 ^ 47`). Either is
  representable as a `long` on LP64 (C17 6.3.2.3p6). For a live object it
  can fail for want of an address (R1b below); a pointer to a dead block
  fails as before.

**Placement survives growth.**
`Proof.CStep.alloc_consistent` (`VerifiedCC/Proof/CStep/Mem.lean`)
states: in a memory with a consistent placement, with no block at or
beyond `next`, whose recorded comparisons are unchanged by moving
`next` (each comparison's two `locOf` values do not depend on `pl next`),
the allocation of a block that fits alone has a consistent placement.
That placement is the old one, with the new block above every existing
block. With `placement_of_consistent`, the grown memory then has a
placement that counts:

* a bounded one, if the blocks still fit together, and the recorded
  comparisons hold in it;
* else any consistent one.

The hypothesis about comparisons is a freshness fact. A comparison names
only blocks that exist when it is made. The reachable states keep it,
but no invariant states it yet. The lemma is used only by the witness
tests, whose memories have no comparisons.

The bridge does not use it. Where the bridge matches a source
allocation, it first decides whether the source allocation exists (the
escape branches of section 1.1); where it does and the flat allocation
succeeds, the simulation continues with related states, whose bounded
target placement justifies the observations that follow.

**The allocation UB rules** keep their premises. Under
`alloc_consistent`'s premises at each successive allocation, their placement component now fails only
for an object that does not fit the address space on its own (R1a): `alloca(1UL << 47)` (`alloca_huge_ub`),
`({ char big[1UL << 47]; })` (`stmt_expr_alloc_ub`), a VLA of `1UL << 47`
bytes (`vla_alloc_unplaceable_ub`), or a parameter or a variadic call's
backing area that does not fit alone. Their other failures, each in the
rules of section 1 that have them (sizes for `vlaAllocUB` and
`allocaUB`, types and contracts, among others, for `callUB`), are as
before.

**Steps that a failed reveal would leave stuck.** Before #309 every
live block that has not died (`died = none`) of a bounded memory could
be revealed: take its position in a bounded placement
(`reveal_exists_of_bounded`). That is still so in a memory with a bounded
placement. With none, a reveal can fail.

**One quantifier for the placement fallbacks of #309.** A step that
reveals does so inside one atomic relation (`CallStep`, `ToAbiRet` with
its closure, `RevealMore`, `EnvOps`, `BFWrite`). A choice of addresses
that fails part way is not a state. These fallbacks fire only when no
choice succeeds; for the other checks of the steps, see `Step.call`,
`Step.callUB` and each fallback's constructor.
For `envPlaceUB` that is two predicates: some choice reaches the failure
(`EnvPlaceFail`), and none completes (`¬ ∃ EnvOps`); the same response
can then also be `envBad`, by another choice.
`callUB` (through `¬ ∃ CallStep`) already has this form: in
`sink(&x, &y)`, revealing `x` at an address that leaves `y` no room is no
`CallStep`, and a choice that leaves room is one. Each new rule
has it too: `retOutShareUB`, `asmPlaceUB`, `asmS0PlaceUB`, `envPlaceUB`,
`initZeroVolUB`, `initZeroBFUB` and `litZeroBFUB`.

The legacy per-placement rules are different, and stay so (the
coordinator's ruling). `RedUB.placed`, `volUB`, `volRMWUB`, `atomicUB`,
`atomicVolUB`, `exprAggUB`, `RedUB.volCplxLoad`, `volCplxStore`,
`nullptrAccess`, `bitField`, `bitFieldAt` and `earlyRead` fire if some
placement choice
(`RevealMore`) leaves the step undefined: the placement is the
implementation's choice, not the program's, so a step must be defined
for every placement it may pick. `held` inherits the judgment of the
`RedUB` it replays. `asmUB` and `asmS0UB` stay per
placement for the contract's precondition likewise; for which failed
placements reach them and which reach `asmPlaceUB` and `asmS0PlaceUB`,
see those constructors. In a memory with no bounded placement this is no
decision-72 regression: such a memory is reachable only after
an allocation that was undefined on main, or from a startup memory main
had no initial state for. Making them existential over
exhaustion is follow-up #375 (linked to #313).

Each reveal site was checked for an undefined fallback:

* **Startup.** A typed static initialiser whose pointer-to-integer
  conversion needs a reveal has `StaticExprUB` through `StartupOK`.
* **Sites that already have one.** Conversions have `exprUB` (no `Red`
  step at all) and `RedUB.placed`, which reaches `.wrong` through
  `exprUBSome`: a cast to `int` can have a `Red` result at a low address
  and a `RedUB.placed` witness at one too high for `int` (C17
  6.3.2.3p6). `RedUB.ptrToIntRange` is the dedicated rule for a result
  of `PtrToInt` (a reveal that succeeds, or a known or raw address) out
  of the type's range; `RedUB.placed` covers the reveal choices. An
  external call's `ToAbi` and sharing closure have `callUB`, and a
  return's `ToAbiRet` has `retOutUB`, each under its own guards (see
  `Step.callUB`, `Step.retOutUB`). Volatile and atomic
  accesses, including volatile read-modify-write, have `volUB`,
  `volRMWUB`, `atomicUB` and `atomicVolUB`. Volatile initialisation,
  explicit or of a pointer whose target needs a reveal, has `initVolUB`.
  An explicit bit-field initialiser whose `BFWrite` fails has
  `Step.initBFUB`, and a compound literal's `RedUB.litStoreBFUB`.
  Aggregate nodes have `exprAggUB`. A `va_list` pointer field that needs
  a reveal to decode has no undefined fallback at decoding:
  `VaPtrField.none` gives `.addr 0` instead, an exception to R1b; a
  `va_arg` that then uses the field can fail and take `exprUB`.
  `VaListGet`'s integer `gp_offset` field has no such fallback: when
  its decoding needs a reveal that fails, `VaListGet` fails, and
  `va_copy`, `va_arg` and `va_end` (without its `vaLive` alternative)
  can reach `exprUB` or `RedUB.placed`.
* **Asm operands and accesses.** An operand's evaluation can itself
  reveal (an integer register input `(long)&x`), with the fallbacks
  above. After every operand is evaluated, the start of the block
  completes the placement (`RevealMore m m₀ ∧ m₀.AllPlaced`), and the
  block's operand marshalling and memory operations then use revealed
  blocks only, so `Reveal.known` always applies.
* **Seven sites without a fallback**, each with a new rule:
  * `Step.retOutShareUB`. `retOut` converts (`ToAbiRet`), frees
    `k.scopes`, and then shares the value's closure (`ExposeClosure`).
    The new rule fires when some conversion exists and no conversion is
    followed by a closure of `(m₁.freeAll k.scopes)`. It keeps `retOut`'s
    non-internal-stack premise, and has `noAbiTy … = false` as a premise
    (`retOutUB` has it only as one disjunct).
    The closure starts from the value, from exposed blocks and from
    pointers stored whole in shared memory, so it can fail with
    `return 0`. In a reachable memory with a bounded placement every
    closure exists, so this matters only where the old semantics was undefined
    or had no initial state.
  * `Step.asmPlaceUB` (every operand evaluated) and
    `Step.asmS0PlaceUB` (no operands). `asmEnter`, `asmUB`, `asmVolUB`,
    `asmS0` and `asmS0UB` all ask for a completed placement first,
    whatever the block's memory permission, even for a block that can
    access no memory. The new rules fire when no completed placement
    exists. They have no other premises: the operands' meaning
    (`AsmItemsOK`), output disjointness (`AsmOutsDisjoint`) and the
    contract are not reached, and nothing is decided about them. So for
    a finished operand list with overlapping outputs and no completed
    placement, `asmPlaceUB` applies, not the refusal. `asmVolUB`, which
    needs no contract, needs the completed placement too.
  * `Step.initZeroVolUB`. The zero initialisation of a volatile scalar
    at a subobject path reveals the containing block, which need not be
    an array (`init_zero_vol_full_ub` uses a scalar block and
    `.zero #[]`). In C17, `volatile int a[2] = { [1] = 1 };` gives its
    first element an implicit zero (6.7.9p19, p21); the GNU and C23 `{}`
    is another example. The new rule has `initZeroVol`'s premises, keeps
    the exclusions of complex and `nullptr_t` subobjects, and fires when
    no reveal exists.
  * `Step.initZeroBFUB`. The zero step of a bit-field member
    (`initZeroBF`) writes through `BFWrite`, which exposes the pointer
    fragments of the bytes whose bits it keeps. An initialiser of an
    earlier member can put one there: in `struct S { int seed; unsigned
    flag : 1; }`, an initialiser of `seed` that `__builtin_memcpy`s a
    pointer byte into `flag`'s storage (C17 6.2.4p6, 7.24.2.1). The new
    rule has `bfSubobject`, `BFInit` and `Mem.FragsInBlock` of the kept
    bytes (see that definition; #401 is the fragment it excludes), and
    fires when no `BFWrite` exists. A unit beyond the object (no `BFInit`) stays
    stuck, as before.
  * `RedUB.litZeroBFUB`, the same for a compound literal's pending zero
    step of a bit-field (`Red.litZeroBF`), which a re-evaluated literal
    can reach with a fragment copied into the field's storage through a
    saved pointer (6.5.2.5p15, 6.7.9p21). It has `litZeroBF`'s premises
    but the write, `FragsInBlock` as above, and `¬ ∃ BFWrite`; it reaches `.wrong` through
    `exprUBSome`.
  * `Step.envPlaceUB`. An environment read of a shared byte that holds
    one fragment of a pointer to a live block (copied there by `memcpy`,
    C17 6.2.6.1p4, 7.24.2.1) must expose that fragment's block, then
    share the closure
    (`ReadOK`). The call's sharing closure follows only whole pointers,
    so the block may be unrevealed. For when such a response is
    undefined, see `EnvPlaceFail.readExpose` and `Step.envPlaceUB`. `Mem.EnvPlaceFail` describes
    operations permitted up to such a read, which fails in one of two
    ways:
    * `readExpose`: `Mem.FragsInBlock` and `Mem.ByteMayRead` of the byte
      (see those definitions; the second keeps a reported byte that no
      consistent placement gives impossible, as `readClosure`'s byte
      check does), and no `ExposeFrags` of it exists;
    * `readClosure`: an `ExposeFrags` of the byte, which need not be a
      fragment, to `m₁` exists, the byte read
      agrees with it as `ReadOK` asks (`intByte m₁ c = some v` or
      `none`), and no `ExposeClosure` from `m₁`, the whole sharing
      closure, exists. The byte is checked against that exposure
      witness; another exposure may disagree.

    The rule fires for a response with an operation list (see
    `envRespOps` and `Step.envPlaceUB`), that
    its contract allows (`ContractOK`), that is possible where it happens
    (`EnvRespOK`), whose operations reach the failure, and for which no
    `EnvOps` succeeds. `EnvRespOK` asks:
    * of `extRet` and `envStep`, a pending external call, as
      `Step.extRet` and `Step.envStep` do, and of `extRet` the pending
      call's shape (`RetShape`) and a value that decodes (`OfAbiRet`);
    * of `callIn`, a covered definition with matching parameter shapes,
      and arguments that decode (`OfAbiList`);
    * both decodings in the memory before the operations, so a response
      with an unread argument, or a `_Bool` of 2, is not undefined (it is
      a violation when `EnvViolation` holds, and impossible otherwise);
    * no further frame or payload check of `exit` and `abort` (both
      still start from `.wait` and ask `ContractOK`).

    `callInUncovered` is not in `envRespOps`, so it is never undefined.
    It is the environment's violation when its target is an uncovered
    definition (`CallInTarget`, `DefCovered = false`) and its operations
    are `EnvOps` or `EnvBadOps`, and impossible otherwise, even if a read in it needs a
    reveal that is not left. A
    response the contract forbids never takes `envPlaceUB`, and `envBad` keeps its
    own premises: such a response is the environment's violation when
    `EnvViolation` holds, and is otherwise impossible. The rule's label is
    the whole response `ev`, with the operations after the failing read
    too (#313 must do better, section 5). An `asm` block's reads need
    no such fallback: they come after `AllPlaced`.

**The theorems for A and B**, in the open semantics, for the accepted
call of `main`:

* **A.** Every frame's `n` is placeable, and the counter is unsigned (C17 6.2.5p9, 6.5.2.2p11). The tests show
  an infinite silent execution from a synthetic activation of `f`
  (`SemTestsRecursion.Inv`); connecting it to the accepted call of
  `main`, where `InitMem` shares and reveals `f`'s block as `Inv` does
  not allow, is still to do (#350). Suppose no compatible `.ub` or
  `.envBad` prefix of a source witness, at `tr₀` or any prefix of it,
  releases the target, and every remaining compatible witness is that
  divergence (not stuck). Then the refinement theorem gives every target
  behaviour as `diverge tr₀`, or a fault after a prefix of `tr₀`. #350
  is the proof that no execution is undefined. Not being stuck is a
  separate premise: a source progress result excludes stuck behaviours;
  `NoStuckStatement`, under its intake premises, gives only a non-stuck
  witness, and the other outcomes still need classifying.
* **B.** The source's `main` returns 0 to the environment: the event
  `.retOut` of 0 ends the trace through that first return. Suppose no
  compatible `.ub` or `.envBad` prefix of a source witness releases the
  target, and every remaining compatible witness reaches that first
  `.retOut` of 0 (#350's existential B witness alone does not show it).
  Then the target's trace through the matching return is the same, or it
  faults after a prefix. After
  `.retOut` the environment regains control. It may end the run or call
  `g` again, and those later interactions stay subject to the contracts
  and to the same trace clauses: a later `.retOut` is again a unit
  event.

These guarantees are one-way. Refinement constrains every target
behaviour by some source behaviour. It does not promise that a
particular source divergence is realised.

In the closed semantics, B's `main` returning is the call `exit(0)`
(`mainRet`), subject to that contract.

`SafeAt` applies to A and B only under its premise: `Safe` at every
`ImageStart` of the image, for the same `E`. That is every allowed
execution from every admissible start, not only the invocation of
`main` at hand, and `Safe` excludes only `.ub` (a stuck execution does
not refute it). Its conclusion keeps the `envBad` release.

**What stays undefined** (restriction 1, reworded):

* **(R1a)** A single object that does not fit the address space on its
  own: `¬ Block.Fits`, which for a fresh (unrevealed) object is
  `¬ (0 < align ∧ align + size ≤ 2 ^ 47)`. A block with an address must
  also lie below the bound there. Because of the alignment, an object
  somewhat smaller than `2 ^ 47` bytes can fail, and an object of
  alignment 0 always fails (`params_unfit_ub`). This happens at any of
  its entry points (block, jump, statement expression, VLA, `alloca`, a
  parameter, a variadic call's backing areas).
* **(R1b)** A step that needs a legal reveal, or a completed placement,
  and finds no address (which rules need every choice to fail, see *One
  quantifier*). Free bytes need not be missing: alignment,
  fragmentation, a recorded comparison, or the need to place several
  blocks at once (`asm`) can rule out every address. In a reachable
  memory this happens only in one with no bounded placement, which the old semantics never
  reached. The step is undefined (the #309 rules when no choice
  succeeds; the legacy per-placement rules as before, see *One
  quantifier*, #375):
  * a private static's typed initialiser that converts a pointer to an
    integer and finds no address: `StartupOK` fails (`StaticExprUB`), so
    the open start is `.wrong` and the closed start takes `CStep.bootUB`;
  * a conversion (`exprUB`, and `RedUB.placed` through `exprUBSome`), an external call
    and a return, under their guards (see `Step.callUB`, `Step.retOutUB`,
    `Step.retOutShareUB`);
  * a `va_list` operation whose `gp_offset` decoding needs a reveal
    (`exprUB`, `RedUB.placed`; a pointer field instead decodes as
    `.addr 0`, `VaPtrField.none`);
  * a volatile or atomic access, including read-modify-write (`volUB`,
    `volRMWUB`, `atomicUB`, `atomicVolUB`), a volatile complex load
    (`RedUB.volCplxLoad`), a `nullptr_t` load (`nullptrAccess`), a
    volatile initialisation
    (`initVolUB`, `initZeroVolUB`), an aggregate node (`exprAggUB`);
  * a bit-field's initialisation, explicit (`initBFUB`,
    `RedUB.litStoreBFUB`) or its zero step, of a declared object
    (`initZeroBFUB`) or of a compound literal (`RedUB.litZeroBFUB`);
  * an `asm` start (`asmPlaceUB`, `asmS0PlaceUB`);
  * an environment response whose read needs one (`envPlaceUB`; for
    `readExpose`'s premises see that constructor);
  * an ordinary read or read-modify-write, and a bit-field access
    (`BFRead`, `BFWrite`), through the legacy rules of *One quantifier*
    (`RedUB.placed`, `bitField`, `earlyRead`, `held`).

  An example is a recursion of depth `2 ^ 43` whose every frame calls
  `printf("%p\n", (void *)&local)` on a 16-byte local before it
  descends, under a contract that lets each call return (C17 7.21.6.1p8).

  The target never reaches R1b along a matched execution while the
  bridge invariant holds: `MemInv` gives every source block a bounded
  target address, so every reveal has one. #313 would make R1b a matched
  fault in the style of (ii). That needs more than the current
  invariant: a pass that folds `(long)&x != 0` to true and removes `x`,
  or one that drops a private object that an operand-free `asm` would
  place, leaves a source reveal the target never makes. #313 has to
  state that as an obligation of passes that remove blocks or address
  observations.

**Proofs broken** (as implemented on `resource-fault-impl`):

* **The transport of `Placement`.** `PlaceEq.validAddr` transports a full
  `Placement` (`PlaceEq.placement`); keeping only `.1` would lose the
  bounded-placement implication, and a replayed reveal must still reject
  the bad hole when a bounded witness exists. `ptrEq_place` starts from
  `placement_of_consistent`; the bounded reveal has its own preservation
  lemmas; `MemInv.placement` is the bridge's bounded witness, and
  `MemInv.keepsBound` gives `KeepsBound` to the environment's
  allocations.
* **Projections out of `Consistent`'s first conjunct.**
  * `consistent_of` gains the hypothesis that each revealed address of
    the new memory is below the bound. Its callers include `Shape.pres`,
    `reveal_pres`, `consistent_reveal`, `observe_pres`, `free_pres`,
    `PlaceEq.consistent` (which replays an observation across
    `PlaceEq`) and the environment's bound-preservation proof.
  * `PlaceEq.consistent`, `MemInv.consistent` (`Block.fits_of_le`) and
    `block_size_le` are updated.
* **Lemmas that no longer hold.** `Proof.CStep.reveal_exists`,
  `share_exists` and `exposeClosure_exists` are removed.
  * Their user, `SInvAt.progress`'s `retOut` case
    (`Proof/Progress/Step.lean`), now takes `retOutShareUB`.
  * `Proof/Lower/Progress.ret_progress` proved the C return stuck when
    conversion succeeds and sharing fails. It now gives the source's
    undefined behaviour. Lc and Cfg keep their own stuck return, matched
    by that source UB.
* **Exhaustive case analyses of `C.Step` and `RedUB`.** These gain the
  new rules: `Proof/Progress/Pres.lean`, `Jumps.lean`,
  `Proof/Lower/TInvStep.lean`, `Proof/CStep/AbiEvents.lean` and the
  existing tests that analyse a step to `.wrong`. Those about
  environment responses take `envPlaceUB` apart through its contract,
  shape and coverage premises (`EnvRespOK`).
* **The startup's `InitMem.placed`** (`Main/StartMem.lean`).

  Startup keeps `∃ pl, Consistent` (see `InitMem.placed`). An abstract
  startup memory with a consistent placement but no bounded one is now
  admitted. Before, that memory was no initial state (other layouts of
  the program could be; see `openInit`, `closedInit`). Now it is an open
  initial state (`openInit`,
  at `.wrong` when `StartupOK` fails); a closed start also needs
  `ArgsMem` (`closedInit`), and steps to `.wrong` by `CStep.bootUB`
  when `StartupOK` fails.
  `ImageMem` checks the link addresses of the revealed symbols only
  (`blk.addr = some a`); the proof builds a bounded witness
  for the linked image's memory from the target layout (`StartMem`).
  `StartupOK`'s typed-initialiser test quantifies through `Placement`,
  and so behaves as before in bounded memories. docs/C-SEMANTICS.md's
  *Restrictions*, 1, is rewritten for this, and no text is left saying
  that statics which fit alone but not together have no startup
  memory.
* **`ArgsMem` keeps the bound.** The argument strings and `argv` are
  placed only where a bounded memory stays bounded (`KeepsBound`), so
  from a bounded start no `ArgsMem` moves a private static above the
  bound, and `bootUB` cannot use such a placement.
* **Witnesses of cumulative exhaustion, flipped.**
  * `params_unplaceable_ub` becomes `params_place_beyond`, in
    `SemTestsDeep`. It tests the first placement premise only (one
    four-byte allocation beside the full arguments), not a complete boot;
    the full boot witness is #350.
  * `threadStart_no_room` becomes `threadStart_room_beyond`.
* **Mutant witnesses.** `m4t-start-placed` is retargeted to
  `threadStart_huge_none`, a thread-local object that does not fit
  alone. `ma-boot-params-ub-fires` is retargeted to `params_unfit_ub`:
  `main`'s `argc` declared with alignment 0, which `ArgvParams` does not
  check and no block fits (`Block.Fits` asks `0 < align`), so binding
  fails and `bootParamsUB` fires. This is R1a, its stated domain.

The bridge's escape branches stay, and they still type-check. Whether
their placement-only cases are reachable is not proved (section 1.1).

**Correctness.lean.** Its statement text does not change. The
dependency fingerprints of `RefinesStatement`, `NoStuckStatement` and
`SafeStatement` do (`tests/statement-deps`), because `Placement`,
`Block.Fits`, `KeepsBound` and the new constructors are trusted
dependencies. `VerifiedCCSpec/C/Mem.lean`, `Env.lean`, `Args.lean` and
`Step.lean` are trusted, so the PR is a `TRUSTED:` semantics PR. It gets
a docs/TRUST.md entry.

**Decision 72.** By the conservative extension, every observation in a
memory with a bounded placement is exactly as defined as before, and the
two allocations that are not the units' own keep a bounded memory
bounded. `FragsInBlock` keeps `envPlaceUB` (through `readExpose`),
`initZeroBFUB` and `litZeroBFUB` from a live fragment beyond its block's
end, whose exposure fails at `PtrToInt`'s offset check on main as here:
at that exposure or zero write, none of the three rules applies. These
cases are:

* the two-hole reveal;
* a comparison with a raw pointer above the bound;
* an environment allocation into a hole that an unrevealed local needs,
  judged in the memory before the allocation (`KeepsBound`);
* the placement of `argv` beside a private static, likewise;
* an over-aligned access whose alignment the bound forced.

Tests pin these cases (section 6). An allocation of the units' own
fitting objects that a bounded memory cannot hold failed its placement
premise, and now satisfies it. Executions that go on through a memory with no bounded
placement were undefined before, or had no initial state (abstract
startup), so they are more defined now. In such a memory each #309
fallback fires only when no choice of addresses succeeds (for
`envPlaceUB`, as *One quantifier* states it); the legacy
per-placement rules keep their form (see *One quantifier*; #375).

There, `Aligned` ranges over every consistent placement. This is the
model's way of checking a placement that C17 leaves unspecified: C17
6.3.2.3p7 makes a misaligned object-pointer conversion undefined, and
6.5.3.2p4 an invalid dereference, but neither asks for any particular
quantification. The model keeps the declared alignments and the recorded
comparisons, and an abstract machine with no bound forces no further
alignment. The bound's forcing was an artefact of the bound.

C17 sets no limit on the number of live objects, and its translation
limits (5.2.4.1) are minimums that do not make exhaustion undefined.
R1a and R1b stay model restrictions, under PLAN.md and decision 72.
It can make the model's
existing departures from C17 reachable in executions that the old
placement cutoff ended: deep recursion can now reach a base case that
uses one. Examples are lvcc's composite-pointer conversion, which does
not check the destination's alignment (`(struct S *)((char *)&s + 1)`,
#353), the model's not enforcing effective types (C17 6.5p6–7), and its
documented reading of uninitialised objects (6.3.2.1p2;
docs/C-SEMANTICS.md).

**`Safe`.** The change removes one source of undefined behaviour: the
cumulative placement failure at an allocation of objects that each fit
alone. It does not by itself make any program safe. After such an
allocation the program reaches states that were unreachable before, and
those need their own safety argument: a later reveal with no address
left (R1b), an ordinary undefined operation such as a division by zero,
or an `Aligned` check that a newly admitted placement refutes. For the
last, take `forced_aligned`'s layout and allocate one more byte that
fits alone: the old allocation was undefined, the new one succeeds and
admits a placement of `x` at `2 ^ 47 + 4`, so a later cast of its
`char *` to `long *` can be undefined with no reveal at all. A and B
meet `SafeAt`'s premise only for an `E` under which no allowed execution
from any `ImageStart` is undefined; for an `E` that admits the
recursion, A needs #350's proof, and B the corresponding universal
proof.

**Milestone 8.** (iii) removes one obstacle. The source no longer
requires the target to give a frame room for the cumulative unrevealed
objects of the source, so register promotion, dead-object elimination,
scalar replacement and tail calls can let the target hold fewer objects
than the source. Other obligations remain:

* **Recorded comparisons.** A pass that drops or merges a block must
  preserve them. `observe` can record adjacency of unrevealed blocks.
* **Later reveals and sharing closures.** These must still find their
  objects.
* **Placements for eliminated blocks, even in bounded memories.** If a
  pass removes a private local and gives its hole to another object, the
  new target address may be impossible in every bounded source
  placement, which breaks a reveal, a comparison or a forced alignment
  even when nothing observes the removed local. The pass must extend the
  target layout to a source placement for the observations, keeping the
  relevant lifetime intervals.
* **The choice oracle's monotonicity needs boundedness.**
  CHOICE-ORACLE.md takes the placements that count to only shrink. When
  a memory loses its last bounded placement the set can grow (unbounded
  placements start to count), so that proof needs a boundedness
  hypothesis. Its whole-run placement argument (König's lemma) uses the
  finite address domain too, and without a bounded-run premise the
  implication fails: in an unbounded run whose activations each record
  `&x + 1 == parent` as true, every finite prefix has a placement (its
  oldest block high enough) but the whole run has none. So it needs a
  bounded-run premise or a change to the oracle's design.
* **R1a still applies to an oversized dead object.**

Letting the bridge's `MemInv` admit source blocks without a target
address is part of that work, not all of it.

## 3. Comparison

| | (i) release | (ii) matched fault | (iii) with `Placement` |
|---|---|---|---|
| A (unsigned), after `tr₀`, for a matched invocation | target released | target must fault (or did earlier) | target diverges, or faults after a prefix, given no compatible `.ub` or `.envBad` release and every remaining witness the divergence (#350; not stuck) |
| B, matched | target released | target must fault (or did earlier) | target's trace has the `.retOut` of 0, or faults after a prefix, given no compatible release and every remaining witness reaching it |
| new source state | yes | yes | no; seven UB rules for a failed reveal, and `KeepsBound` for two allocations |
| `Behaviour.lean` | changes, and `Improves` stops composing | unchanged | unchanged |
| `Correctness.lean` statement text | would change (`SafeAt`, to carry the release) | unchanged | unchanged |
| decision 72 | more defined | more defined | conservative: observations unchanged in bounded memories, environment allocation and `argv` keep them bounded; for the units' fresh allocations see `alloc_consistent` and its hypotheses, and for startup `InitMem.placed` |
| milestone 8 | composition unresolved | a source fault justifies no target behaviour but a matching or earlier fault | removes the cumulative-allocation obstacle; comparison, reveal and lifetime obligations remain |
| left undefined | placement-unrelated failures | placement-unrelated failures | the same, plus R1a (`¬ Block.Fits`) and R1b (no address left, only beyond a bounded memory) |

## 4. Decision

Option (iii), as a conservative extension:

* **It is the only option that keeps the source outcomes C17 gives A
  and B**: unsigned recursive divergence and a return of 0 (C17 5.1.2.3,
  6.2.5p9, 6.5.2.2p11, 5.1.2.2.3p1). The compiled outcomes are then
  constrained by them, subject to the theorem's guard-fault and release
  clauses, and given that every relevant source behaviour is that
  outcome (section 2.3).
* **It needs no statement-text review.** It changes trusted definitions
  in `Mem.lean`, `Env.lean` and `Args.lean`, six UB rules in
  `Step.lean` and one in `Expr.lean` (`RedUB.litZeroBFUB`), and neither
  `Behaviour.lean` nor `Correctness.lean`.
* **It is never less defined than before (decision 72).**
* **It follows the *Lazy addresses* principle.** Concrete addresses are
  chosen lazily, so an address that is never observed has no bound
  beyond fitting alone, while no bounded placement exists. The
  hypothetical placements still constrain what can be observed.

## 5. Follow-ups (not in the phase-2 PR)

* **R1b as a matched fault (#313).** This needs four things:
  * a counterfactual reveal with no bound, defined explicitly;
  * fault transitions at the consuming steps (conversion, call, return,
    and every other site of the R1b inventory (section 2.3, *What stays
    undefined*), explicit initialisers and zero steps included), and a
    decision for the startup case, which `StartupOK` classifies before
    any step (#313 must say whether it covers it), keeping the events already made and the
    other, non-resource failures. A failed attempt emits no event of its
    own: `initZeroVolUB` no `.vol`, `retOutShareUB` no `.retOut`, while
    a volatile read-modify-write may have emitted its read. The fault
    must classify the attempt explicitly and never make a failed access
    or return look completed. For an environment response, today's
    `envPlaceUB` records the whole response, the failing read and the
    operations after it included; #313 must represent the executed
    prefix of the response without claiming that the read or anything
    after it happened;
  * the bridge's converse lemma at reveals;
  * a statement of what milestone-8 passes owe when they remove a block
    or fold an address computation without revealing it (section 2.3,
    R1b).
* **R1a.** An object that does not fit alone could fault too, at each
  of its entry points. This is deferred until a program needs it.
* **Every execution of A is UB-free (#350).** A proof by inversion of
  `C.Step` over A's reachable states, with further witnesses for B (its
  open `retOut` of 0), for a callback whose parameter cannot be placed
  (a covered scalar parameter with a synthetic unfit layout: a by-value
  aggregate parameter is not covered, so it takes `callInUncovered`, and
  C17 6.7.5p2 rules out making the alignment with `_Alignas`), for an
  oversized aggregate parameter of an internal call, for a full boot binding `argc` and `argv` beside arguments
  that fill the space, and for volatile zero initialisations whose
  `.wrong` branch proves the first element's reveal fails.
* **Existential legacy per-placement rules (#375, linked to #313).**
  `RedUB.placed`, `volUB` and the other legacy rules of section 2.3 stay
  demonic over exhaustion in memories with no bounded placement.
* **The freshness invariant.** Recorded comparisons name only blocks
  below `next`.

## 6. Phase 2 for option (iii)

As implemented, the trusted changes are separate `TRUSTED:` commits,
with proof work between them. The steps are:

1. `VerifiedCCSpec/C/Mem.lean`:
   * `Block.Fits`, the new `Consistent`, `Bounded`, `Placement`,
     `placement_of_bounded`, `placement_of_consistent` and `KeepsBound`;
   * `Placement` in `ValidAddr`, `PlaceWith` and `Aligned`;
   * `PtrInBlock` and `FragsInBlock`, asked by `EnvPlaceFail.readExpose`,
     `initZeroBFUB` and `litZeroBFUB`, and `ByteMayRead`, asked by
     `readExpose`;
   * the docstrings of `addrBound`, `Consistent` and `ValidAddr`.

   `VerifiedCCSpec/C/Env.lean`: `KeepsBound` in `EnvOps.alloc`,
   `EnvBadOps.allocBad`, and the allocation prefixes `EnvBadOps.alloc`
   and `EnvPlaceFail.alloc`; `EnvPlaceFail` (`readExpose`, `readClosure`).
   `VerifiedCCSpec/C/Args.lean`: `KeepsBound` in `ArgsMem`.
2. `VerifiedCCSpec/C/Step.lean`:
   * the rules `retOutShareUB`, `asmPlaceUB`, `asmS0PlaceUB`,
     `initZeroVolUB`, `initZeroBFUB` and `envPlaceUB` (with `envRespOps`
     and `EnvRespOK`), and `RedUB.litZeroBFUB` in `Expr.lean`, each
     firing only when no choice of addresses succeeds (`envPlaceUB` as in
     section 2.3);
   * the docstrings of `AllocLocals`, `vlaAllocUB` and `allocaUB`: only
     the placement component changes;
   * `Closed.lean` (`bootParamsUB`) and `Tls.lean` likewise.
3. docs/C-SEMANTICS.md:
   * *Lazy addresses, exposure, placements*: the extension, and the
     `Aligned` note;
   * *Restrictions* 1 as R1a and R1b;
   * the references to the placement UB rules.

   docs/TRUST.md gets an entry for the trusted change.
4. The proofs of section 2.3, and the refreshed dependency fingerprints
   of `RefinesStatement`, `NoStuckStatement` and `SafeStatement`
   (`tests/statement-deps`).
5. Witness tests, in `VerifiedCC/C/SemTestsDeep.lean` unless another
   module is named (`SemTestsPlacement`, `SemTestsRecursion`,
   `SemTestsR3`, `SemTestsVla`, `SemTestsMainArgv`, `SemTestsCompLit`,
   `SemTestsTls`):
   * **Any depth.** `Proof.CStep.alloc_consistent`; `deep_places` and
     `deep_recursion_places` (`2 ^ 50` live four-byte objects have a
     placement); `params_place_beyond`.
   * **A diverges.** See `SemTestsRecursion.recursion_diverges` (on the
     open semantics, for its own linked program): from `atBody` with
     `SemTestsRecursion.Inv` (`MInv`, no comparison, `f`'s exact block,
     and `n`'s block a live writable four-byte object of alignment 4
     holding an integer), at any depth, one call
     (`SemTestsRecursion.cycle`: the designator, the read of `n`, the
     unsigned add, `CallStep.internal` and `BindParams` with
     `alloc_consistent`) reaches the next activation silently, so
     `Behaves.diverge_of_cycle` gives `.diverge []`. It is a suffix
     witness: it starts inside `f` at a synthetic activation satisfying
     `SemTestsRecursion.Inv` (the memory invariant, `f`'s block, a live
     four-byte parameter holding an integer), not at `main`'s entry
     through an accepted `callIn`. It exhibits a UB-free infinite
     execution, which before #309 did not exist: an execution that kept
     entering recursive activations from that fixture was undefined at
     about `2 ^ 45` frames. It does not show that *no*
     execution is undefined, nor reach the activation from startup
     (`InitMem` reveals and shares `f`'s block, which `Inv` excludes);
     both are #350.
   * **Revealed addresses keep the bound.** `reveal_below_bound` and
     `ptrToInt_below_bound`, the bound with `≤` and the whole block, plus
     `long_ptrToInt_defined` (`SemTestsR3`).
   * **R1b.** `reveal_full_none`: the memory has a placement, and no
     reveal of its unrevealed block exists.
   * **The conservative extension, one test per case, each with a mutant
     that drops `Placement`'s implication at that site**, in
     `SemTestsPlacement`, which imports only trusted specification
     modules (`Mem`, through `Env` and `Args`) so that no proof rejects a
     mutant first:
     * two holes: after any reveal of `x`, `y` can still be revealed
       (`two_holes_reveal`; mutant `rf-validaddr-placement`);
     * a comparison of `&x` with `2 ^ 47 + 1` is false, and `x` can then
       be revealed (`cmp_high_false`, `cmp_high_then_reveal`;
       `rf-placewith-placement`);
     * `ValidAddr` rejects the hole that an unrevealed local needs, in
       the memory with the environment's block (`env_alloc_hole_invalid`;
       `rf-validaddr-placement-env`, a second witness for the
       `ValidAddr` mutation; the operation is `env_alloc_keeps_bound`);
     * an access every bounded placement aligns is aligned
       (`forced_aligned`; `rf-aligned-placement`).
   * **The bound kept before a step that is not the units' allocation**
     (`SemTestsPlacement`, on the helper `one_hole`): an environment
     allocation into a bounded memory's only hole is not permitted, and
     is `allocBad` (`env_alloc_keeps_bound`, mutant
     `rf-envalloc-keepsbound`); one into a memory with no bounded
     placement is permitted (`env_alloc_unbounded_ok`,
     `rf-envalloc-bounded`); and no `argv` takes a private static's only
     bounded slot (`argv_keeps_bound`, `rf-argsmem-keepsbound`).
   * **Beyond a bounded memory** (`SemTestsPlacement`): a reveal that
     succeeds (`unbounded_reveal`), a comparison true only above the
     bound (`unbounded_cmp_true`), and an alignment check an unbounded
     placement refutes (`unbounded_misaligned`).
   * **The new UB rules, one positive and one negative each**
     (`SemTestsDeep`):
     * `init_zero_vol_full_ub` (`initZeroVolUB` beside a revealed block
       filling the space; `rf-initzerovol-ub`), with the negative
       `vol_zero_not_silent` (`SemTestsVolatile`);
     * `bf_zero_place_ub`, `bf_zero_not_ub` (`SemTestsBitfields`,
       `rf-initzerobf-ub`); `lit_bf_zero_place_ub`, `lit_bf_zero_not_ub`
       (`SemTestsCompLitBF`, `rf-litzerobf-ub`);
     * for a fragment beyond its block's end, which is no exhaustion:
       `bf_zero_oob_not_ub` (`rf-initzerobf-inblock`),
       `lit_bf_zero_oob_not_ub` (`rf-litzerobf-inblock`) and
       `env_read_oob_not_ub` (`rf-envplace-inblock`);
     * for a reported byte no consistent placement gives:
       `env_read_expose_wrong_byte` (`rf-envplace-expose-byte`);
     * `asm_s0_place_ub`, `asm_place_ub` (`rf-asms0place-ub`,
       `rf-asmplace-ub`), whose negatives are the existing
       `asm_unplaced_not_ub` and `asm_unplaced_operand_not_ub`
       (`SemTestsAsm`);
     * `ret_out_share_ub` (an `int` return of 0 whose closure must share
       a block a shared pointer reaches; `rf-retoutshare-ub`), and
       `ret_choice_not_ub`, a return where one conversion choice leaves
       the closure no address and another completes, which steps normally
       (`rf-retoutshare-demonic` restores the per-choice form);
     * the environment witnesses, see the `envPlaceUB` declarations of
       `SemTestsDeep` (`env_read_*`, `env_ret_*`) and
       `SemTestsAbiShape.callIn_unread_not_respOK`; their mutants are in
       MUTATIONS.md.
       The negative `env_read_no_place_ub` is a plain successful read of an integer byte,
       which needs no reveal; it does not exercise a fragment whose
       reveal succeeds. A fixture with two choices was not tractable, so
       the per-choice mutant of `envPlaceUB` has no killer yet; the
       choice test is on #350.
   * **The size boundary.** At alignment 16, `2 ^ 47 - 16` bytes fit and
     `2 ^ 47 - 15` do not (`fits_exact` in `SemTestsPlacement`,
     `rf-fits-align`); an `alloca` of `2 ^ 47 - 16` steps normally and
     one of `2 ^ 47 - 15` is undefined (`alloca_fits_exactly`,
     `SemTestsVla`).
   * **Startup.** `params_unfit_ub` (`SemTestsMainArgv`, mutant
     `ma-boot-params-ub-fires`).
   * **The kept UB witnesses.** `alloca_huge_ub` and
     `vla_alloc_unplaceable_ub` (`SemTestsVla`) and `stmt_expr_alloc_ub`
     (`SemTestsCompLit`) stay. `stmt_expr_ub_rmw_blocked`
     (`SemTestsAtomics`) stays as a sequencing check.
   * **Thread start.** `threadStart_room_beyond` and
     `threadStart_huge_none` (`SemTestsTls`).
6. Build only the modules touched and their dependents.
