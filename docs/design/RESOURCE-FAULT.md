# Running out of address space at a call (issue #309)

Status: option (iii) chosen, refined into a conservative extension
(`Mem.Placement`, section 2.3). These are the coordinator's rulings of
2026-12-17. They are within its delegation, because no
`Correctness.lean` text changes. The rejected options are kept in
section 2 as short paragraphs, each with the reason that decided it.
The follow-up for R1b is #313. Phase 2, the TRUSTED semantics change and
then the proofs, is section 6.

Declarations are cited by name, not line, except where a line is the
only way to point at a proof branch. Lines are at `origin/main`
366dc4a1c.

## 1. The problem

Today an automatic object that no placement can hold is undefined
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*, 1). Each
relation that allocates asks for a placement of the memory with its new
blocks, `∃ pl, Mem.Consistent m' pl`. The relations are:

* `C.AllocLocals.cons`, one block per local. `Step.block`, `Enter`
  (`goto`, `switch`) and `Step.stmtExprS` use it. A block-scope compound
  literal is such a local too.
* `C.BindParams.cons`, `consFlt` and `consAgg`, one block per
  parameter. Internal calls (`CallStep.internal`, `CallStep.internalVa`),
  callbacks (`Step.callIn`) and `main`'s parameters (`CStep.boot`) use
  them.
* `CallStep.internalVa`: the register-save area and the overflow area of
  a variadic call, checked together.
* `Step.vlaAllocV` and `Step.alloca`.
* `ArgsMem` (`VerifiedCCSpec/C/Args.lean`): the argument strings and
  `argv`, checked together. These blocks are revealed at the addresses
  the environment chose.
* `ThreadStart` (`VerifiedCCSpec/C/Tls.lean`): a thread's instances of
  the thread-local objects.
* `EnvOps.alloc` (`VerifiedCCSpec/C/Env.lean`): an environment
  allocation, through `ValidAddr` of the memory with the new block.
* `InitMem.placed` (`VerifiedCCSpec/C/Program.lean`): the startup
  memory's symbols, strings and environment statics.

`Mem.Consistent` puts every block, revealed or not, inside
`(0, addrBound]`, with `addrBound = 2 ^ 47`, and disjoint from every
block whose lifetime overlaps.

When the placement fails, the outcome depends on the site:

* **An undefined-behaviour transition** for an otherwise-valid
  allocation. The rules are `Step.blockUB`, `gotoUB`, `switchEnterUB`,
  `stmtExprUB`, `gotoInUB`, `vlaAllocUB`, `allocaUB`, `callUB` (through
  `¬ ∃ CallStep`), `callInUB` and `CStep.bootParamsUB`. Each of these
  rules also fires for failures that have nothing to do with placement:
  * an indeterminate or wrapped size;
  * a call whose type does not match its definition;
  * a false precondition in an external call's contract.

  Those cases stay undefined. Only the placement component is at issue
  here.
* **An inadmissible start.** An `ArgsMem` that cannot be placed is not an
  initial state (`closedInit`).
* **An unavailable judgment.** There is no multithreaded semantics yet,
  and the open semantics refuses a thread-start event. So a failed
  `ThreadStart` is a relation that does not hold, not a transition.
* **An environment violation.** An environment allocation with no valid
  address is `EnvBadOps.allocBad`.

So the live objects of an execution may total at most about `2 ^ 47`
bytes.

The issue's first example, `int f(int n) { return f(n + 1); }`, overflows
`n` after `2 ^ 31` calls (C17 6.5p5), long before the address space is
full. This note uses an unsigned counter instead. On x86-64 LP64, the
target, `unsigned long` has 64 bits.

```c
/* A: unbounded recursion; each activation keeps a four-byte parameter */
unsigned f(unsigned n) { return f(n + 1u); }
int main(void) { return (int)f(0); }

/* B: deep recursion that terminates */
unsigned long g(unsigned long n) { if (n == 0) return 0; unsigned long r = g(n - 1); return r; }
int main(void) { return (int)g(1UL << 50); }
```

In C17's abstract machine, A runs for ever. B's `main` returns 0. In
lvcc's source semantics both are undefined once their live parameters
and locals fill `2 ^ 47` bytes: about `2 ^ 45` frames for A and `2 ^ 43`
for B.

In the open semantics, `tr₀` is the trace up to the environment's
accepted call of `main`. That call is the event `callIn` at `main`'s
loaded address, carrying the operations before it. Closed startup emits
no such event, and there `tr₀` is empty. Undefined behaviour after `tr₀`
has two consequences:

* `Beh.Improves` releases every target continuation of `tr₀`, and also
  permits a target fault at any prefix of it.
* `SafeAt` does not apply to the program at all, because one of its
  executions is undefined.

### 1.1 What the target does, and what the theorems already allow

* **The target's stack.** It is fixed (`Link.Linked.Stack`), with an
  unmapped guard below it. The only permitted fault is
  `Open.Step.guard`, a stack access into the guard. That rule also asks
  for `GuardFault` and `StackFaultAt`, and the fetch and interception
  premises. The code generator grows each frame in probe intervals of
  the guard's width (`Frame.grow`), so exhaustion is always seen in the
  guard.
* **Source faults are permitted.** `Beh.Improves` permits a target
  fault after any trace prefix the source can produce (its third
  clause). `SafeAt`'s conclusion has the same clause, and also the
  release after an `envBad` prefix. `LTS.fault` is the target's own:
  "Source semantics have none".
* **`BSim`.** It releases the target at a source `SilentBad`, which is
  `ub ∨ envBad`. The fault case of `BSim.refines` first matches the
  target's prefix (`sim.star`), and then needs no further source step.
* **Today the target cannot outlive the source's placement.** The
  bridge's memory invariant gives every source block a target address
  below `2 ^ 47` (`MemInv.consistent`: the target addresses are a
  consistent placement). Each intermediate language shares `C.Mem` and
  has the same allocation premise, and every pass so far allocates one
  block for one block.
* **The bridge's source-UB branches.** The bridge takes the source's
  undefined behaviour at a failed allocation in several branches:
  `SlotStep.allocSim`; `callIn_case` in `Bridge/StepWait.lean`, but not
  `callInFault_case`, whose target has already faulted; and the
  `¬ ∃ CallStep` branch in `Bridge/StepCall.lean`. The last also covers
  real contract failures of external calls, so it is reachable. For the
  placement component of an otherwise-valid allocation that the target
  made, these branches are unreachable, but no lemma says so.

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
* **It changes the statement text of `SafeAt`.**

### Rejected: (ii), a source resource fault that the target must match

This option adds the same state and split, with no change to
`Behaviour.lean`. A source `fault tr` is an outcome, which the target
matches or precedes by an earlier fault.

Rejected because:

* **It forbids optimisations.** No target execution may continue past
  a source fault. That rules out tail calls, which would make A loop,
  and every transformation that lets a frame hold less than the source's
  live objects: register promotion, dead-object elimination and scalar
  replacement. docs/C-SEMANTICS.md, *Lazy addresses*, promises those
  transformations.
* **The theorem says the wrong thing for A and B.** It says that their
  compiled code faults, not that A runs for ever and B returns 0.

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
* **Where it adds a fault, it adds nothing useful.** At a site that was
  stuck, it gives `NoStuckStatement` a new witness. At a callback, it
  would emit an event that was not admissible.

### 2.3 Option (iii): no bound on where an unrevealed block is placed

The bound exists so that a revealed address is a real address of the
target (`Mem.addrBound`'s docstring). An address that is never revealed
is never printed, never passed to the environment and never converted to
an integer. So nothing requires it to be below `2 ^ 47`. But it does
constrain the placement evidence that comparisons and alignment checks
use, and that is why option (iii) needs the conservative extension below.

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
  `unfold` and `infer_instance`. Membership in an `Option` is decidable,
  so the tests' `decide` proofs of placements still go through.
  `Block.fits_of_le` and `Block.placed_of_le` turn the old numeric bound
  into the new conjuncts. The first two conjuncts say exactly that some
  nonzero multiple of the alignment has the whole block below the bound,
  and the least such multiple is the alignment.
* **`Consistent` with `Bounded` is the old `Consistent`.** The old
  definition is `Consistent ∧ Bounded`, since `Bounded` gives `Fits`.
* **The observations range over `Placement`.** A reveal
  (`ValidAddr`'s `∃ pl, Placement m pl ∧ pl b = a`), a comparison
  (`PlaceWith`, and so `MayAlias` and `PtrEq`) and an alignment check
  (`Aligned`'s `∀ pl, Placement m pl → …`) all do. Through `ValidAddr`,
  so do `RevealMore` and therefore `RedUB.placed`, `volUB`, `atomicUB`,
  `atomicVolUB`, `volRMWUB`, `exprAggUB`, the asm rules,
  `EnvOps.alloc`/`allocBad` and `StartupOK`.
* **The allocation premises still ask `∃ pl, Consistent m' pl`.** A
  placement that counts exists exactly when a consistent one does
  (`placement_of_consistent`). So no memory that `Consistent` admits is
  stranded.

What this means:

* **Bounded memories behave exactly as before.** In a memory with a
  bounded placement, the placements that count are the bounded ones, so
  every observation means what it meant before #309. Every memory the
  semantics reached before #309 had a bounded placement.
* **The rest is new, not lost.** A memory with no bounded placement is
  reached only by an allocation that used to be undefined: the live
  blocks no longer fit together. Only there may a placement put
  unrevealed blocks above the bound. So the change never makes an
  execution less defined. It defines executions that used to be
  undefined.
* **An unrevealed block** may be placed at any nonzero multiple of its
  alignment, provided that:
  * it fits on its own (`Block.Fits`);
  * it is disjoint from the blocks whose lifetimes overlap it;
  * the recorded comparisons still hold;
  * while a bounded placement exists, it is below the bound.
* **A revealed block stays below the bound**, the whole block, so
  `base + size ≤ 2 ^ 47`. A pointer one past its end may equal `2 ^ 47`.
  A raw `.addr` pointer carries any 64-bit address, as before.
* **`(long)&x` keeps the bound.** When it succeeds, its value is below
  `2 ^ 47` (`ptrToInt_below_bound`). It can fail only for want of an
  address (R1b below).

**Placement survives growth.**
`Proof.CStep.alloc_consistent` (`VerifiedCC/Proof/CStep/Mem.lean`)
states: in a memory with a consistent placement, with no block at or
beyond `next`, whose recorded comparisons do not mention `next`, the
allocation of a block that fits alone has a consistent placement. That
placement is the old one, with the new block above every existing block.
With `placement_of_consistent`, the grown memory then has a placement
that counts:

* a bounded one, if the blocks still fit together, and the recorded
  comparisons hold in it;
* else any consistent one.

The hypothesis about comparisons is a freshness fact. A comparison names
only blocks that exist when it is made. The reachable states keep it,
but no invariant states it yet. The lemma is used only by the witness
tests, whose memories have no comparisons. The proofs that build a
source allocation step get the placement from the target's, as now.

**The allocation UB rules** keep their premises. Their placement
component now fails only for an object that does not fit the address
space on its own (R1a): `alloca(1UL << 47)` (`alloca_huge_ub`),
`({ char big[1UL << 47]; })` (`stmt_expr_alloc_ub`), or a VLA of `1UL << 47`
bytes (`vla_alloc_unplaceable_ub`). Their other failures (sizes, types,
contracts) are as before.

**Steps that a failed reveal would leave stuck.** Before #309 every
live block of a bounded memory could be revealed: take its position in a
bounded placement. That is still so in a memory with a bounded
placement. With none, a reveal can fail. Each reveal site was checked
for an undefined fallback:

* **Sites that already have one.** Conversions have `exprUB` and
  `RedUB.placed`. An external call's `ToAbi` and sharing closure have
  `callUB`. A return's `ToAbiRet` has `retOutUB`. Volatile and atomic
  accesses have `volUB`, `volRMWUB`, `atomicUB` and `atomicVolUB`. A
  volatile initialisation has `initVolUB`. Aggregate nodes have
  `exprAggUB`.
* **Asm operands and accesses.** These happen after `AllPlaced`, where
  every live block is revealed already, so `Reveal.known` always
  applies.
* **Four sites without a fallback**, each with a new rule whose other
  premises are those of the rule it complements:
  * `Step.retOutShareUB`. `retOut` converts (`ToAbiRet`), frees
    `k.scopes`, and then shares the value's closure (`ExposeClosure`).
    The new rule fires when some conversion `m₁ r` exists and the
    closure of `(m₁.freeAll k.scopes)` does not. It keeps `retOut`'s
    non-internal-stack premise, and `retOutUB`'s `noAbiTy … = false`.
    Its quantifier is per conversion. In a memory with a bounded
    placement every closure exists, so this matters only where the old
    semantics was already undefined.
  * `Step.asmPlaceUB` (every operand evaluated) and
    `Step.asmS0PlaceUB` (no operands). `asmEnter`, `asmUB`, `asmVolUB`,
    `asmS0` and `asmS0UB` all evaluate the contract in a completed
    placement, `RevealMore m m₀ ∧ m₀.AllPlaced`, whatever the block's
    memory permission. The new rules fire when no such `m₀` exists. Then
    `AsmItemsOK` and output disjointness are never reached, and nothing
    is decided about them.
  * `Step.initZeroVolUB`. The zero initialisation of a volatile scalar
    subobject (`volatile int a[2] = {};` is split element by element)
    reveals the array. The new rule has `initZeroVol`'s premises, keeps
    the exclusions of complex and `nullptr_t` subobjects, and fires when
    no reveal exists.

**The theorems for A and B**, in the open semantics, for the accepted
call of `main`:

* **A.** The source has an infinite silent execution after `tr₀`, and
  none of its executions is undefined. Every frame's `n` is placeable,
  because nothing is revealed, and the counter is unsigned. So the
  refinement theorem gives every target behaviour as `diverge tr₀`, or a
  fault after a prefix of `tr₀`.
* **B.** The source returns 0 to the environment (`retOut`). The target
  does too, or faults after a prefix.

These guarantees are one-way. Refinement constrains every target
behaviour by some source behaviour. It does not promise that a
particular source divergence is realised. Whatever the environment does
after `retOut` is its own.

In the closed semantics, B's `main` returning is the call `exit(0)`
(`mainRet`), subject to that contract.

`SafeAt` applies to A and B, given an environment under which their
executions are defined. Its conclusion keeps the `envBad` release.

**What stays undefined** (restriction 1, reworded):

* **(R1a)** A single object that does not fit the address space on its
  own, `¬ Block.Fits`, that is `align + size > 2 ^ 47`. Because of the
  alignment, an object somewhat smaller than `2 ^ 47` bytes can fail.
  This happens at any of its entry points (block, jump, statement
  expression, VLA, `alloca`).
* **(R1b)** A reveal for which no address is left. This happens only in
  a memory whose blocks no longer fit below the bound together, which
  the old semantics never reached. The step that needs the reveal is
  undefined: a conversion, an external call, `retOutShareUB`, the asm
  rules or `initZeroVolUB`. An example is a recursion of depth `2 ^ 43`
  in which every frame prints `(void *)&local` of a 16-byte local with
  `printf("%p")`, each call returning, before it descends.

  The target never reaches R1b along a matched execution. Every revealed
  object is in the target's memory, and the bridge reveals at target
  addresses. #313 would make R1b a matched fault in the style of (ii).
  That is sound for reveals, because the target cannot outlive revealed
  objects.

**Proofs broken** (as implemented on `resource-fault-impl`):

* **Projections out of `Consistent`'s first conjunct.**
  * `consistent_of` gains the hypothesis that each revealed address of
    the new memory is below the bound. Its callers are `Shape.pres`,
    `reveal_pres`, `observe_pres`, `free_pres` and the environment's
    allocation.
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
* **Exhaustive case analyses of `C.Step`.** These gain the four rules:
  `Proof/Progress/Pres.lean`, `Jumps.lean`, `Proof/Lower/TInvStep.lean`
  and about a dozen tests.
* **`Placement` in the three observations.**
  * Constructions take `placement_of_bounded`. The bridge's target
    placement is bounded.
  * Uses take `.1`.
* **The startup's `InitMem.placed`** (`Main/StartMem.lean`).

  Startup keeps `∃ pl, Consistent`. An abstract startup memory of
  individually fitting private statics that do not fit together is now
  admitted. Before, there was no initial state: the program had no
  behaviours, and now it has defined ones. A loaded image's statics are
  at target addresses (`ImageStart`), so they are bounded.
  `StartupOK`'s typed-initialiser test quantifies through `Placement`,
  and so behaves as before in bounded memories.
* **Witnesses of cumulative exhaustion, flipped.**
  * `params_unplaceable_ub` becomes `params_place_beyond`, in
    `SemTestsDeep`.
  * `threadStart_no_room` becomes `threadStart_room_beyond`.
* **Mutant witnesses.** `m4t-start-placed` is retargeted to
  `threadStart_huge_none`, a thread-local object that does not fit
  alone. `ma-boot-params-ub-fires` is retargeted to `params_unfit_ub`:
  `main`'s `argc` declared with alignment 0, which `ArgvParams` does not
  check and no block fits (`Block.Fits` asks `0 < align`), so binding
  fails and `bootParamsUB` fires. This is R1a, its stated domain.

The bridge's escape branches stay. The placement-only cases in them are
unreachable, and they still type-check.

**Correctness.lean.** It does not change.
`VerifiedCCSpec/C/Mem.lean` and `Step.lean` are trusted, so the PR is a
`TRUSTED:` semantics PR. It gets a docs/TRUST.md entry.

**Decision 72.** By the conservative extension, every execution through
memories with a bounded placement is exactly as defined as before:

* the two-hole reveal;
* a comparison with a raw pointer above the bound;
* an environment allocation into a hole that an unrevealed local needs;
* an over-aligned access whose alignment the bound forced.

Tests pin these cases (section 6). Executions that go on through a
memory with no bounded placement were undefined before, so they are
more defined now.

There, `Aligned` ranges over every consistent placement. That is the
C17 reading, since 6.3.2.3p7 defines an access only where the address
is aligned, and an abstract machine with no bound forces no alignment.
The bound's forcing was an artefact of the bound, not a C17 guarantee.

C17 sets no limit on the number of live objects (5.2.4.1 is a minimum).
Nothing that C17 leaves undefined is defined.

**`Safe`.** A and B are safe under an environment that keeps them
defined. So is any program whose only undefined behaviour was a
placement failure at an allocation of objects that each fit alone,
unless it later needs a reveal for which no address is left (R1b).

**Milestone 8.** (iii) removes one obstacle. The source no longer
requires the target to give a frame room for the cumulative unrevealed
objects of the source, so register promotion, dead-object elimination,
scalar replacement and tail calls can let the target hold fewer objects
than the source. Other obligations remain:

* **Recorded comparisons.** A pass that drops or merges a block must
  preserve them. `observe` can record adjacency of unrevealed blocks.
* **Later reveals and sharing closures.** These must still find their
  objects.
* **R1a still applies to an oversized dead object.**

These passes also need the bridge's `MemInv` to admit source blocks
without a target address. That is their own work.

## 3. Comparison

| | (i) release | (ii) matched fault | (iii) with `Placement` |
|---|---|---|---|
| A (unsigned), after `tr₀` | target released | target must fault | target diverges, or faults after a prefix |
| B, after `tr₀` | target released | target must fault | target returns 0 (`retOut`), or faults after a prefix |
| new source state | yes | yes | no; four UB rules for a failed reveal |
| `Behaviour.lean` | changes, and `Improves` stops composing | unchanged | unchanged |
| `Correctness.lean` statement text | changes (`SafeAt`) | unchanged | unchanged |
| decision 72 | more defined | more defined | conservative: unchanged in bounded memories, more defined beyond |
| milestone 8 | composition unresolved | no target continuation past a source fault | removes the cumulative-allocation obstacle; comparison, reveal and lifetime obligations remain |
| left undefined | placement-unrelated failures | placement-unrelated failures | the same, plus R1a (`¬ Block.Fits`) and R1b (no address left, only beyond a bounded memory) |

## 4. Decision

Option (iii), as a conservative extension:

* **It is the only option whose theorems say what C17 says of A and B.**
* **It needs no statement-text review.** It changes trusted definitions
  in `Mem.lean` and four UB rules in `Step.lean`, and neither
  `Behaviour.lean` nor `Correctness.lean`.
* **It is never less defined than before (decision 72).**
* **It follows the *Lazy addresses* principle.** An address that is
  never observed does not constrain the layout.

## 5. Follow-ups (not in the phase-2 PR)

* **R1b as a matched fault (#313).** This needs four things:
  * a counterfactual reveal with no bound, defined explicitly;
  * fault transitions at the consuming steps (conversion, call, return,
    asm, volatile zero initialisation), keeping their events and the
    other, non-resource failures;
  * the bridge's converse lemma at reveals;
  * a statement of what milestone-8 passes owe when they fold an
    address computation without revealing it.
* **R1a.** An object that does not fit alone could fault too, at each
  of its entry points. This is deferred until a program needs it.
* **Every execution of A is UB-free (#350).** A proof by inversion of
  `C.Step` over A's reachable states, with further witnesses for B (its
  open `retOut` of 0) and for a callback with an oversized aggregate
  parameter.
* **The freshness invariant.** Recorded comparisons name only blocks
  below `next`. It is needed only if a proof, not a test, uses
  `alloc_consistent`.

## 6. Phase 2 for option (iii)

Semantics first, in one `TRUSTED:` commit, then the proofs:

1. `VerifiedCCSpec/C/Mem.lean`:
   * `Block.Fits`, the new `Consistent`, `Bounded`, `Placement`,
     `placement_of_bounded` and `placement_of_consistent`;
   * `Placement` in `ValidAddr`, `PlaceWith` and `Aligned`;
   * the docstrings of `addrBound`, `Consistent` and `ValidAddr`.
2. `VerifiedCCSpec/C/Step.lean`:
   * the rules `retOutShareUB`, `asmPlaceUB`, `asmS0PlaceUB` and
     `initZeroVolUB`;
   * the docstrings of `AllocLocals`, `vlaAllocUB` and `allocaUB`: only
     the placement component changes;
   * `Closed.lean` (`bootParamsUB`) and `Tls.lean` likewise.
3. docs/C-SEMANTICS.md:
   * *Lazy addresses, exposure, placements*: the extension, and the
     `Aligned` note;
   * *Restrictions* 1 as R1a and R1b;
   * the references to the placement UB rules.

   docs/TRUST.md gets an entry for the trusted change.
4. The proofs of section 2.3.
5. Witness tests (`VerifiedCC/C/SemTestsDeep.lean`, with `SemTestsTls`):
   * **Any depth.** `Proof.CStep.alloc_consistent`; `deep_places` and
     `deep_recursion_places` (`2 ^ 50` live four-byte objects have a
     placement); `params_place_beyond`.
   * **A diverges.** Program A, on the open semantics
     (`SemTestsRecursion.recursion_diverges`): from any activation of `f`
     whose memory has a placement, no comparison, `f`'s block and `n`'s
     block holding an integer, at any depth, one call
     (`SemTestsRecursion.cycle`: the designator, the read of `n`, the
     unsigned add, `CallStep.internal` and `BindParams` with
     `alloc_consistent`) reaches the next activation silently, so
     `Behaves.diverge_of_cycle` gives `.diverge []`. The test exhibits a
     UB-free infinite execution, which before #309 did not exist: every
     execution was undefined at about `2 ^ 45` frames. It does not show
     that *no* execution is undefined; that is #350.
   * **Revealed addresses keep the bound.** `reveal_below_bound` and
     `ptrToInt_below_bound`, the bound with `≤` and the whole block, plus
     `long_ptrToInt_defined`.
   * **R1b.** `reveal_full_none`: the memory has a placement, and no
     reveal of its unrevealed block exists.
   * **The conservative extension, one test per case, each with a mutant
     that drops `Placement`'s implication at that site**, in
     `SemTestsPlacement`, which imports only the memory model so that no
     proof rejects a mutant first:
     * two holes: after any reveal of `x`, `y` can still be revealed
       (`two_holes_reveal`; mutant `rf-validaddr-placement`);
     * a comparison of `&x` with `2 ^ 47 + 1` is false, and `x` can then
       be revealed (`cmp_high_false`, `cmp_high_then_reveal`;
       `rf-placewith-placement`);
     * an environment allocation cannot take the hole that an
       unrevealed local needs (`env_alloc_hole_invalid`;
       `rf-validaddr-placement-env`);
     * an access every bounded placement aligns is aligned
       (`forced_aligned`; `rf-aligned-placement`).
   * **The new UB rule.** `init_zero_vol_full_ub`: `initZeroVolUB` fires
     beside a revealed block filling the space (mutant
     `rf-initzerovol-ub`).
   * **Startup.** `params_unfit_ub` (mutant `ma-boot-params-ub-fires`).
   * **The kept UB witnesses.** `alloca_huge_ub`, `stmt_expr_alloc_ub`
     and `vla_alloc_unplaceable_ub` stay. `stmt_expr_ub_rmw_blocked`
     stays as a sequencing check.
   * **Thread start.** `threadStart_room_beyond` and
     `threadStart_huge_none`.
6. Build only the modules touched and their dependents.
