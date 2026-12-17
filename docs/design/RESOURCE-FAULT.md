# Running out of address space at a call (issue #309)

Status: option (iii) chosen (coordinator's ruling, 2026-12-17, within its
delegation, since no `Correctness.lean` text changes). Phase 2 (the
TRUSTED semantics change, then the proofs) follows section 6. Follow-up
for R1b: #313.

## 1. The problem

Today an automatic object that no placement can hold is undefined
(docs/C-SEMANTICS.md, *Restrictions of the supported domain*, 1). Every
allocation rule of the C semantics asks for a placement of the memory
with the new block:

* `C.AllocLocals.cons` (`VerifiedCCSpec/C/Step.lean:536`), used by
  `Step.block`, `Enter` (`goto`, `switch`) and `Step.stmtExprS`;
* `C.BindParams.cons`, `consFlt` and `consAgg` (`Step.lean:592`), used by
  internal calls (`CallStep`), callbacks (`Step.callIn`) and `main`'s
  parameters (`CStep.bootParams`, `VerifiedCCSpec/C/Closed.lean`);
* `Step.vlaAllocV`, `Step.alloca`, the variadic save area
  (`Step.lean:1034`), `argv` (`VerifiedCCSpec/C/Args.lean:99`) and a
  thread's start (`VerifiedCCSpec/C/Tls.lean:210`).

The premise is `∃ pl, Mem.Consistent (m.alloc …).1 pl`. `Mem.Consistent`
(`VerifiedCCSpec/C/Mem.lean:365`) puts *every* block, revealed or not,
inside `(0, addrBound]` with `addrBound = 2 ^ 47` (`Mem.lean:356`),
disjoint from every block whose lifetime overlaps. When the premise fails
the rule has no step, and an undefined-behaviour rule fires instead:
`Step.blockUB` (`Step.lean:1247`), `gotoUB` (`:1465`), `switchEnterUB`
(`:1717`), `stmtExprUB` (`:1925`), `gotoInUB` (`:1980`), `vlaAllocUB`
(`:1522`), `allocaUB` (`:1567`), `callUB` (`:1683`, through
`¬ ∃ CallStep`), `callInUB` (`:1867`) and `CStep.bootParamsUB`
(`Closed.lean:109`).

So the live automatic objects of a C execution may total at most about
`2 ^ 47` bytes. The two programs of the issue are:

```c
/* A: unbounded recursion */
int f(int n) { return f(n + 1); }
int main(void) { return f(0); }

/* B: deep recursion that terminates */
unsigned long g(unsigned long n) { if (n == 0) return 0; unsigned long r = g(n - 1); return r; }
int main(void) { return (int)g(1UL << 50); }
```

In C17's abstract machine A runs for ever and B exits with 0. In lvcc's
source semantics both are undefined once the live parameters and locals
fill `2 ^ 47` bytes (about `2 ^ 45` frames for A and `2 ^ 43` for B), and
undefined behaviour right after `main` is entered makes the theorems
vacuous from there (`Beh.Improves`, the release clause): today they say
nothing about A or B beyond the environment's call of `main`. Below, `tr₀`
is the trace up to that call (in the open semantics, the event
`callIn main …` with the operations before it).

### 1.1 What the target does, and what the theorems already allow

* The target's stack is fixed (`Link.Linked.Stack`), with an unmapped
  guard below it. A stack access into the guard is the only permitted
  fault (`Open.Step.guard`, state `fault`,
  `VerifiedCCSpec/Target/X64/Open.lean:360`; docs/TARGET-SEMANTICS.md,
  **guard**). The code generator probes each new stack extent, so
  exhaustion is always seen in the guard (docs/TRUST.md, *The guard
  width*).
* `Beh.Improves` (`VerifiedCCSpec/Sem/Behaviour.lean:192`) already
  permits a target fault after **any** trace prefix that the source can
  produce (its third clause). `SafeAt`'s conclusion has the same clause
  (`VerifiedCCSpec/Correctness.lean:584`).
* `LTS.fault` (`Behaviour.lean:93`) is the target's own. The source
  semantics have none ("Source semantics have none").
* `BSim` (`Behaviour.lean:222`) releases the target at a source
  `SilentBad`, which is `ub ∨ envBad`. A target fault needs nothing:
  `BSim.progress` lists `T.fault t` as an escape, and the `fault` case of
  `BSim.refines` (`Behaviour.lean:880`) uses only
  `Behaves.exists_of_star`.
* **Today the target cannot outlive the source's placement.** The
  bridge's memory invariant gives every source block a target address
  below `2 ^ 47`, disjoint from every block whose lifetime overlaps
  (`Bridge.MemInv`, and `MemInv.consistent`, `VerifiedCC/Bridge/Rel.lean:332`:
  the target addresses are a consistent placement). Each intermediate
  language (`Lc`, `Cfg`, `Instr`) shares `C.Mem` and has the same
  allocation premise (`Cfg.AllocSlots`, `Cfg.BindParams`,
  `VerifiedCC/IR/Cfg/Sem.lean:292`; `VerifiedCC/IR/Instr/Sem.lean:193`). All
  passes so far allocate one block for one block, of the same size. The
  bridge still takes the source's undefined behaviour at a failed
  allocation when the target succeeded: `SlotStep.allocSim`
  (`VerifiedCC/Bridge/StepSlot.lean:173`), `callIn` (`Bridge/StepWait.lean:1189`
  and `:1232`) and the call case (`Bridge/StepCall.lean:250`, `:309`). Those
  branches are unreachable in fact, but no lemma says so.

So the question is what the source should do when its placement fails.
The tension is the one in the brief. If the source faults and the target
must match, the proof fails as soon as the target needs less memory than
the source. If the source fault releases the target, the guarantee after
the fault is no better than undefined behaviour's.

## 2. The options

Each option is given with its exact definitions, what the theorems then
say of A and B, the proofs it breaks, whether it changes the statement
text of `VerifiedCCSpec/Correctness.lean`, and how it meets decision 72,
`Safe` and milestone 8. Section 3 compares them, and section 4
recommends one.

The file counts are from `grep` over the tree at `origin/main` 4636a175a,
with tests and the spike left out unless stated. As a measure of what a
new terminal state costs, `C.State.trapped` and its counterparts in the
intermediate languages appear in 40 non-test files.

### 2.1 Option (i): a source resource fault that releases the target

**Definitions.**

* A new source state `C.State.exhausted`, with counterparts
  `Lc.State.exhausted`, `Cfg.State.exhausted` and the `Instr` one.
* `C.openLTS.fault c := c.1 = .exhausted` (and so for `closedLTS`,
  `openLTSA` and `closedLTSA`). The `LTS.fault` docstring loses "Source
  semantics have none".
* The allocation relations are parametrised by the bound:
  `Mem.ConsistentIn (B : Option Nat)`, where `none` drops the
  `pl b + blk.size ≤ B` conjunct, and `Mem.Consistent := ConsistentIn (some addrBound)`.
  `AllocLocals`, `BindParams`, `Enter` and `CallStep` take `B` and pass
  it to their placement premise. Every UB rule of section 1 splits in two:
  ```
  | blockFault : (¬ ∃ a' m' bs, AllocLocals L (some addrBound) a m xs a' m' bs) →
                 (∃ a' m' bs, AllocLocals L none a m xs a' m' bs) →
                 Step (.stmt (.block xs body) k a stk m) none .exhausted
  | blockUB    : (sizes as now) → (¬ ∃ a' m' bs, AllocLocals L none a m xs a' m' bs) →
                 Step (.stmt (.block xs body) k a stk m) none .wrong
  ```
  The same split applies to `gotoUB`, `switchEnterUB`, `stmtExprUB`,
  `gotoInUB`, `callUB`, `callInUB`, `bootParamsUB`, `vlaAllocUB`,
  `allocaUB` and the variadic, `argv` and thread-start premises, and to
  the intermediate languages' `scopeUB`, `allocUB`, `callUB`/`callWrong`
  and `callInUB`. `callUB` keeps the undefined calls (wrong type,
  indeterminate argument, contract) by asking `¬ ∃ CallStep none`.
* In `Behaviour.lean`, a source fault releases the target as `ub` and
  `envBad` do:
  ```
  def Beh.Improves (bt bs : Beh ε) : Prop :=
    bt = bs ∨ (∃ tr, (bs = .ub tr ∨ bs = .envBad tr ∨ bs = .fault tr) ∧ bt.HasPrefix tr) ∨
    (∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)
  def SilentBad (S : LTS σ ε) (s : σ) : Prop :=
    ∃ s', Star S s [] s' ∧ (S.ub s' ∨ S.envBad s' ∨ S.fault s')
  ```
  and `BadAfter` likewise. `Safe` is unchanged (`∀ tr, ¬ Behaves S s (.ub tr)`),
  so an exhausting program can be safe.

**The theorems for A and B.** In both, the source's only behaviour that
extends `tr₀` is `fault tr₀`. `Refines` then permits every target behaviour, so the
refinement theorem says nothing more than today. `SafeAt` would have to
gain the release (below), and then it says nothing either. The only gain
is that A and B count as safe.

**Proofs broken.** The new state is about 40 to 47 non-test files, as
`trapped` was. Parametrising the four relations touches the 55 non-test
files that use `AllocLocals`, `BindParams`, `Enter`, `CallStep` or
`AllocSlots` (81 with tests). The rule split touches every proof that
names one of the UB rules: 8 files for `blockUB`, 9 for `gotoUB` and
`switchEnterUB`, 31 for `callUB`, 15 for `callInUB`, and 4 each for
`stmtExprUB`, `gotoInUB`, `vlaAllocUB` and `allocaUB`. Most of those are
the mechanical transfer between passes (`Proof/Lower`, `Proof/Linearise`,
`Proof/Ssa`). The source progress proof (`Proof/Progress/Step.lean`,
`Jumps.lean`, `Pres.lean`, `Expr.lean`) gains a third case at each
allocation. `Behaviour.lean`: `BadAfter.of_silentBad`, `BadAfter.improves`,
`Beh.Improves.trans` and the `BSim.refines` cases change, roughly 10
lemmas. The bridge's escapes keep working, because the source's failure
still releases. Rough size: 60 to 80 files, 2 to 4 kLoC of churn, mostly
mechanical.

**Correctness.lean.** It changes. `SafeAt`'s conclusion
(`Correctness.lean:584`) must add `∨ ∃ tr, bs = .fault tr ∧ bt.HasPrefix tr`,
since a safe source can now fault and the target is then released. The
module documentation's reading of `Sem.Beh.Improves` (`:73`–`:77`) changes
too. This waits for Kim.

**Decision 72.** It only makes us more defined: undefined behaviour
becomes a resource fault. A resource fault is not an outcome C17
excludes, because C17 1p2 leaves out "the size or complexity of a program
and its data that will exceed the capacity of any specific
data-processing system". The entry would cite 1p2.

**`Safe`.** A and B become safe. But `SafeAt`'s conclusion is then no
better than today's for them.

**Milestone 8.** It constrains nothing. The target is released at the
source's fault.

### 2.2 Option (ii): a source resource fault that the target must match

**Definitions.** These are as (i): the state `exhausted`,
`openLTS.fault`, the bound parameter and the rule split. The difference
is that `Behaviour.lean` does **not** change: no change to `Improves`,
`SilentBad`, `BadAfter`, `BSim` or `Safe`. A source `fault tr` is an
outcome like `term tr`. A target matches it by `bt = bs`, or faults
earlier by the existing third clause of `Improves`.

**The theorems for A and B.** The source's only behaviour that extends
`tr₀` is `fault tr₀`. The target must fault, after `tr₀` or a prefix of
it. Neither program makes an event inside `main`
before it faults. The theorem says: "the
compiled program faults". Neither "runs for ever" (A) nor "exits 0" (B)
is permitted. For a downstream semantics without a bound, lvcc's source
behaviour is that semantics' behaviour cut at a resource fault. Its user
must relate the two, which is exactly the relation the target already
has to the source.

**Proofs broken.** The cost is everything in (i) except `Behaviour.lean`.
In addition, the bridge must show that the target cannot get past a
failed source placement:

* `SlotStep.allocSim` (`Bridge/StepSlot.lean:173`): if the target has
  reached `.alloc ss` in a frame that fits, the slots' target addresses
  extend `MemInv` and give a placement of the new memory, so the source's
  `allocUB`/`allocFault` branch is impossible.
* `callIn_case` and its sibling (`Bridge/StepWait.lean:1189`, `:1232`): if
  the target's frame fits (`hlo : FL.stackLo + fl.size ≤ sp'`), the
  source binds. This is the converse of `bind_sim`
  (`Bridge/CallLemmas.lean:534`), which today takes the source's
  `BindParams` as a hypothesis.
* The internal call (`Bridge/StepCall.lean:250`, `hfit`): the same.

These are four lemmas of a few hundred lines in all. The intermediate
passes map `fault` to `fault`, which is the same mechanical transfer as
for UB. Rough size: 55 to 75 files, 2.5 to 4.5 kLoC, of which about 0.5
kLoC is real proof in the bridge.

**Correctness.lean.** No statement text changes. `RefinesAt`,
`NoStuckStatement` and `SafeAt` already read the source's `fault` through
`Behaves` and `bt = bs`. Their documentation should say that the source
can fault too (`:73`–`:77`, `:562`–`:564`). That is docstring text, not
statement text.

**Decision 72.** The same as (i).

**`Safe`.** A and B are safe. `SafeAt` says that the target faults.

**Milestone 8.** This is where (ii) costs. The proof needs every target
to use at least as much memory as the source at each step, and several
milestone-8 passes break that:

* **Tail calls**: A compiled with tail calls loops for ever, but the
  source faults. That cannot be proved, so tail calls are forbidden.
* **Promotion of stack slots to registers, scalar replacement of
  aggregates, dead-store and dead-object elimination**: the target frame
  is smaller than the source's footprint, so the target outlives the
  source. B with `r` promoted to a register, and a dead `char buf[4000]`
  dropped from each frame, can terminate where the source faults. These
  passes stay possible only if the frame keeps reserving the bytes of
  every removed object. That costs stack and nothing else, since the
  reserved bytes are never touched. But the bridge would have to map
  "ghost" blocks to them.
* **Inlining** is fine. The callee's objects live in the caller's frame,
  which is no smaller.

The entry would need "*forbids* tail calls, and any shrinking of a frame
below the source footprint of its activation". docs/C-SEMANTICS.md
already says the opposite of the second part (*Lazy addresses*: "An
address that is never observed never constrains the layout, which is
what lets the compiler keep objects in registers, merge slots, or remove
allocations").

### 2.3 Option (iii): no bound on where an unrevealed block may be placed

The brief's option (iii) lets a source run with more room match a target
that carries on past the source's exhaustion. The bound exists for one
reason: a revealed address must be a real address of the target
(`Mem.addrBound`'s docstring: "the only memory a loaded image maps"). An
address that is never revealed is never observed, so nothing requires it
to be below `2 ^ 47`, or to be a 64-bit number at all. Option (iii)
therefore keeps the bound only where an address is observed.

**Definitions.** `Mem.Consistent` changes, and two UB rules are added
(below, *Steps that a failed reveal would leave stuck*):

```
/-- `blk` fits the address space: on its own, at the least nonzero multiple
of its (positive) alignment, the whole block, one past its end included,
lies below the bound; and if its address is revealed, it lies below the
bound there. -/
def Block.Fits (blk : Block) : Prop :=
  0 < blk.align ∧ blk.align + blk.size ≤ addrBound ∧ ∀ a ∈ blk.addr, a + blk.size ≤ addrBound

def Consistent (m : Mem) (pl : BlockId → Nat) : Prop :=
  (∀ b blk, m.blocks b = some blk → pl b % blk.align = 0 ∧ 0 < pl b ∧ blk.Fits ∧
    ∀ a, blk.addr = some a → pl b = a) ∧
  (disjointness, unchanged) ∧ (recorded comparisons, unchanged)
```

`Block.Fits` does not mention the placement, and is decidable, so the
tests' `decide` proofs of placements still work. Its first two conjuncts
say exactly that some nonzero multiple `a` of the alignment has
`a + size ≤ addrBound`: the least such `a` is the alignment.

* An **unrevealed** block may be placed at any nonzero multiple of its
  alignment in `ℕ`, provided it fits the address space on its own.
* A **revealed** block stays below the bound. `Mem.ValidAddr`
  (`Mem.lean:377`) is unchanged: it still asks `a + blk.size ≤ addrBound`
  of every address it reveals, and disjointness from every revealed block
  whose lifetime overlaps. So `(long)&x` stays defined
  (`long_ptrToInt_defined`), and every address the units or the
  environment see is in the canonical lower half.

No new state, no change to `Behaviour.lean` and no change to
`Correctness.lean`. The allocation premises stay as they are. They now
hold whenever the memory has a placement and the new block fits alone:
put it above every existing block. Phase 2 proves this as a lemma,
`Mem.alloc_consistent`. The UB rules of section 1 stay too, but they now
fire only for a single object that does not fit the address space on its
own, such as `alloca(2 ^ 47)` (`alloca_huge_ub`),
`({ char big[2 ^ 47]; })` (`stmt_expr_alloc_ub`) or a VLA of `2 ^ 47`
bytes (`vla_alloc_unplaceable_ub`). These tests keep their meaning,
because `Block.Fits` asks `align + size ≤ 2 ^ 47`.

**Steps that a failed reveal would leave stuck.** Today a live block can
always be revealed: a consistent placement puts it below the bound,
disjoint from every revealed block (`Proof.CStep.reveal_exists`). Under
(iii) that is false, since its placement may be above the bound. Most
reveals sit in a step that has an undefined fallback for "no step"
(`exprUB` and `RedUB.placed` for conversions, `callUB` for `ToAbi` and
the sharing closure of an external call, `volUB`, `atomicUB`,
`initVolUB`). Two do not:

* `Step.retOut` takes the sharing closure of the value returned to the
  environment (`ExposeClosure`). New rule `Step.retOutShareUB`: the value
  converts (`ToAbiRet`) and has an ABI type (`noAbiTy … = false`, as
  `retOutUB` asks), but no closure exists. Then the state is `.wrong`.
* `Step.asmEnter`, `asmS0` and their UB rules all need every live block
  revealed first (`Mem.RevealMore m m₀`, `m₀.AllPlaced`), since the
  assembly may read any address. With more than `2 ^ 47` bytes of live
  objects no such `m₀` exists. New rules `Step.asmPlaceUB` (every operand
  evaluated) and `Step.asmS0PlaceUB` (no operands): the state is `.wrong`
  when `¬ ∃ m₀, RevealMore m m₀ ∧ m₀.AllPlaced`.

Both fire only in R1b's states. Before this change those states were
unreachable, because the allocation that led to them was already
undefined. So the new rules make nothing less defined than today. The
source progress proof (`C.progress_units`) needs the first: its `retOut`
case took `exposeClosure_exists`, which no longer holds. The intake has no
`asm`, so the second only keeps the semantics from being stuck outside
the slice.

**The theorems for A and B.** For A the source diverges: its behaviour
is `diverge tr₀`. Every frame's `n` is placeable, because nothing is
revealed. The target diverges, or, as on any real stack, faults after a
prefix of the source's trace (`Improves`, third clause). For B the
source terminates as C17 says, with `main` returning 0. The target
terminates the same way, or faults after a prefix. This is what the
issue asks for: "the compiled program runs for ever, or faults from
resource exhaustion, exactly when the C program runs for ever". It is
also what `SafeAt` gives, since A and B are now safe: every target
behaviour is the source's, or a fault after a prefix of it.

**What stays undefined.** Two cases, both narrower than restriction 1
today, and both left as restriction 1 in its new wording:

* **(R1a)** A single object that does not fit the address space on its
  own (`¬ Block.Fits`), such as a variable length array or an `alloca` of
  `2 ^ 47` bytes or more. No loaded image can hold it. GCC's code would
  fault on it too, but this stays undefined, as today.
* **(R1b)** A **reveal** for which no address is left: the revealed live
  objects, with the new one, cannot be placed below `2 ^ 47`. An example
  is a recursion of depth `2 ^ 43` in which every frame passes the
  address of a 16-byte local to `printf("%p")`. `Reveal` then has no step,
  so the conversion, the external call or the return to the environment
  is undefined (`exprUB`, `callUB`, `retOutShareUB`). It also covers an
  `asm` statement reached while the live objects do not fit the address
  space together (`asmPlaceUB`, `asmS0PlaceUB`), since such a statement
  needs every live block placed. The target never reaches this along a matched execution:
  every revealed object is in the target's memory, and the bridge reveals
  at target addresses (`Bridge/Rel.lean`, "The source can reveal a live
  block at its target address"). So refinement is not weakened in fact.
  But `Safe` quantifies over all source executions, including those
  whose reveals fragment the space. Section 5 gives the follow-up that
  would make R1b a matched fault in the manner of (ii). That is sound
  here, because the target cannot outlive revealed objects.

**Proofs broken.** The proofs that read the bound out of `Consistent`:

* `block_size_le` (`Proof/Lower/CombinedPtr.lean:62`), which gives
  `blk.size ≤ addrBound`. It follows from `Block.Fits`. Its callers
  (`ptrAdd_none_big`, `InitZero.lean:340`, `:433`, `ExprStepOf.lean:145`,
  `ExprInit.lean:76`) are unchanged.
* The positional destructuring of the first conjunct, as in
  `(hc.1 b blk hb).2.2.1` and `obtain ⟨h1, h2, h3, -⟩ := hc.1 …`:
  `Proof/CStep/Mem.lean` (`consistent_of`, `Shape.minv` and the reveal
  lemmas, about 12 sites), `Proof/CStep/Placed.lean` (3),
  `Proof/CStep/Alloc.lean`, `Proof/Ssa/Consistent.lean` and
  `Proof/Ssa/Construct.lean`. The `.2.2.2` projections keep their shape.
  The `.2.2.1` ones become projections of `Block.Fits`. `consistent_of`
  gains a hypothesis that each revealed address of the new memory is below
  the bound.
* `Proof.CStep.reveal_exists`, `share_exists` and `exposeClosure_exists`
  no longer hold, and are removed. Their one user, the progress proof's
  `retOut` case (`Proof/Progress/Step.lean`), takes `retOutShareUB` when
  no closure exists. The bridge has its own versions, over `MemInv`, which
  reveal at target addresses and are unchanged.
* The exhaustive case analyses of `C.Step` gain the three new rules
  (`Proof/Progress/Pres.lean`, `Jumps.lean`, `Proof/Lower/TInvStep.lean`,
  and the tests that rule out `.wrong`).
* The constructions of `Consistent`: `MemInv.consistent`
  (`Bridge/Rel.lean:332`, from `hI.placed`, which gives
  `a + size ≤ addrBound` and so both new facts), the startup's
  `InitMem.placed` (`Main/StartMem.lean:471`, `Main/StartBlocks.lean`),
  and 16 test files that build a placement (`SemTests*.lean`, such as
  `consistent_one`, `smallAt_consistent` and `grid_bound`).
* Two tests witnessed cumulative exhaustion, and now say the opposite:
  `params_unplaceable_ub` (`argv` fills the space, so `main`'s parameters
  could not be placed) becomes `params_place_beyond` (they are placed
  above the bound), and `threadStart_no_room` becomes
  `threadStart_room_beyond`. Their mutants (`ma-boot-params-ub-fires`,
  `m4t-start-placed`, docs/design/MUTATIONS.md) need new witnesses: a
  `main` parameter cannot fail to fit alone, so the first becomes
  equivalent and is removed; the second needs a thread-local object of
  `2 ^ 47` bytes.
* New: `Mem.alloc_consistent` (an allocation of a block that fits alone,
  in a memory with a placement and no block or constraint at or beyond
  `next`, has a placement). It is used only by the witness tests in
  section 6. No proof needs it, because the proofs that build a source
  allocation step get its placement from the target's, as now.

The 36 files that mention `addrBound` (16 of them tests) bound the
change. Rough size: 20 to 30 files, 200 to 500 lines, nearly all
mechanical. The bridge's escape branches stay as they are: they are
still unreachable, and still type-check.

**Correctness.lean.** No change at all. `VerifiedCCSpec/C/Mem.lean` is
trusted (docs/C-SEMANTICS.md), so the PR is a `TRUSTED:` semantics PR.
But nothing the review hold covers ("only Correctness.lean statement-text
changes wait for Kim") is touched.

**Decision 72.** Undefined behaviour becomes defined, which moves us
toward C17, whose abstract machine has no bound either. Adding
placements could make us *less* defined only through a rule that is
undefined when *some* placement is bad. Every such rule was checked:

* `Mem.Aligned` (`Mem.lean:544`, `∀ pl, Consistent m pl → …`) is what an
  access asks. For a block pointer `locOf pl (.blk b off) = pl b + off`,
  and `pl b % blk.align = 0` in every placement, the new ones included. So
  for `al ∣ blk.align` the answer is `al ∣ off` in both semantics. Only for
  `al > blk.align` could the bounded semantics, in a memory filled almost
  to `2 ^ 47` bytes, force every placement of `b` to a multiple of `al`,
  and so define an over-aligned access that the new semantics leaves
  undefined. C17 defines that access only in the executions where the
  implementation happened to align `b` (6.3.2.3p7). Its abstract machine
  is not full, so it does not force them all. So this is not less
  defined than C17: the bound's forcing was an artefact of the bound.
  `.addr` pointers do not depend on the placement.
* `RedUB.placed` and `Step.atomicUB` quantify over `Mem.RevealMore`,
  whose reveals still go through `ValidAddr` with the bound. They are
  unchanged.
* `PtrEq.unknownNe` needs `¬ MayAlias`, and `unknownMay` needs `PlaceWith`.
  More placements make `MayAlias` true more often, so the set of
  outcomes grows. The comparison is never undefined.
* `ValidAddr`'s `∃ pl, Consistent m pl ∧ pl b = a` is easier to satisfy,
  so more reveal addresses become possible, all of them below the bound.

The C-SEMANTICS entry needs no "*More defined than C17*" sentence:
nothing C17 leaves undefined is defined. Restriction 1 narrows to R1a
and R1b.

**`Safe`.** A and B are safe, and so is every program whose only
undefined behaviour was exhaustion at an allocation.
`SafeAt`'s conclusion, unchanged, then says what the issue asks.

**Milestone 8.** It constrains nothing. Promotion to registers, dead
objects, scalar replacement and tail calls all need the target to hold
fewer unrevealed objects than the source. Under (iii) the source never
needs the target to account for an unrevealed block, which is the
*Lazy addresses* principle carried through. (Those passes will still
need the bridge's `MemInv` to allow source blocks without a target
address. That is their own work, independent of this choice, and (iii)
is what makes it consistent with the source's placement.)

### 2.4 Option (iii′): refinement against some bound

This is the other reading of the brief's (iii). The C semantics takes the
bound as a parameter, `C.openLTS (B : Nat)`, and the statement asks for a
source run at some bound `B ≥ 2 ^ 47`:

```
∀ bt, Behaves T t bt → ∃ B, 2 ^ 47 ≤ B ∧ ∃ bs, Behaves (C.openLTS B (srcOf T units) E) c₀ bs ∧ bt.Improves bs
```

For A, an infinite target execution (tail calls, or an unbounded stack)
exhausts every finite `B`, so it is matched by none. A bound beyond
`2 ^ 64` is no 64-bit address, so `B` cannot grow past the representation
for revealed blocks. The working version of this option is (iii), with
the bound applied to revealed blocks only. It also changes `RefinesAt`,
`NoStuckStatement` and `SafeAt` (which `B` does `Safe` quantify over?),
and so waits for Kim. Rejected in favour of (iii).

### 2.5 Option (iv): the source may fault at any allocation

A rule `allocFault`, with no premise, lets the source fault at any
allocation. Alone it removes no undefined behaviour, because the failed
placement still fires the UB rule as well. Combined with (ii)'s split,
the source's extra faults add nothing, since `Improves` already lets the
target fault after any source prefix. Not pursued.

## 3. Comparison

| | (i) release | (ii) matched fault | (iii) unbounded unrevealed |
|---|---|---|---|
| A (unbounded recursion) | target unconstrained | target faults | target diverges or faults |
| B (deep, terminating) | target unconstrained | target faults | target exits 0 or faults |
| new source state and rule split | yes | yes | no (two UB rules for a failed reveal) |
| `Behaviour.lean` | changes (`Improves`, `SilentBad`, `BadAfter`) | unchanged | unchanged |
| `Correctness.lean` statement text | changes (`SafeAt`) | unchanged (docstrings only) | unchanged |
| proof churn | 60–80 files | 55–75 files, plus 4 bridge lemmas | 20–30 files |
| decision 72 | more defined; cite C17 1p2 | more defined; cite C17 1p2 | more defined; closer to C17 |
| `Safe` of A and B | yes, but `SafeAt` gives nothing | yes; `SafeAt`: the target faults | yes; `SafeAt`: the C17 behaviour or a fault |
| milestone 8 | unconstrained | forbids tail calls and frames below the source footprint | unconstrained |
| left undefined | none at allocations | none at allocations | R1a (object > address space), R1b (reveal with no address left) |

## 4. Recommendation

**Option (iii)**, with the bound applied only to revealed blocks.

* It is the only option under which the theorems say what the issue asks
  ("runs for ever, or faults from resource exhaustion, exactly when the C
  program runs for ever"), for A and for B.
* It changes one trusted definition, and neither `Behaviour.lean` nor
  `Correctness.lean`, so it needs no statement-text review.
* It is the cheapest in proofs.
* It does not constrain milestone 8, and it removes an inconsistency with
  the *Lazy addresses* principle that docs/C-SEMANTICS.md already states.

(ii) is the fallback if a reviewer objects to placements beyond the
address space. It is sound today, and its guarantee is weaker but honest.
But it forbids tail calls and frame shrinking in milestone 8.

(i) is not recommended: it is the cheapest change in `Behaviour.lean`,
but it gives a downstream user nothing that undefined behaviour does not.

## 5. Follow-ups (not in the phase-2 PR)

* **R1b as a matched fault.** Split `Reveal.fresh`'s failure as (ii)
  splits allocation: a state `exhausted` when no address below the bound
  is valid but one would be without it. The target cannot outlive it,
  because revealed objects are in its memory, so the bridge needs only
  the converse lemma at reveals. It adds the source state that (iii)
  otherwise avoids, so it is deferred until a program needs it.
* **R1a.** An object larger than the address space could be a fault too,
  with the same split at its one allocation. Deferred, for the same
  reason.

## 6. Phase 2 for option (iii)

Semantics first, in one `TRUSTED:` PR, followed by the proofs in the
same PR or the next:

1. `VerifiedCCSpec/C/Mem.lean`: `Block.Fits`, the new `Consistent`, and
   the docstrings of `addrBound`, `Consistent` and `ValidAddr`.
2. `VerifiedCCSpec/C/Step.lean`: the UB rules `retOutShareUB`,
   `asmPlaceUB` and `asmS0PlaceUB`, and the docstrings of `AllocLocals`,
   `blockUB`, `gotoUB`, `switchEnterUB`, `stmtExprUB`, `gotoInUB`,
   `vlaAllocV`, `vlaAllocUB`, `allocaUB`, `callUB` and `callInUB` say that
   placement fails only for an object that does not fit alone.
   `Closed.lean` (`bootParamsUB`), `Args.lean` and `Tls.lean` likewise.
3. docs/C-SEMANTICS.md: *Lazy addresses, exposure, placements*
   (`:314`–`:333`), *Restrictions of the supported domain* 1 (`:10022`)
   rewritten as R1a and R1b, and the references at `:3688`, `:3895`,
   `:4017`, `:4619` and `:6834`. docs/TRUST.md, if it repeats restriction 1.
4. The proofs of section 2.3.
5. Witness tests (a new `VerifiedCC/C/SemTestsDeep.lean`):
   * `Mem.alloc_consistent`, and a memory whose unrevealed live blocks
     total `2 ^ 48` bytes that still has a placement, and an
     `AllocLocals` step from it;
   * program A: `Behaves.diverge_of_cycle` on the open semantics, with
     the invariant "at `f`'s call, with any number of live parameter
     blocks";
   * the two kept UB tests, `alloca_huge_ub` and
     `stmt_expr_ub_rmw_blocked`, unchanged;
   * R1b's witness: a memory whose revealed blocks fill the bound has no
     `Reveal.fresh` of one more block (`reveal_full_none`);
   * `long_ptrToInt_defined`, unchanged, and a revealed block's address
     plus its size stays below the bound (`reveal_below_bound`);
   * the flipped `params_place_beyond` and `threadStart_room_beyond`.
6. Build the modules touched and their dependents only.
