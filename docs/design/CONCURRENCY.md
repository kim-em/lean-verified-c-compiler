# Concurrency: the C11-fragment memory model, x86-TSO and the concurrency theorem

Status: **design note for milestone 10** (PLAN.md, *Milestones* 10;
ledger decision 25: finishing the C semantics includes this milestone).
There is no Lean code yet. The note proposes the source memory model, how
threads enter the open semantics, the target-side shared-memory model,
the theorem statements, the compiler's obligations and a sequence of PRs.
It changes theorem statements (section 6), so it waits for Kim's review.
Every choice that needs a decision is collected in section 10, with
options and a recommendation.

**This is part A of two.** Part A (this PR) is the memory model and its
mechanisms: the fragment of C11 (section 1, except item 13 of 1.2), the
generic channel definition (the opening of 2.2), the source machine
(section 3), the access journal and the integration with the atomics
and TLS PRs (section 4), the x86-TSO model (section 5), the atomics
mapping and the optimisation rules (7.1, 7.3), their validation
(section 8, part A's items) and the decisions (section 10). Part B
(PR #149, stacked on this one) adds the threads, the per-function
library contracts and the environment's memory operations (sections 2.1
and 2.3 to 2.6, and the rest of 2.2), item 13 of 1.2, the theorems
(section 6), the proof strategy (7.2), the rest of section 8, the PR
plan (9), the cross-repository drafts (11) and the list of items open
for implementing PRs (12). The section numbers are those of the whole
note, and a reference to a part-B section is a pointer to it.

Inputs:
- PLAN.md: *The source semantics*, *The target semantics*, *The
  correctness theorems* (*Concurrency*), *Language scope*, *Shared
  decisions* (*Atomics and TLS*), milestones 9 and 10;
- `docs/C-SEMANTICS.md` (the conventions, *The environment*,
  *Restrictions of the supported domain*), `docs/TARGET-SEMANTICS.md`,
  `docs/PROFILE.md`, `docs/TRUST.md`, `docs/design/MEMORY-SPIKE.md`,
  `docs/design/KRAKEN-NOTES.md`;
- `VerifiedCCSpec/C/Step.lean` (`State`, `Step`, `openLTS`),
  `VerifiedCCSpec/C/Env.lean` (`Event`, `EnvOp`, `Contract`, `EnvSpec`),
  `VerifiedCCSpec/C/Expr.lean` (`Red.memcpy`),
  `VerifiedCCSpec/Sem/Behaviour.lean` (`LTS`, `Behaves`, `Refines`,
  `Safe`), `VerifiedCCSpec/Target/X64/Open.lean` (`OState`, `Open.Step`)
  and `VerifiedCCSpec/Correctness.lean`, all at `a35817dd`;
- the sequential atomics and TLS PRs in flight (slugs `atomics` and
  `tls`): `VerifiedCCSpec/C/Atomic.lean` (`AtomicStep`, `AtomicAcc`),
  and `TlsMap`, `Linked.resolveIn`, `Linked.mainTls`, as the coordinator
  reported them (section 4);
- **the standard, C17**: ISO/IEC 9899:2018 as WG14 N2176. The clauses used
  are 3.14 (memory location), 5.1.2.4 (multi-threaded executions and data
  races), 6.2.4p4–5 (thread and automatic storage duration), 7.1.4p5 (the
  library and data races), 7.17 (atomics: 7.17.2 initialisation, 7.17.3
  order and consistency, 7.17.4 fences, 7.17.7.4 compare-exchange),
  7.22.3p2 (allocation and synchronisation), 7.26.4 (mutexes) and
  7.26.5.1, 7.26.5.5, 7.26.5.6 (`thrd_create`, `thrd_exit`,
  `thrd_join`).
  **Paragraph numbers here are C17's.** C17 reworded 5.1.2.4 relative to
  C11 (N1570): it replaced the "visible sequence of side effects" by a
  rule for the values of atomic objects (p23) and four explicit coherence
  requirements (p25, p27, p29, p31), and added the acyclicity of
  happens-before (p18). It also changed 7.17.3p6 and p11 (`seq_cst` loads
  and fences) and 7.17.7.4 (compare-exchange compares "the contents of
  the memory"). So the N1570 numbering that `docs/C-SEMANTICS.md` uses
  elsewhere does not fit these clauses. The `docs/C-SEMANTICS.md` section
  for the concurrent machine will cite C17 and say so;
- **the Intel SDM**, Vol. 3A, order number 253668-093US (September 2026),
  chapter 11 *Multiple-Processor Management*: 11.1.1 *Guaranteed Atomic
  Operations*, 11.1.2 *Bus Locking* (11.1.2.1 *Automatic Locking*),
  11.2.2 *Memory Ordering in P6 and More Recent Processor Families*,
  11.2.3 *Examples Illustrating the Memory-Ordering Principles*, and
  11.2.4 *Fast-String Operation and Out-of-Order Stores*; the `LOCK`,
  `XCHG`, `XADD`, `CMPXCHG` and `MFENCE` instruction entries (Vol. 2,
  combined 2A–2D, order number 325383-093US, September 2026), and 11.3
  *Serializing Instructions*. Older editions number the chapter 8;
- the GCC manual, *Built-in Functions for Memory Model Aware Atomic
  Operations* (`__atomic` builtins: the orders, and the note that
  `__ATOMIC_CONSUME` is implemented as `__ATOMIC_ACQUIRE`), and observed
  GCC 11.5.0 `-O2` output on x86-64 (section 7.1);
- the companions, read at these commits (review inputs: the pins when
  this note was written; the current pins are in `docs/TOOLCHAIN.md`):
  `lean-c-frontend` `82abe900d`
  (`docs/AST.md`, *Atomic operations*, *Static and thread storage*; its
  PLAN.md on threads and atomics), `lean-verified-asm` `076f3f988`
  (PLAN.md, *Atomics*, *Thread-local access*; STATUS.md), Kraken (the
  fork) `775e797c4`, this repository's pin at the time (`Kraken/Effects.lean`,
  `Kraken/X64/Syntax.lean`, `Kraken/X64/Semantics.lean`: `Instr.regular
  … lock`, `MachineData.load`/`store`, `xchg`, `xadd`, `cmpxchg`,
  `mfence`, `fsBase`).

**Provenance.** The model below is designed from the text of the
standard and of the SDM. No formal C concurrency semantics, paper about
memory models, or other compiler's source was read for it. Where the note
says that the operational machine of section 3 has a property (that it
never produces out-of-thin-air values, that it forbids load buffering),
the argument is given here from the definitions, not cited. This PR adds
rows for the SDM sections, the GCC manual section, and the pinned GNU
binaries (`libatomic.so.1.2.0` and the glibc `libc.so.6`, by
disassembly) to `docs/SOURCES.md`.

## Contents

1. The fragment of the C11 model
2. Threads in the open semantics (2.2's channels in part A; the rest in part B)
3. The source memory model: lifting the sequential semantics
4. How the sequential atomics and TLS PRs fit
5. The target side: x86-TSO over Kraken
6. The theorems (part B)
7. The compiler's obligations and the proof strategy (7.1 and 7.3; 7.2 in part B)
8. Validation (part A's items)
9. The PRs (part B)
10. Decisions for Kim
11. Cross-repository requests (drafts, not filed) (part B)
12. Open for implementing PRs (part B)

## 1. The fragment of the C11 model

### 1.1 What is in

- **Threads**, created and joined through the C library (`pthread_create`,
  `pthread_join`, `thrd_create`, `thrd_join`), which are external
  functions: the environment creates threads (section 2).
- **Non-atomic accesses**, with data races undefined (5.1.2.4p35: two
  conflicting actions in different threads, at least one not atomic,
  neither happening before the other). Conflict is 5.1.2.4p4 over memory
  locations (3.14): a scalar object, or a maximal run of adjacent
  non-zero-width bit-fields.
- **Atomic operations** on lock-free objects (sizes 1, 2, 4 and 8,
  aligned to their size: `docs/PROFILE.md`, *Atomics and TLS*) of the
  types the sequential atomic rules step (`atomicScalarOk`: integer,
  pointer and supported floating types of matching size; others are
  refused, 1.4), as the frontend gives them (`docs/AST.md`, *Atomic operations*): `atomicLoad`,
  `atomicStore`, `atomicExchange`, `atomicRMW`, `atomicCompareExchange`
  (strong and weak, with success and failure orders), and the plain
  operators on `_Atomic` objects, which are `seq_cst` operations.
- **Orders**: `relaxed`, `acquire`, `release`, `acq_rel` and `seq_cst`
  (7.17.3p2–6). `consume` is accepted and treated as `acquire` (1.2).
- **Fences**: `atomic_thread_fence` with every order (7.17.4.1; the
  7.17.4p2–4 synchronisation rules and the 7.17.3p9–11 rules for
  `seq_cst` fences). `atomic_signal_fence` constrains only a thread and
  signal handlers executed in it (7.17.4.2p2). Signals are outside the
  theorem (PLAN.md, *Language scope*), so it has no effect between
  threads and is a no-op in the model.
- **Release sequences** as C17 defines them (5.1.2.4p10, with the
  "same thread" clause), **synchronizes-with** (5.1.2.4p11, 7.17.4p2–4)
  and **happens-before** (5.1.2.4p16, p18).
- **Objects that are not lock-free**: the frontend calls `libatomic`'s
  generic entry points (`__atomic_load` and the rest). These are
  external calls. Their contracts perform one indivisible operation on
  the whole object (2.6), for the types 1.2.13 accepts: 1, 2, 4, 8 or
  16 bytes and naturally aligned (the exact-width path), or over 16
  bytes (the lock path). **These generic-helper contracts are for
  generated calls once kim-em/lean-c-frontend#228 reports the
  lowering's call sites**: until then `Intake` refuses every call to
  the four generic symbols (`__atomic_load`, `__atomic_store`,
  `__atomic_exchange`, `__atomic_compare_exchange`), whatever its size,
  so a runtime-order load of an aligned `_Atomic int` and a 24-byte
  aggregate load are both refused today. The sized entry points
  (`__atomic_load_4` and the like) and the lock-free query are usable
  before the gate.
- **Mutexes, condition variables, thread creation and join, and
  allocation**: external calls whose contracts carry the
  synchronisation the standard specifies (7.26.4.3p2, 7.26.5.1p2,
  7.26.5.6p2, 7.22.3p2), as release and acquire operations on the
  environment's synchronisation channels (2.2).

### 1.2 What is excluded or strengthened, and why

Most items make the semantics either refuse a program (a documented
restriction, `docs/C-SEMANTICS.md`, *Restrictions*), or have fewer
executions than C17 allows. The latter is a **strengthening**. It keeps
the semantics sound, because every execution it has is one C permits. It
only restricts the compiler, which must then produce code whose
behaviours are among the fewer executions. **A few items are neither**,
and each says so: some define what C17 leaves undefined (item 12 makes
`atomic_init` a relaxed store, so its initialisation race is not one
here), and some follow a reading of a clause whose literal text the
machine does not follow (D15's reading of 7.17.3p13, item 2). Where
such an item admits an execution that C17 does not, or makes a verdict
C17 has no clause for (the unordered mixed-width overlap of item 6), the
C17 corollary excludes it by a stated hypothesis (3.1, 6.2), so the
validation claim is scoped to the executions it can justify. Each strengthening below is
one that x86-64 code compiled by the mapping of section 7.1 meets
anyway; section 5.3 and 7.2 give the argument.

1. **`consume` is `acquire`.** An acquire load makes every evaluation
   sequenced after it happen after the release (5.1.2.4p11, p16). A
   consume load only orders the evaluations it carries a dependency to
   (5.1.2.4p14–16, NOTE 7). So acquire gives a superset of the
   happens-before edges. With more happens-before edges, the value rules
   (5.1.2.4p20, p23, the coherence requirements p25–p31) allow fewer
   values, and fewer pairs of accesses race (5.1.2.4p35). Reading
   `consume` as `acquire` is therefore a strengthening. It is also more
   defined than C, since some races under consume are not races under
   acquire. GCC's manual says that it implements `__ATOMIC_CONSUME` as
   `__ATOMIC_ACQUIRE`. Dependency tracking (`kill_dependency`, 7.17.3.1)
   then has no effect, and is not modelled.
2. **No out-of-thin-air values, and no load buffering.** 7.17.3p13
   constrains atomic stores to values computable by a finite sequence of
   evaluations. NOTE 3 (p14) shows that this still allows the "load
   buffering" outcome `r1 == r2 == 42` of its first example. p15 asks
   that implementations not allow the self-justifying outcome of its
   example, but only as recommended practice. The machine of section 3
   lets a load read only a store that has already been executed in the
   interleaving. So a load never reads a store sequenced after a load
   whose value that store depends on: the union of sequenced-before and
   reads-from is acyclic in every execution. This excludes both examples.
   x86-64 never reorders a store before an older load (SDM 11.2.2:
   "writes are not reordered with older reads"), so compiled code has no
   such outcomes either. The compiler must not move an atomic or shared
   store above an earlier atomic load.
   **The machine enforces the acyclicity reading of p13, not its literal
   one** (decision D15). Read literally, p13 asks for one finite
   sequence of evaluations, each observing the last prior assignment in
   it, that computes the stored value. That excludes more than
   out-of-thin-air values: with `x` and `y` initially 0 and stored `1`
   by two threads, a reader that loads `x` and then, depending on the
   value, loads `y` (else a dummy atomic), storing the difference in
   `a`, a mirror reader from `y` to `x` storing into `b`, and a fifth
   thread storing `a + b`, both readers can see `(1, 0)` in the machine
   (relaxed or acquire loads, as in C17's other rules), so the fifth
   thread can store `2`, but no single sequence justifies `2`: each
   dependent second load would have to come before the other writer's
   store. The machine allows that execution; x86-TSO does not (its
   stores become visible to all other threads at once), so the target
   never shows it. It is **a restriction** where the literal reading
   would define less (the machine has an execution, and possibly a
   race, that the literal reading rules out), and the C17 corollary's
   claim about p13 is narrowed to the acyclicity reading. A litmus row
   (3.7) records the outcome as allowed by the machine and checks
   that the hardware run never shows it.
3. **A store is placed in the modification order after every entry
   another thread has already read.** The machine inserts each store
   into the location's modification order when the store executes. The
   position must come after everything the storing thread has seen (its
   view, 3.4), and after every entry that has been *published*: read by
   a thread other than its writer. It must also not fall between an entry
   and the read-modify-write that read it (7.17.3p12). Insertion before
   an entry that has not been published is allowed. x86-TSO needs it: a
   store still in its writer's buffer is in that state (5.3). Forbidding
   insertion before published entries removes some modification orders
   that C17 allows. It is the rule that keeps every synchronisation that
   has already happened valid (3.5). x86-TSO meets it: the modification
   order on the hardware is the order in which stores reach memory, and
   an entry that another thread has read has already reached memory.
4. **A `seq_cst` load reads at or after the last `seq_cst` modification
   of its location in S**, and at or after what earlier `seq_cst` fences
   published (3.6). C17's 7.17.3p6 also allows a `seq_cst` load to read
   any modification that is not `seq_cst` and does not happen before that
   last modification, subject to coherence. Some of these precede it in
   the modification order, and the machine does not allow those. Under
   the mapping, `seq_cst` stores are locked and fences drain the buffer,
   so x86-64 cannot produce such a read either.
5. **`seq_cst` fences order relaxed accesses too.** C17's 7.17.3p9–10
   constrain the reads after a `seq_cst` fence relative to `seq_cst`
   modifications (p9), or reads that are themselves in S (p10). Its p11
   constrains only the modification order. In the machine, a `seq_cst`
   fence publishes everything its thread has seen to every later
   `seq_cst` fence and `seq_cst` operation (3.6). So, for example, store
   buffering with relaxed accesses and a `seq_cst` fence between each
   thread's store and load has no `r1 == r2 == 0` outcome. That is a
   strengthening as far as C17's wording goes. `mfence` drains the
   store buffer, so x86-64 meets it.
6. **Atomic locations are spans; overlapping atomic union members are
   refused; mixed-size overlaps are undefined unless ordered.** These
   are the coordinator's rulings under decision 44.
   - **The key is the span.** The machine keeps one history, with one
     modification order, per location (block, offset, width), whatever
     the type of the access. This is at least as strict as C17, because
     it fixes a choice rather than widening it. Two atomic accesses of
     different types to one span arise only in two ways. In allocated
     storage, a store sets the effective type (6.5p6), and the span is
     still one scalar object, so one atomic object with one modification
     order is C17's reading. Otherwise an access through a type the
     object's effective type does not allow is undefined (6.5p7), so any
     history is sound. A test reuses `malloc`ed storage that held an
     `_Atomic unsigned` as an `_Atomic float` of the same span, with the
     reuse ordered, and expects no `wrong` and the float's value.
   - **Overlapping atomic union members are refused at intake
     (completeness gap).** `Intake` refuses every union type, at any
     depth, in which two distinct members have `_Atomic` subobjects
     whose bytes overlap, whatever their types or widths. C17 defines
     these programs. A store to one member and an unordered atomic load
     of another do not race, since 5.1.2.4p35 needs an access that is
     not atomic (under 1.2.11's reading the two conflict, since their
     storage overlaps, but both are atomic). Reading the other member is type
     punning (6.5.2.3, footnote 97). And 5.1.2.4p23 lets the load return
     only a value stored by a side effect on its own member (or its
     initial value). The two members share storage, so on x86 the load
     reads whatever the shared bytes hold: after the first member's
     store has reached memory and before the second's has, it returns
     the first store's bits, which C17 forbids. Store buffering is not
     the cause: the same outcome is possible between two locked stores,
     so no stronger ordering of the stores would let the refusal be
     lifted. For example, take a zeroed union of `_Atomic unsigned u`
     and `_Atomic float f`. A thread relaxed-stores the bits of `1.0f`
     to `u` and then `2.0f` to `f`, and a peer relaxed-loads `f`. C17
     allows `0.0f` or `2.0f`; x86 can also give `1.0f`. No source rule
     can match both, so the shape is refused. **Foreign union storage
     is outside the C17 corollary**: the refusal cannot see a union
     defined only in a foreign component, which can hand the units
     pointers to two overlapping `_Atomic` members. The span key then
     merges their histories, as for any reused storage. So the
     corollary has a hypothesis that no atomic access of the execution
     is to such foreign storage (two distinct `_Atomic` members of one
     foreign union, both accessed); the theorem against the target is
     unaffected. It is listed in
     `docs/COMPLETENESS.md`. Tests: intake refuses a union of
     `_Atomic unsigned` and `_Atomic float`, one of `_Atomic int` and
     `_Atomic unsigned`, and a structure member holding such a union.
     It accepts a union with one `_Atomic` member and a non-atomic
     member of another type.
   - **Mixed-size overlaps elsewhere: ordered reuse is defined.** GCC's
     `__atomic` builtins apply to ordinary objects, and allocated
     storage can be reused at another atomic type of a different width
     (6.5p6). So an atomic access can overlap a location with a history
     at a different offset or width. When every access in the
     overlapped histories happens before it, the access **retires**
     them, and its location starts a fresh history from the current
     bytes, with nothing inherited. **The ordering requirement stays on
     every retired byte**, not only on the new location: the block keeps,
     for each byte of a retired span, the join of the clocks of the
     retired accesses that covered it, **kept by origin** (one join for
     the `prog` accesses, one for the `env` ones). Every later atomic
     access must be ordered after those joins over all its bytes. If it
     is not, the verdict follows 3.3's rule for origins, with its
     precedence: `wrong` when any violating pair is a `prog` access
     unordered with a `prog` one, and `envWrong` only when every
     violating pair has an `env` access (the generic foreign-call
     guarantee, 2.6). A test has an earlier unit one-byte atomic read
     and an earlier foreign one-byte atomic read, then an unordered unit
     four-byte atomic access, and expects `wrong`. So a foreign component's four-byte atomic load followed by a
     unit's unordered one-byte atomic access to the span is the
     environment's violation, and a test checks it; the same holds for
     the unordered overlap below, whose two accesses' origins decide it.
     So an access to a byte that the retired span covered and the new
     location does not is checked too. Then nothing older is
     visible on x86 either: a store that happens before an access on
     another thread has drained before that access. Tests reuse
     `malloc`ed storage that held an `_Atomic unsigned` as an
     `_Atomic unsigned char` at offset 0, and a third thread then
     accesses byte 2 with no ordering after the old accesses, and
     expects `wrong` (the retirement covers only part of the old span).
     Others reuse that storage as an `_Atomic unsigned char` at offset
     0 with the reuse ordered once
     by `thrd_join` and once by a release/acquire pair, and expect no
     `wrong`.
   - **The unordered remainder is undefined by omission (C17 4p2).** An
     atomic access that overlaps a history at a different offset or
     width, and is not ordered after all its accesses, is `wrong`
     (`envWrong` when every violating pair has an `env` access, by
     3.3's precedence). **No
     explicit clause of C17 makes it undefined.** 5.1.2.4 defines the
     modification order (p7) and the values read (p23) per atomic object
     and says nothing about overlapping atomic objects of different
     extents. 6.5p6 takes the effective type from "the last store",
     which no order fixes here. So the only basis is 4p2, behaviour for
     which the standard gives no definition. For the GNU builtins on
     ordinary storage, which C17 does not define at all, the same
     verdict is a restriction. The C-SEMANTICS entry that the
     implementing PR writes for this verdict is tagged **"UB by omission
     (4p2)"**. If a later reading finds an explicit clause that defines
     the case, the entry is revisited. A test makes the two accesses on
     two threads with no ordering and expects `wrong`, labelled as an
     overlap verdict rather than a data race.
7. **A compare-exchange needs a writable object even when it fails
   (restriction).** 7.17.7.4p3 calls compare-exchange an atomic
   read-modify-write operation whatever its outcome, and `lock cmpxchg`
   writes its destination even when the comparison fails (SDM,
   `CMPXCHG`). A compare-exchange on an object defined `const` is
   reachable only through a cast that removes the qualifier, since the
   generic functions take a pointer to non-`const` (7.17.7.4p1). Making
   it undefined on failure too is an explicit restriction. The
   sequential atomics PR applies it (section 4).
8. **The operators on `_Atomic` objects are sequenced like calls.**
   Lvalue conversion, simple and compound assignment and `++`/`--` on
   an `_Atomic` object are atomic operations (6.3.2.1p2, 6.5.16.1,
   6.5.16.2p3, 6.5.2.4p2). C17 leaves them unsequenced with their
   siblings (6.5p3), and sequences an assignment's store only after its
   operands' value computations, not their side effects (6.5.16p3). The
   sequential atomics PR sequences them as it sequences the generic
   functions, like a call (6.5.2.2p10): the operands' accesses are
   settled before the operation, and the operation is indeterminately
   sequenced with the rest of the full expression (its `Atomic.lean`
   header; `docs/C-SEMANTICS.md`, *Atomics*, a model choice). The
   concurrent machine inherits that. It is what makes the per-thread
   clock of 3.3 exact. Every synchronising operation of a thread (an
   atomic operation, a fence, an external call) is then a step that is
   sequenced, one way or the other, with every other evaluation of the
   thread. An access that executes before it is sequenced before it, and
   one that executes after it is sequenced after it. The cost is one
   difference from C17, which the litmus table of 3.7 shows:
   `ready = (data = 1)`, with `ready` atomic and `data` not, is
   race-free against a reader that acquires `ready` and then reads
   `data`. In C17 the write of `data` is a side effect of an operand,
   not sequenced before the store to `ready`, so it races. This makes
   the semantics more defined than C17. It restricts only the compiler,
   which must complete an atomic operator's operands, side effects
   included, before the operation. The mapping of 7.1 does: the
   operation is one instruction or one helper call, emitted after its
   operands. `(data = 1) + (ready = 1)` still races, because the
   interleaving that stores `ready` first exists. `(data = 1, ready = 1)`
   is race-free under both readings.
9. **Not modelled.** Dependency ordering (item 1), signal handlers and
   `atomic_signal_fence` between a thread and its handler, `fork`,
   **thread cancellation of either kind** (`pthread_cancel` has no
   contract in the POSIX profile of D10, so no thread is ever cancelled:
   neither asynchronously nor, under the default deferred type, at a
   cancellation point such as `pthread_cond_wait`, which would run
   cleanup handlers and make `pthread_join` report `PTHREAD_CANCELED`), memory-mapped I/O, and non-temporal or
   write-combining memory (5.4). `_Atomic` objects that are not
   lock-free are accessed only through `libatomic` (1.1). **A lock-free
   object can be reached both inline and through `libatomic`**: the
   sequential atomics PR sends an operation whose order is not a
   constant to `libatomic`, even for a lock-free object (loads,
   stores, exchanges and compare-exchanges; fences, flag operations and
   lock-free RMWs are made `seq_cst` instead, item 14). The reviewed
   frontend revision (`82abe900d`, 3.2) emits the generic entry point, `__atomic_load(size, ptr,
   out, order)` (`CFrontend/Elab/Body.lean`, `genLoad`), and reads the
   result from a temporary; such calls stay refused at intake until
   kim-em/lean-c-frontend#228 (1.1), so what follows is the contract
   for generated calls after that gate. (For a generic compare-exchange the pinned
   frontend drops the `weak` argument's side effects before the call,
   kim-em/lean-c-frontend#160, a settled frontend departure that 2.6
   records. Such a program is refused, not only documented: main's
   driver refuses every atomic builtin before elaboration, and the
   generic compare-exchange stays refused until a targeted refusal of a
   non-constant or side-effecting `weak` argument exists, 2.6.)
   Its contract is the atomic operation on
   the object plus an ordinary write, with origin `prog`, of the bytes
   read to `*out`. That write is `EnvOp.writeRep` (2.2), fed from the copy
   register that the atomic read fills: it stores the abstract bytes of
   the history entry read, pointer fragments included, with only the
   address and length in the label, not the integer bytes of `EnvOp.write`, which would lose
   the provenance of an unexposed pointee (PLAN.md, the memory model).
   The same holds for the write to `*expected` after a failed
   compare-exchange through the helper. **The helpers also read
   caller-provided buffers**: the generic `__atomic_store` reads
   `*val`, `__atomic_exchange` reads `*val` and writes `*ret` (the two
   must not overlap, item 17), and the
   generic compare-exchange reads `*expected` and, on the paths that use
   it, `*desired`. Each read is an ordinary access with origin `prog`
   (journalled as any `EnvOp`) and a `readRep` into the copy register,
   from which the atomic update takes the abstract bytes it writes, so
   that a pointer stored through the helper keeps its fragments. A test
   stores a pointer through the generic helper and loads it inline. A test stores, after the helper
   call's boundary (so that `Mem.ExposeClosure` at `extCall` has not
   reached it), a pointer to an object that is never exposed into the
   atomic object, loads it through the helper, checks that the pointee
   is still unexposed after the copy, and dereferences it. Such a call's environment
   operation (2.6) has the object's block, offset and width, so it is
   the same location (3.2) as the inline accesses and shares their
   modification order. It is not a mixed-size access. On the target,
   the sized helpers follow the pinned runtime's paths, not the inline
   mapping of 7.1: `__atomic_store_4` is an `xchg` even for a relaxed
   store, so 5.2 interprets their operations by those path-specific
   rules. Only an
   access at another offset or width is mixed-size (item 6). Dynamic TLS
   (the general- and local-dynamic models that `docs/PROFILE.md` lists
   for shared libraries, where a module's block for a thread is
   allocated on first use) is left out of the first version: the
   theorem covers units linked into the executable, with static TLS
   (2.4, decision D11).
10. **The end of an object's lifetime conflicts with every access to it
   (restriction).** 6.2.4p2 makes a reference to an object outside its
   lifetime undefined. In a multi-threaded execution, the machine reads
   "inside the lifetime" as "happens before the end of the lifetime".
   The end of a lifetime is the return or block exit for an automatic
   object, `threadEnd` for a thread-local one, and the deallocation for
   an allocated one. Each end is recorded as a write to every byte of
   the object, by the thread that ends it, and race-checked like any
   access (3.3). **Its origin is the deallocation's**: `prog` for a
   lifetime the program ends (a return, a block exit, the `threadEnd` of a thread the units created or whose end is a compiled `thrd_exit` or start-routine return, or a
   `free` made on the program's behalf), and `env` for an
   environment-owned allocation that foreign code frees on its own
   account (`EnvOps.free`), or the `threadEnd` of a foreign worker that exits on its own account (its thread-local objects' retirement), so an unordered unit access to it is the
   environment's violation (`envWrong`), not the program's. A test has
   a unit read a foreign allocation and foreign code then free it on
   its own account with no ordering, and expects `envWrong`. A mixed-unit test has a foreign worker publish a thread-local's address with release/acquire, so the initialisation is ordered, and then exit on its own account while a compiled peer reads the object with no ordering to the end, and expects `envWrong`. So another thread's access to a
   local, a thread-local or a heap object must happen before the
   object dies. Otherwise the step goes `wrong` when the end and the
   access both have origin `prog`, and `envWrong` when either has
   origin `env` (3.3's rule, with its precedence over the step's
   violations): a foreign worker's write still buffered or unordered
   when a unit frees the object is `envWrong`, although the free is
   `prog`; the foreign-free fixture gains that reverse-origin control.
   C17 does not say how a lifetime's end is ordered with other threads,
   so this is a documented restriction. x86-64 needs it: a store still
   in another thread's buffer when the object dies could drain into
   whatever reuses the storage, a later frame, a new thread's TLS
   area, a new allocation, all of which the source gives fresh blocks.
   Under the restriction that happens only after the source's undefined
   behaviour (5.5).
11. **Races are found byte by byte, not per scalar object
   (strengthening).** 3.14 makes a scalar object one memory location,
   and 5.1.2.4p4 defines conflict per memory location. Two threads that
   write different bytes of one `int` through character pointers can be
   read as conflicting on that `int`, and so racing. The machine does
   not track which scalar object a character access belongs to (C17's
   effective types, 6.5p6, are not modelled), and checks the bytes each
   access touches. So that program is race-free here. Writes to
   distinct elements of an `unsigned char` array are race-free under
   both readings. Finding fewer races is "more defined than C17", a
   strengthening, and it restricts only the compiler: it must not widen
   a character store into its neighbours, which x86-64's byte stores
   make easy and 7.3 already forbids (no invented stores). Bit-fields
   are the exception the machine does handle, by R9, **for bit-field
   accesses**: two writes through `unsigned char *` to different bytes
   of one run of adjacent bit-fields (two adjacent 8-bit fields) are in
   one C17 memory location (3.14) and conflict there, but the journal
   sees two byte accesses and finds no race. That is the same
   strengthening as for the bytes of one scalar, and the C17 corollary
   (3.1) uses the same byte-level locations for representation
   accesses; a regression runs that case and expects no race. **This is the
   concurrency model's own notion of conflict, not the sequential
   `Touch.Same`**: two accesses conflict when their byte ranges overlap
   in one block. `Touch.Same` (unsequenced accesses, 6.5p2) is narrower:
   the same offset and size, or a byte access inside the other's range,
   plus the whole-complex-object case `Touch.cplx`. So a 4-byte and an
   8-byte member of a union, written by two threads without
   synchronisation, race here, while the same two writes unsequenced in
   one thread are not "the same location" for `Touch.Same`. **That the
   union members race is a reading, not normative text** (the
   coordinator's ruling under decision 44). 3.14 makes each member a
   memory location of its own and 5.1.2.4p4 defines conflict per memory
   location, so the normative text alone could be read as making the
   two writes non-conflicting and the program defined. 6.5.2.3's
   footnote 99 gives, as a data race, an access to a whole union in one
   thread that conflicts with an access to a member in another, so it
   treats overlapping storage as conflicting. The machine takes
   that reading: unordered accesses through overlapping union members,
   at least one a write and one not atomic, are a data race. No
   implementation gives the literal reading. The C-SEMANTICS entry that
   the implementing PR writes for this verdict is tagged **"UB by
   interpretation"**, next to the "UB by omission (4p2)" tag of 1.2.6,
   so one grep finds both kinds. The two
   notions answer different questions (5.1.2.4p4 and 6.5p2) and are
   kept separate; the race check does not use `Touch.Same`. Tests (8)
   cover both cases, and the overlapping union members. The alternative, per-object locations from effective
   types, is decision D12.
12. **`atomic_init` is a relaxed atomic store (strengthening).**
   7.17.2.2p3: initialisation "does not avoid data races; concurrent
   access to the variable being initialized, even via an atomic
   operation, constitutes a data race". GCC 11's `<stdatomic.h>` and the
   frontend both make it a relaxed store (3.2). Reading it as one finds
   fewer races than C17, so it is more defined, and it restricts only
   the compiler, which compiles it as a relaxed store anyway. A program
   that races with its own initialisation then has no data race, its
   loads reading the stored value or the entry before it. That removes
   the race, not every undefined case: for an automatic atomic without
   an initialiser the entry before it is the implicit one, holding
   indeterminate bytes. The load itself is defined: the inherited
   decoder gives `.mixed` for them, which can be copied
   (`docs/C-SEMANTICS.md`, *Bytes and the uninitialised-read rule*), and
   a later use of the value, in arithmetic or a comparison, goes
   `wrong`, as for any indeterminate value. Regressions keep the cases
   apart: with a static object the racing load reads 0 or the stored
   value; with an automatic object without an initialiser, in the
   schedule in which the load reads the implicit entry, copying the
   result into another object is defined and adding 1 to it goes
   `wrong`, through the value, not through a race. Treating it as a
   non-atomic store instead is decision D13 (b), which needs R10.
13. **Atomic operations on a type that needs a helper word are refused
   (restriction).** *In part B (the next PR in the stack, #149).*
14. **Runtime orders that the frontend makes `seq_cst`
   (strengthening).** At the reviewed frontend revision, an order that is not a
   constant does not always reach `libatomic`: `memOrderOf` turns the
   order of a fence and of the `atomic_flag` operations into
   `seq_cst`, and `atomicRMWOrLoop` does the same for a lock-free RMW
   (`CFrontend/Elab/Body.lean` at `82abe900d`). So
   `atomic_thread_fence(o)` with a runtime `o == memory_order_relaxed`
   enters the semantics as a `seq_cst` fence. A stronger order only adds
   happens-before edges, so this finds fewer races and is more defined
   than C17, and it restricts only the compiler, which emits the
   `seq_cst` code. The frontend replaces the order **before** checking
   it, so an invalid runtime order is replaced too:
   `atomic_flag_clear_explicit` with a runtime `memory_order_acquire`,
   which 7.17.8.2p2 forbids, becomes a valid `seq_cst` clear. That is a
   separate departure, of the same kind: it defines what C17 leaves
   undefined. A driver-level test checks that a runtime relaxed fence
   becomes a `seq_cst` fence in the AST, with the `seq_cst` litmus
   expectation, and that a runtime-acquire flag clear is accepted as a
   `seq_cst` clear. **`consume` is different**: 7.17.8.2p2 forbids
   only `memory_order_acquire` and `memory_order_acq_rel` for a clear,
   so a clear with `memory_order_consume` is valid C17. The frontend
   rejects the constant form (its `isStoreOrder` check, frontend
   policy, a refusal and so a restriction of the fragment), and makes a
   runtime `consume` a `seq_cst` clear, as for any runtime order. A
   test checks both forms.
   **The order expression's own read is dropped too.** `memOrderOf`
   keeps a runtime order expression only if it has side effects
   (`hasSideEffects`), so in `atomic_thread_fence(o)` the ordinary read
   of the variable `o` is not in the AST. Dropping a read finds fewer
   races (another thread writing `o` without synchronisation does not
   race with the fence) and removes a read of an indeterminate `o`, so
   it is again more defined than C17 and restricts only the compiler,
   which never reads `o`. **The whole expression is dropped**, not only
   a read: with no side effects, `1 / n ? memory_order_acquire :
   memory_order_relaxed` is not evaluated either, so its division by
   zero at `n == 0` is not undefined here, again more defined than C17
   (`docs/C-SEMANTICS.md`, *Atomics*). A driver test runs that fence while another
   thread writes `o`, and checks that the machine finds no race; another
   runs the division form with `n == 0` and expects a `seq_cst` fence
   and no `wrong`. **A `volatile` order expression is kept**: the
   frontend counts a volatile read as a side effect (`docs/C-SEMANTICS.md`,
   *Atomics*), so `atomic_thread_fence(o)` with `volatile int o` makes
   the volatile read event of `o` and is still the pinned `seq_cst`
   fence; a driver-to-trace control checks the `Event.vol` and the
   fence, beside the plain-read and increment tests.
15. **The lock-free query's argument is not evaluated (restriction).**
   `atomic_is_lock_free(p++)` (7.17.5.1) is folded to a constant when
   the answer is known (`lockFreeQuery`), and the folded form does not
   evaluate `p++`, as GCC's builtin does not either. 7.1.4p1 asks a
   library function implemented as a macro to evaluate each argument
   exactly once, so a program that relies on the side effect gets a
   different meaning from the frontend. **The fold also drops the
   argument's reads**: even without side effects, `atomic_is_lock_free(p)`
   reads `p`, and another thread's unsynchronised write of `p` races
   with that read in C17 but not in the folded AST, as for the dropped
   read of a runtime order variable (item 14). The semantics sees the
   AST, so the theorems cannot notice: this is a frontend departure,
   recorded in `docs/TRUST.md`, and a program whose query argument has
   side effects or races, **or contains an atomic operation**, is outside
   the fragment: folding can erase a race-free acquire load too (a
   reader that sees a published `_Atomic int *` with a relaxed load and
   reloads it with acquire inside `atomic_is_lock_free` must, by
   read-read coherence, see the publication and synchronize with it; the
   folded form does not, so a later relaxed payload load could read the
   old value). **The fold also erases undefined evaluations**: with
   `_Atomic int **pp` null, `atomic_is_lock_free(*pp)` evaluates `*pp`,
   which is undefined (6.5.3.2p4), while the folded form, which needs
   only `*pp`'s type, is defined; such a program is outside the fragment
   too (its argument's evaluation is undefined), and a driver test pins
   that the folded form of that call has no load. A driver test pins that the folded form of
   `atomic_is_lock_free(atomic_load_explicit(&pp, memory_order_acquire))`
   has no load, so a frontend change shows. Tests on the raw
   frontend output, before intake, pin today's behaviour (`p` is
   unchanged after `atomic_is_lock_free(p++)`, and the folded form of
   `atomic_is_lock_free(p)` has no read of `p`), so a frontend change
   shows. **What the driver refuses, before folding**: a query whose
   argument has side effects (1.4, #147), and one whose argument
   contains an atomic operation (any atomic node or atomic builtin
   call), both refused by the pre-lowering check with their own
   diagnostics and reject tests. The other two cases cannot be seen
   statically, since the same `atomic_is_lock_free(*pp)` can evaluate a
   live or a null `pp`: an argument whose C17 evaluation races or is
   undefined is an **execution hypothesis** of the C17 corollary (3.1,
   6.2), not a refusal.
16. **`atomic_fetch_add` and `atomic_fetch_sub` on an atomic pointer add
   bytes (implementation choice).** 7.17.7.5p1 makes these operations
   "applicable to an object of any atomic integer type"; p3 mentions
   address types ("the result may be an undefined address") and NOTE
   p5 likens them to `+=`, which scales by the pointee's size. GCC 11's
   `<stdatomic.h>` expands `atomic_fetch_add` to `__atomic_fetch_add`,
   which the frontend lowers, as GCC documents, as an addition of bytes
   (`.ptrAdd 1`); only Clang's `__c11_atomic_fetch_add` scales. So
   `atomic_fetch_add(&p, 1)` on an `_Atomic(int *)` advances `p` by one
   byte. The design keeps GCC's meaning, as the profile's choice for a
   case C17 does not define clearly, and records it in
   `docs/PROFILE.md` (PR C1). A frontend-output test, before intake,
   checks that the AST adds one byte, and, once #146 is fixed and 1.4's
   refusal lifted, a source-level test the value read back.
17. **Overlapping exchange buffers are undefined (restriction).** On
   the lock path the pinned `__atomic_exchange`, given distinct `val`
   and `ret`, copies the old object into `*ret` before it reads `*val`,
   so with partially overlapping buffers the bytes it installs depend
   on the overlap, and taking `*val` into a copy register first would
   install other bytes. C17's `atomic_exchange` passes its operand by
   value, and GCC 11's header passes distinct temporaries, so only the
   raw GNU builtin reaches this. The contract's precondition requires
   `val` and `ret` to be disjoint, **and each of them disjoint from the
   atomic object**. A `ret` equal to the object would make the result
   write, an ordinary write, clear the object's history (3.2) before
   the same RMW inserts its replacement after the entry it read. Failing
   the precondition is the program's undefined behaviour (`wrong`).
   Since only the GNU builtin, which C17 does not define, can reach this,
   no C17-defined program is affected. Regressions use a 24-byte object
   with buffers one byte apart, and one with `ret` equal to the
   object.
18. **A non-lock-free RMW is the frontend's helper load and
   compare-exchange loop (strengthening).** `casLoop`
   (`CFrontend/Elab/Body.lean` at `82abe900d`) lowers `x op= v` on an
   `_Atomic` object that is not lock-free into an `__atomic_load` with
   the RMW's order less its release part, then a loop of
   `__atomic_compare_exchange` calls. So the program the semantics sees
   has more reads than C17's one RMW: for an acquire RMW, the initial
   load can read a release store and acquire its payload, and the
   final compare-exchange can then read a later relaxed store of
   another thread that broke that release sequence. The lowered
   program reads the payload without a race, while C17's single RMW,
   reading the later store, does not acquire it. The extra edges are
   happens-before edges C17 does not give, so the lowering finds fewer
   races and is more defined, and it restricts only the compiler, whose
   code is that loop. The C17 corollary is stated for the program after
   this lowering (3.1). A litmus case (8) runs it, through the driver:
   a payload read after the RMW is race-free in the lowered program.
19. **An access through a zero-size allocation's result is defined
   (strengthening).** `malloc(0)`, `calloc` with a zero size,
   `aligned_alloc(al, 0)` with a supported alignment, and
   `realloc(NULL, 0)` return a block of one reserved byte (2.2), at the
   requested alignment for `aligned_alloc`, for
   its identity and the allocator's channels, and the semantics does
   not forbid accessing it, while 7.22.3p1 does. A program that makes
   such an access is defined here and undefined in C17, so the C17
   corollary (3.1) is stated for executions without one. A test writes
   through a `malloc(0)` result and checks that the source does not go
   `wrong`, so a change shows.
20. **A static `atomic_flag` without `ATOMIC_FLAG_INIT` starts clear
   (strengthening).** C17 7.17.8p4 makes the state of an `atomic_flag`
   that is not explicitly initialised with `ATOMIC_FLAG_INIT`
   indeterminate. The initial history entry of a static or
   thread-local one holds its zero-initialised bytes (3.4), which
   GCC's representation reads as clear, so the semantics starts it
   clear, defining what C17 leaves indeterminate. **An automatic one
   without an initialiser is a restriction**: it holds indeterminate
   bytes, and the frontend lowers `atomic_flag_test_and_set` to a byte
   exchange followed by a conversion to `_Bool`, which cannot convert an
   indeterminate byte, so its first test-and-set is undefined here,
   where C17 gives it one of the two states. Tests: a static flag
   without `ATOMIC_FLAG_INIT` tests clear, as one with it does, and an
   automatic one without an initialiser goes `wrong`.
21. **`thrd_exit` (and `pthread_exit`) ends the thread's automatic objects before its TSS
   destructors run (restriction).** C17 runs the destructors before the
   thread terminates (7.26.5.5p2–4), and the blocks of the activations
   that called `thrd_exit` have not ended (6.2.4p6), so a destructor may
   use a pointer to such a local. The pinned glibc unwinds the stack
   first and runs the destructors on the freed stack, where a local's
   storage can be reused, and the semantics follows it (2.1): such a use
   is undefined here. Programs that return from their start function
   are unaffected, since their locals have already ended in C17 too. A
   test passes a pointer to a local through TSS, calls `thrd_exit`, and
   expects `wrong`, and another does the same with `pthread_exit`.
22. **A stream's lock orders memory as a mutex does (strengthening).**
   7.21.2p7–8 gives each stream a lock that prevents races on the
   stream and restricts the interleaving of operations on it, but no
   synchronises-with edge from one holder's release to the next
   acquisition. The pinned glibc's lock (`lock cmpxchg` to take it,
   `xchg` to release it) gives one, and the stream functions' contracts
   follow it with a channel on the stream (2.2), so a plain write
   before one thread's nonempty `fwrite` and a read after another
   thread's later operation on the same stream do not race. It binds
   only the runtime, which provides it. It is outside the C17
   corollary (6.2). A test makes that pair and expects no race, and
   the existing empty-`fwrite` test still expects one.
   The same holds for glibc's stream-list lock, `list_all_lock`, which
   `fflush(NULL)` holds over its whole traversal and which opening and
   closing a stream take around the list update (2.6); its channel is
   the `streamList` key, and its regression has two null flushes over
   caller-managed streams only.
23. **A compare-exchange whose `expected` is `const` storage and whose
   comparison succeeds is defined (strengthening).** 7.1.4p1 makes the
   public `atomic_compare_exchange_*` call undefined as soon as
   `expected` points to non-modifiable storage; the GNU builtins, to
   which the header expands the public forms, write `*expected` only on
   a failed attempt, and the semantics follows them (2.6), so only a
   failed attempt goes `wrong`: a mismatch, or, for the inline weak
   form, a spurious failure on matching representations (7.17.7.4p5),
   which also writes back. The pinned generic helper does not fail
   spuriously, so through it only a mismatch goes `wrong`. It binds only
   the compiler, whose lowering writes `*expected` only on a failed
   attempt too.
24. **In exit processing that began at the last thread's end, the
   thread whose end would leave no thread never ends (follows the
   pinned runtime).** C17 says
   nothing to stop an `atexit` handler from creating a thread and
   joining it, and 7.26.5.6p2 would have the join return when the
   thread ends. On the pinned glibc, when exit processing began at the
   last thread's `thrd_exit` (2.1), the runtime's thread count is
   already zero, so the worker's end brings it back to zero and calls
   `exit(0)`, which blocks on the exit lock that the running handler's
   exit processing holds: the worker never ends and the join never
   returns (observed: the worker runs, and the process hangs in the
   join). Only a worker whose end brings the count back to zero
   blocks, and a blocked worker no longer counts, so a worker created
   after it blocks too: with two such workers, the one that ends first ends and is
   joined as usual (observed). The design follows it (2.1). It binds only the runtime.
25. **The last thread cannot be joined while its exit processing runs
   (follows the pinned runtime).** 7.26.5.5p5 ends the program "after
   the last thread has been terminated", so the thread has ended before
   the `atexit` handlers run, and a join of it by a thread a handler
   creates would return at once by 7.26.5.6p2. On the pinned glibc the
   handlers run on that thread before it finishes, so such a join waits
   until the process ends (observed: a worker created by a handler
   reaches `thrd_join` of the original thread, the handler then returns
   and the process exits with status 0, and the join never returns).
   The design follows it (2.2). It binds only the runtime.
26. **Reopening an unheld caller-managed stream leaves its lock count
   off by one (follows the pinned runtime).** POSIX's `flockfile` lock
   is a counted lock, and a `freopen` that does not take it should not
   release it. The pinned `freopen` releases it once on return for a
   stream that was caller-managed on entry, even when nobody holds it,
   so the count goes to −1; after that the first thread to take the
   lock by a single `flockfile` or a stream function never releases it,
   while one that takes it by `ftrylockfile`, which sets the count to 1,
   or by two nested `flockfile` calls, releases it at its first
   `funlockfile` (observed, 2.6). The design follows it (2.6).
   It binds only the runtime.
27. **Registering an exit handler orders memory before the handler
   (strengthening).** C17 7.22.4.2 and 7.22.4.3 say when a handler
   runs, not that the registrar's earlier writes are visible to it. The
   pinned glibc's handler list is guarded by a lock that each
   registration releases and the exiting thread takes before each
   handler (2.1), which gives that ordering; the contracts follow it with
   a channel, outside the C17 corollary (6.2). It binds only the runtime.
28. **A condition wait on a recursive mutex held more than once keeps
   the mutex (follows the pinned runtime).** 7.26.3.6p2 (`cnd_wait`) and
   7.26.3.5p2 (`cnd_timedwait`) say that the
   wait "atomically unlocks the mutex", and does not say what happens
   when the caller holds a recursive mutex at more than one level. The
   pinned glibc drops one level only, so the caller still owns the
   mutex during the wait and no other thread can lock it. On return it
   holds the original number of levels (observed: a peer's
   `mtx_trylock` returns `thrd_busy` during a depth-two
   `cnd_timedwait`, and two unlocks after it both succeed). The design
   follows it (2.2). It binds only the runtime.
### 1.3 Volatile is not atomic

A `volatile` access is an observable event (`Event.vol`), but it is not
atomic. Two `volatile` accesses in different threads that conflict and
are not ordered by happens-before race, and the race is undefined
(5.1.2.4p35 makes no exception for `volatile`); that example is of
non-atomic `volatile` objects. An access to a `volatile _Atomic` object
that is visibly `volatile` at the access is an atomic operation and a
`volatile` event, performed in one step; a cast-hidden one is an atomic
access whose event is dropped (1.4). The sequential atomics PR does this for loads
and stores, and still refuses `volatile` RMWs, exchanges and
compare-exchanges (4.2).

### 1.4 Known restrictions and imprecisions (interim)

These are refusals by `Intake` that last until a named later PR lifts
them. They are not departures from C17 (1.2): a refused program is
outside the fragment, not given a different meaning.

- **Inline atomic operations on `_Atomic` aggregates**, until R13
  (4.2; queue item *atomic-aggregates*). GCC inlines the generic
  atomic operations on a lock-free `_Atomic` structure or union of size
  1, 2, 4 or 8, but the sequential atomic rules size their access
  through the scalar `accessOf`, so such a node would not step.
  `Intake` refuses an inline atomic operation whose object has an
  aggregate type. Reject test: the driver refuses `atomic_load` and
  `atomic_store` on a four-byte `_Atomic` structure of two `short`s,
  with the refusal's message naming the aggregate; R13 turns that test
  into the positive one of 4.2.
- **The atomics forms of the documented frontend gaps**
  (`docs/C-SEMANTICS.md`, *Atomics*), each until its frontend fix.
  `Intake` lifts its blanket refusal of atomics only with a targeted
  refusal of each of these, made by the pre-lowering check (1.2.13),
  which still sees the builtin's name and argument types:
  - the GNU buffer operations (`__atomic_load`, `__atomic_store`,
    `__atomic_exchange`, and `__atomic_compare_exchange`'s desired
    buffer) on `_Bool` **and pointer** buffers (kim-em/lean-c-frontend#154).
    The typed lowering is undefined for a `_Bool` byte other than 0 and
    1, and freezes a pointer's provenance from integer bytes, where GCC
    copies the bytes. Reject tests: a `_Bool` buffer holding byte 2
    written through an `unsigned char *` (the existing test of
    `tests/lean/IntakeTests.lean`), and a pointer buffer whose bytes
    spell an address exposed only after the copy;
  - GCC's fetch builtins on a pointer object, whatever the operand
    (#146: the operand becomes `(long)(T *)n`, undefined for a negative
    `n`). Reject tests: `__atomic_fetch_add(&p, -4, __ATOMIC_RELAXED)`
    and `atomic_fetch_sub(&p, 4)`. The scaled operators (`++`, `--`,
    `+=`, `-=`) on an `_Atomic` pointer lower otherwise and stay;  - `__atomic_test_and_set` and `__atomic_clear` on a `volatile` object
    of a type other than `unsigned char` (#144: the qualifier is
    dropped);
  - `__sync_val_compare_and_swap` (and `__sync_bool_compare_and_swap`'s
    sibling form that yields the value) on a pointer object (#163: on
    success the lowering yields the `expected` operand, not the value
    read, so with the stored pointer to the start of one object and
    `expected` one past a different object at the same address, GCC
    returns the stored pointer and the lowering returns `expected`, and
    a dereference of the result tells them apart). Reject test: that
    call on an `int *` object;
  - `__atomic_is_lock_free` and `atomic_is_lock_free` whose pointer
    argument has side effects (#147: a folded query drops them);
  - a non-constant or side-effecting `weak` argument of
    `__atomic_compare_exchange` or `__atomic_compare_exchange_n`,
    whatever path the call lowers to (#160 and the frontend's `weakOf`:
    the read or the side effect is dropped; 2.6), refused before
    elaboration, where the argument is still visible.
  Each has a reject test naming the gap. #152 needs no refusal: the
  frontend keeps a non-constant order argument that has side effects
  (`memOrderOf`, and `unseqRMW` before an inline fetch). When the
  expression has no side effects (`hasSideEffects` is false), it drops
  **the whole expression** and selects `seq_cst`, not only a plain read,
  as `docs/C-SEMANTICS.md`'s *Atomics* records: so
  `atomic_thread_fence(1 / n ? memory_order_acquire :
  memory_order_relaxed)` with `n == 0` reaches a `seq_cst` fence
  without evaluating the division, a lost undefined behaviour (the
  settled intake policy is unchanged; 1.2.14 lists it). An acceptance test runs `atomic_thread_fence((++n, o))` and
  checks that `n` is incremented exactly once and that the fence is
  `seq_cst`; the existing test of the plain-read case stays.
- **Inline atomic operations on scalar types the sequential rules do
  not step**: a type `atomicScalarOk` rejects (`VerifiedCCSpec/C/Value.lean`),
  such as `_Atomic(float _Complex)` or an `_Atomic` enumeration, though
  the frontend emits `atomicLoad` for it. `Intake` refuses an inline
  atomic operation on such a type until a rule for it exists. Reject
  tests: the driver refuses `atomic_load` on an 8-byte
  `_Atomic(float _Complex)` and on a 4-byte `_Atomic` enumeration.
- **Atomic operations on a type that needs a partial-word or mixed
  helper path** (1.2.13): sizes 3, 5, 6, 7 and 9 to 15, and
  power-of-two sizes up to 16 with smaller alignment. This lasts until
  the open item "supporting odd-size atomics without a dedicated
  block" (section 12) is taken up.

**Known imprecisions (interim).** These are cases where the design
is weaker than C17 for a defined program, until a named fix: it drops
an observable `volatile` event that C17 requires. None of them makes
a defined program undefined, because decision 72 forbids a spurious
`wrong`. A cast-hidden object cannot be refused at intake, so each is
treated as a non-`volatile` access. **The volatile access is not in
the trace**, and the theorems do not promise it. Each has a regression
showing that the program does not go `wrong` and makes no `Event.vol`
for that access, and that the compiled program, run on the target
model, completes: the target admits the access with no volatile event
(5.2). Ruled by the coordinator, after round 90.

- **A `volatile atomic_flag` reached through a `void *`** by
  `atomic_flag_clear` or `atomic_flag_test_and_set` (and their
  `_explicit` forms). C17 defines the call (7.17.8.1 and 7.17.8.2 take
  `volatile atomic_flag *`), but the inline lowering makes an atomic
  store or exchange of the flag's byte (`atomicStore`, `atomicExchange`)
  with no `Event.vol` (R11, 4.5). The access stays atomic; only the
  event is dropped. The fix is
  kim-em/lean-c-frontend#177: the inline lowering must use the
  parameter's qualified type.
- **A union with a `volatile` member, reached through a `void *`**
  (a settled ruling). Two cases are kept apart. (a) **An access to the
  overlapping ordinary member**: with `int i` and `volatile int v`
  overlapping, `&u.i` passed through a `void *` and used as an `int *`
  is an access to `i`, which C17 defines; an overlap-only check
  (`VolTouch` at the resolved bytes) would call it a non-volatile
  access to the volatile `v` (`docs/C-SEMANTICS.md`, the union case).
  (b) **An access to the `volatile` member itself through the
  recovered unqualified pointer**, which C17 6.7.3p7 makes undefined.
  Both are made as non-`volatile` accesses: no `Event.vol`, no
  resolved-object check and no `wrong` for the qualifier, so (a) gets
  no false `wrong` and (b) is more defined than C17. The concurrent
  wrapper reuses the sequential verdict and adds no volatile check of
  its own (its overlap check of 3.3 is between atomic histories, not
  qualifiers), so it inherits no false `wrong` either. **The fixtures
  use foreign-defined storage**: `Slice.memberOk` refuses a unit type
  with a `volatile` member (`VerifiedCCSpec/Frontend/Slice.lean`), so a
  compiled fixture declaring the union cannot reach intake; a foreign
  component defines the union and passes `&u.i` (and, for (b), `&u.v`)
  as `void *` to a unit. Source regressions expect no `Event.vol` and
  no `wrong` for each case; a target regression checks that the image
  admits the access with no volatile event (5.2).
- **The out-of-line flag calls on a cast-hidden `volatile` flag**, such
  as `(atomic_flag_clear)((void *)&f)` with `f` a `volatile
  atomic_flag`. The call reaches the pinned `libatomic` function, which
  makes no `volatile` event (6.2). #177 does not remove this one. It
  stays until the helper interface carries the `volatile` access.
- **An out-of-line flag function reached through a foreign pointer**:
  a separately linked component returns `&atomic_flag_clear` (or
  `atomic_flag_test_and_set`), and a compiled unit calls it on a
  visibly `volatile atomic_flag`. `Intake` refuses taking these
  functions' addresses in the units (2.6), but it cannot see a
  pointer that a foreign component returns. The call is an ordinary
  foreign call under the generic foreign-call contract, with no promise
  beyond it and no `Event.vol` (2.6). It stays: such a call is outside
  `libatomic`'s contracts.
- **A cast-hidden `volatile` object reached by an ordinary atomic
  helper call**, such as `atomic_load_explicit((const _Atomic int
  *)(void *)&v, o)` with a runtime `o` and `v` defined
  `volatile _Atomic int`. C17 defines it, since the generic functions
  take `volatile`-qualified pointers and the cast makes no access
  through an unqualified lvalue. The helper call is an ordinary atomic
  access (R11, 4.5). #177 does not remove this one either. **The inline
  scalar path is the same**: with a constant order
  (`atomic_load_explicit((const _Atomic int *)(void *)&v,
  memory_order_acquire)`), the pinned frontend's `atomicObjArg` builds
  the lvalue from the cast pointer's unqualified pointee type, so the
  inline access has no `Event.vol` either, and the generic-helper gate
  does not apply. A regression makes that constant-order call and
  expects no `Event.vol` and no `wrong`.

A `volatile` object that is visible at a call **that lowers to a
`libatomic` call** (a runtime order or an object that is not
lock-free) is still refused statically by `Intake` (R11, 4.5, 6.2), so
these entries cover only what intake cannot see. **R11 also refuses
the visibly `volatile` flag operations that lower inline** and lose the
qualifier there (`atomic_flag_clear(&f)` and
`atomic_flag_test_and_set(&f)` on a visible `volatile atomic_flag`,
until kim-em/lean-c-frontend#177); the cast-hidden form is the entry
above. A visibly `volatile
_Atomic` load or store with a constant order on a lock-free object
(`atomic_load_explicit(&v, memory_order_acquire)`) is not refused: it
is the supported inline path of R8 and makes its `Event.vol`. C4c records them in `docs/C-SEMANTICS.md`,
*Known imprecisions*.

## 2. Threads in the open semantics

### 2.1 Threads are created by the environment

*In part B (the next PR in the stack, #149).*

### 2.2 The library's synchronisation: environment channels

C17 specifies synchronisation at several library calls:
- the completion of `thrd_create` synchronizes with the start of the new
  thread (7.26.5.1p2);
- the end of a thread synchronizes with the completion of `thrd_join`
  on it (7.26.5.6p2);
- earlier unlocks of a mutex synchronize with a lock (7.26.4.3p2), and
  with a **successful** `mtx_timedlock` or `mtx_trylock` (7.26.4.4p2,
  7.26.4.5p2). Their busy, timed-out and error results perform no
  `syncAcq`;
- each deallocation synchronizes with the next allocation of the same
  region, in a total order of the calls that allocate or deallocate it
  (7.22.3p2).

The library makes these edges with memory of its own, which is no
object of the program (7.1.4p5: implementations "may share their own
internal objects between threads if the objects are not visible to users
and are protected against data races"). So the model gives the
environment **synchronisation channels**: two new operations,
`EnvOp.syncRel (k : Key)` and `EnvOp.syncAcq (k : Key) (R : Finset RelId)`.
`syncRel k` adds a release to channel `k`, with a fresh identity and the
acting thread's snapshot (its clock and views, 3.5). `syncAcq k R` joins
the snapshots of the releases `R` on `k` into the acting thread. `R` is
closed under each thread's earlier releases on `k`: acquiring one of a
thread's releases acquires all its earlier ones. The contract says
which releases an acquire must include: a mutex lock all the releases
so far, a join the joined thread's end. An acquire that leaves out a
release the contract requires is the environment's violation. Leaving
releases out models a library acquire that has not yet seen a release
(a lock that acquires only the unlocks before it); a `call_once` that
finds the flag complete is not such a case, and acquires the effective
call's release (7.26.2.1p2, below). A test has a thread first enter
`call_once` after completion and read the initialiser's plain
payload, without a race.

**Channels are not barriers.** Neither operation drains a store buffer
on the target (5.2). A library operation whose barrier the proof
needs (a `libatomic` path, 5.2) says so in its contract, with an
explicit **`EnvOp.drain`** in its operation list; the
synchronisation-object calls have none (below). `drain` has no effect in the
source, where it is not a fence: an unrelated mutex lock is not a
release or acquire fence, and C17 gives it no edge (7.17.4p2–3). On the
target it drains the acting thread's buffer. Using `afence seq_cst`
instead would invent happens-before: a thread that writes a plain
payload, locks a private mutex and relaxed-stores a flag would
publish the payload to a thread that acquire-loads the flag, which
C17 does not do. A litmus row keeps that payload read a race (3.7). **Synchronisation-object calls carry no `drain`** (D14). On the
target a missing barrier only adds behaviours: the buffer may drain
at any time anyway, so a model without a drain allows everything the
hardware does on any glibc path, with or without a locked instruction.
A drain on a path the hardware takes without one would forbid real
executions: `call_once` on a completed flag is a plain load, and two
threads that each make a relaxed store, call `call_once` on a
completed flag, and then load the other's variable can both read zero
on x86-TSO. The source needs no barrier from these calls either: they
give release/acquire edges through the channels, and C17 gives them
no `seq_cst` effect (7.17.4p2–3). So the model allows that outcome,
and the TSO tests include this case (8). The drains the proof needs
are the `libatomic` paths' (5.2, kept path-exact), `spawn`'s and the
thread end's. One premise stays: **lock elision is disabled** (the
glibc tunable `glibc.elision.enable` unset, the default), since a
transactional critical section is outside the TSO model; it is
recorded in `docs/TRUST.md` with the pinned glibc, and the hardware
harness checks it at startup.

**Keys.** A `Key` is one of:
- `thread t`, for a thread's **end**: `threadEnd` releases on it and a
  join selects that release. The start is a separate mechanism:
  `spawn` copies the creator's snapshot into the child directly (2.2),
  and puts no release on `thread t`, so a join of a child that has
  started and not ended has nothing to select;
- `obj g`, for one initialisation (a generation `g`) of a
  synchronisation object: a mutex, a once-flag, a condition variable or a stream;
- `exitFuncs` and `streamList`, for the exit-handler list and the
  stream list, each a constructor of its own;
- `byte a g`, for the allocator, by address and deallocation generation.

How the generations are chosen, the synchronisation-object accesses
(D14) and the per-function contracts that use the channels are in part
B (the rest of 2.2).

### 2.3 Per-thread TLS instances

*In part B (the next PR in the stack, #149).*

### 2.4 Per-thread stacks and TLS areas on the target

*In part B (the next PR in the stack, #149).*

### 2.5 Trace events carry the thread, and contracts see it

*In part B (the next PR in the stack, #149).*

### 2.6 Environment memory operations with orders

*In part B (the next PR in the stack, #149).*

## 3. The source memory model: lifting the sequential semantics

### 3.1 The choice: an operational machine over the sequential semantics

The sequential semantics is a small-step relation over `State`, with one
`Mem` holding blocks, provenance, placements and bytes. Its behaviours
are those of an `LTS` (`Behaves`), with trace prefixes, undefined
behaviour after a prefix, divergence and reactive traces. The concurrent
semantics has to keep all of that. It also has to keep the open
semantics with its environment, the lazy placement of addresses, and
TS 6010 exposure, all of which are global to the process.

There are two ways to present a C11-style model:

- **Axiomatic**: the per-thread semantics produce candidate event sets,
  with arbitrary values for loads, and a consistency predicate over
  relations (sequenced-before, reads-from, modification order, S,
  synchronizes-with, happens-before) selects the executions. This is how
  5.1.2.4 and 7.17.3 are written. But it needs "value guessing" for every
  load, and in this semantics a load's result depends on global state
  (exposure, placement constraints, ambiguous provenance picks, block
  lifetimes). It also needs a notion of trace, prefix and divergence for
  sets of events, which `Sem.Behaviour` does not have.
- **Operational**: an interleaving machine whose global state is the
  shared `Mem` plus the bookkeeping that 5.1.2.4 and 7.17.3 need. That
  bookkeeping is per-thread vector clocks for happens-before, a
  modification order per atomic location, per-thread views for
  coherence, release-sequence information for synchronizes-with, and
  a `seq_cst` frontier for S. Each step of one thread is a step of the
  sequential semantics. The machine is an `LTS (CState × List TEvent)
  TEvent`, so `Behaves`, `Refines` and `Safe` apply unchanged.

**Proposal: the trusted definition is the operational machine**
(`VerifiedCCSpec/C/Conc/`, documented in a new `docs/C-SEMANTICS.md`
section). Its rules cite the paragraphs of 5.1.2.4 and 7.17 they
implement. A **validation theorem** then proves each finite execution of
the machine **that meets the corollary's hypotheses** (stated below and
listed in 6.2; among them, that it reaches no overlap verdict of 1.2.6)
consistent with an axiomatic transcription of C17's 5.1.2.4
and 7.17.3–4 (`C17Exec.Consistent`, written paragraph by paragraph from
the C17 wording, outside the trusted base). It also proves that the
machine detects every race of the execution it produces (PR C4e).
**Channels are in scope only where they implement a C17 edge.** An
arbitrary contract can perform `syncRel` and `syncAcq` on any key, and
so order a plain write and read that no C17 synchronisation orders.
The theorem is therefore stated for executions in which **the
unwitnessed channel edges, taken together, are redundant**: with every
unwitnessed edge removed at once, and happens-before recomputed from
the witnessed edges only, every read has the same eligible entries, and **every violating pair
is the same, with the same classification** (race, overlap or
lifetime, and its origins), not only every step's verdict: with A and
B reading `x` and C writing it, A unordered with C and B ordered before
C only by an unwitnessed channel, C's step is `wrong` either way, but
removing the channel adds the pair (B, C), so the execution relies on
the channel. That holds for every race pair, every **overlap pair**
(1.2.6: a retirement that is ordered only through an unwitnessed edge
is unordered without it) and every **lifetime verdict** (1.2.10: an
access ordered before its object's end only through an unwitnessed
edge is a lifetime violation without it). That is what "relies on" means
below: an execution is outside the corollary exactly when removing
all its unwitnessed edges together changes a read's eligible entries
or the set of violating pairs (race, overlap or lifetime) or any
pair's classification. A regression has the A, B, C program above and
checks that it is outside the corollary. A regression
has a worker access an allocation and register an exit handler that
frees it on another thread, ordered only by `exitFuncs`, and checks
that the execution is outside the corollary. A test has two relaxed stores of
different widths to reused allocated storage, ordered only by a stream
lock hand-off, and checks that the execution is outside the
corollary. Testing edges one at a time would not do: two
unwitnessed stream hand-offs that both order one payload write before
one read are each redundant alone, but removing both exposes the
race. Tests put two stream operations on one thread in scope, a
cross-thread stream hand-off of a payload out of it, and the two
redundant hand-offs out of it too. A witnessed
edge is one where the release and the acquire are performed
by contracts of C4c for C17 library functions, and the pair is one of
the edges C17 gives (7.26.5.1p2, 7.26.5.6p2, 7.26.4.3p2–7.26.4.5p2,
7.26.2.1p2, 7.22.3p2). **The witness is over the releases the acquire
selects**: `syncAcq k R` takes only the releases in `R` (2.2), and the
rule is stated over that set. **It may be transitive**: only the latest
selected release need be a direct C17 edge; each earlier one in `R`
must happen before it (in C17's happens-before), so taking it adds
nothing C17 does not already order. A contract whose acquire selects
all releases on the key so far, such as a mutex lock, whose unlocks are
ordered by the lock chain, or a once flag's single completion, meets
this with `R` the whole key; a contract that selects one of two
unordered releases to a key does not import the other. A test has two
threads release to one key and an acquire select one, and checks that
the other thread's payload read still races; an allocator key has one release (its generation,
2.2), so its witness is always direct. A regression reuses one address
three times across two threads and checks that the execution is in the
corollary's scope. **The stream channel is not among them**:
7.21.2p7–8 requires the stream lock to prevent races on the stream
and to restrict the interleaving of stream operations, but does not
say that releasing it synchronises with its next acquisition, as
7.26.4 says of mutexes. The channel is a pinned-runtime guarantee
(strengthening 1.2.22), kept by `ConcRefines`; in the C17 corollary a
stream-channel acquire has no witness, so executions whose ordering
of a conflict relies on one are outside it. **`spawn` needs the same witness**,
since it copies the creator's snapshot into the child (2.2): it must be
performed by C4c's `thrd_create` contract, which is C17's thread-start
edge (7.26.5.1p2). **A `pthread_create` start is not a C17 witness**:
its edge comes from POSIX (D10), so it is kept by `ConcRefines`, and
executions whose ordering relies on one are outside the literal C17
corollary, as stream channels are. The same holds for every POSIX function's edge
(`pthread_join`, `pthread_mutex_*`, `pthread_once`), and a condition
wait contributes only its mutex edges. A `spawn` by a
foreign component's or a top-level contract is outside the C17
corollary. The channel-free core is the special case with no channels
and no `spawn` but those. Channels of foreign components' contracts are
outside it: they model synchronisation that the foreign code
implements, whose C17 justification is that code's own. The
validation theorem plays the role the interpreter-soundness theorem
plays for `CFrontend.Interp`: it ties the trusted definition to the
standard's own formulation. Decision D1.

The machine allows a subset of C17's executions (section 1.2). **Under
the hypotheses below and in 6.2**, every execution it allows is one
C17's **memory model** allows, and it detects every race in every
execution it allows; an execution outside them (one with an overlap
verdict of 1.2.6, say) is covered by the refinement theorems only. The
internal transcription `C17Exec.Consistent` uses byte-level locations
(below); the C17 corollary adds the hypotheses that tie it to C17's own
conflict relation. These are claims of
memory-model consistency, not of the library's conformance. Some
documented runtime departures change only a call's **result**: the
address-sensitive, under-aligned-aggregate and 16-byte lock-free
query answers (6.2). These are the environment's and outside the
transcription. An execution that uses such a result is still covered
as a memory-model execution, but the corollary does not certify that
the result conforms. Departures that change a call's **memory accesses
or ordering** take the execution outside the corollary altogether
(6.2's hypotheses). The `aligned_alloc` success for an unsupported
alignment (2.2) is of both kinds. Its result is not certified, and
when it reuses freed storage its allocator acquire has no C17
witness, because C17 makes the call fail. So an execution that relies on that acquire is outside the corollary, and so is one that accesses the storage the call returned, since C17 requires a null result (7.22.3.1p2) and has no object for the access; one that does neither is covered as a memory-model execution. Tests take fresh storage (no reuse, a write through the result) and reused storage apart. Both claims are about the program **after
the normalisations of 1.2**: `consume` read as `acquire` (1.2.1), the
atomic operators sequenced like calls (1.2.8), `atomic_init` as a
relaxed store (1.2.12), and the runtime orders the frontend makes
`seq_cst` (1.2.14), and the non-lock-free RMWs lowered to a helper
load and a compare-exchange loop (1.2.18); and they exclude
executions that access a zero-size allocation's result (1.2.19),
executions with an atomic access to **foreign union storage** holding
two distinct overlapping `_Atomic` members (1.2.6: the span key merges
their histories; a union with one `_Atomic` member and an overlapping
ordinary member stays in, by 1.2.11's extension; a foreign-storage
regression checks the exclusion), executions in which a **folded
lock-free query's argument** would, evaluated as C17 requires, race or
be undefined (1.2.15), and
executions that rely on the **split edges of a lock-path helper
RMW** (the GNU lock-path exchange orders its ordinary write of `*ret`
after its acquiring read and before its releasing install, 2.6, while a
C17 exchange is one atomic RMW, 7.17.7.3p2, with no ordinary access
inside it: A reads the result buffer and release-stores, B's
`acq_rel` helper exchange reads A's store and writes the buffer, C
acquires B's value and reads the buffer; both reads are race-free in
the machine and not in C17, a regression checks the machine's verdict
and its exclusion from the corollary), executions with **any compare-exchange whose comparison covers padding
or other undefined bytes**, successful or failing (the settled
exclusion, with `AByte.undef` unchanged in this PR), among them those in which a
strong generic compare-exchange fails only because the comparison
resolved undefined bytes of a representation copy independently (2.6:
the over-approximation that lets the first such attempt fail, which
7.17.7.4p3 does not). They take 7.17.3p13 in its acyclicity reading (1.2.2, D15), not its literal one. And they use **byte-level memory locations**
(1.2.11): the transcription `C17Exec.Consistent` takes as memory
locations the bytes, and the runs of adjacent bit-fields (3.14's
second case), not C17's scalar objects. **Lifetime ends are not C17
races**: the synthetic writes of 1.2.10 at an object's lifetime end
(`MemAccess.kill`) are the machine's way of checking 6.2.4p2, and C17
5.1.2.4p4 does not count a scope exit as a conflicting modification,
so the transcription separates them. A verdict caused by such a write
(a worker's read of another thread's automatic object, its completion
signalled by a relaxed atomic, before the owner leaves the scope) is a
**lifetime violation**, stated apart from the race verdicts; the
validation theorem's race-exactness claim is over the other accesses
only, and its lifetime claim says that each lifetime-end verdict is an
access not happening before the end of its object's lifetime
(1.2.10's restriction). A regression has that relaxed-signal program
and checks that the verdict is classified as a lifetime violation, not
a data race. The validation theorem states
them for the normalised program under that transcription. It agrees
with C17's own conflict relation on executions in which no two
accesses of different threads touch different bytes of one scalar
object, **or different bytes of one run of adjacent bit-fields through
representation accesses** (1.2.11), which a hypothesis of the C17
corollary states. Accesses through distinct overlapping members of a
union (an `_Atomic unsigned char a` and an `unsigned char b`, or an
`int` and a `float`) conflict under 1.2.11's reading, and
`C17Exec.Consistent`'s conflict relation is transcribed with that
reading, so the corollary covers those executions as races. **The same
reading makes an ordinary member's write a side effect on the atomic
member**: with `_Atomic unsigned char a` and `unsigned char b`
overlapping, a thread that stores `0` to `a`, writes `1` to `b` and then
relaxed-loads `a` gets `1` here (the write clears `a`'s history, 3.2).
Under 1.2.11's reading the write to `b` modifies `a`'s storage, so the
transcription counts it as a side effect on `a`, last in its
modification order (the race check orders it after every earlier
access), and 6.5.2.3's footnote 97 gives its value as the
reinterpreted bytes; 5.1.2.4p23 is then met. A corollary regression
runs that thread and checks the execution is consistent. A write to
`b` from another thread that is unordered with the accesses to `a` is
still a race (`wrong`), and a second regression checks it: a thread
relaxed-stores `a`, another writes `b` with no ordering, and the
machine reports the race. Outside
those cases the two conflict relations agree. For the original C17
program the machine can miss a race that only the weaker ordering
exposes: a `consume` load that reads a release store, followed by an
ordinary read that carries no dependency from it, is ordered after the
release here and not in C17 (5.1.2.4p14–18). Such a race is not
undefined behaviour of the normalised program. The compiler is held to
the normalised program, so this is a strengthening (it defines more),
never an unsoundness. Missing some of C17's executions only removes
behaviours, and with them possibly some undefined behaviour. That is
"more defined than C", which restricts only the compiler.

### 3.2 Global state

The shape below is a sketch for the PR, not final Lean:

```lean
namespace VerifiedCC.C.Conc

abbrev TId := Nat
/-- A vector clock: for each thread, how many of its steps are known to
happen before. -/
abbrev Clock := TId → Nat

/-- An atomic location: a block, an offset and a width (1.2.6), with
no type. The width is 1, 2, 4 or 8 for the units' atomics, and the
object's size for an object accessed through `libatomic` (2.6). Every
atomic access to a span uses that span's history: a typed access, a
sized helper call (`__atomic_load_4` and the like, which carries only
an address and a width), a GNU builtin on ordinary storage, and the
byte access through `derefAs p ucharT` (4.5) that lowers
`atomic_flag_test_and_set` and `atomic_flag_clear`. Regressions:
- a thread writes a payload and release-`atomic_flag_test_and_set_explicit`s
  a flag, and a peer `atomic_load_explicit`s the flag with acquire,
  sees it set and reads the payload, with no race;
- a GNU release `__atomic_store_n` of an ordinary byte, followed by a
  peer's acquiring `__atomic_test_and_set` that sees it set and reads
  the payload, with no race;
- a thread release-stores an `_Atomic unsigned` flag inline, and a
  peer acquire-loads it through the sized helper and reads the
  payload, with no race. -/
structure Loc where
  b : BlockId
  off : Nat
  size : Nat

/-- Entries have identities that never change, so that views, snapshots
and the frontier stay attached to the same store when another is
inserted before it. -/
abbrev EntryId := Nat

/-- A view: for each location, the entry at or after which the thread
must read (none: any entry). Positions are looked up from identities in
the current order, so inserting an entry moves nothing a view points
to. -/
abbrev View := Loc → Option EntryId

/-- What a release passes on to an acquire that synchronizes with it:
the releasing thread's clock and view (5.1.2.4p11, 7.17.4p2–4). -/
structure Snap where
  clock : Clock
  view : View

/-- One store in a location's modification order (5.1.2.4p7). -/
structure Entry where
  id : EntryId
  bytes : List AByte   -- with pointer fragments, as `Mem` holds them
  writer : Option TId  -- none for the initial entry (3.3)
  rmw : Bool
  sc : Bool
  /-- Whether a thread other than the writer has read it (1.2.3). -/
  published : Bool
  /-- For a release store or RMW, its own snapshot. For any other
  modification, the snapshot at the writer's last release fence, if
  any (the hypothetical release sequence of 7.17.4p2–3). -/
  head : Option Snap

/-- Who an access is charged to (2.6): the program (the units, and the
environment acting through a call's arguments, 7.1.4p5), or the
environment on its own account. -/
inductive Origin where
  | prog | env

/-- Per byte, for race detection (5.1.2.4p35): for each thread, each
kind of access and each origin, the clock value of its latest such
access. Keeping all
four kinds per thread is what makes the check exact: a later atomic
access by a thread cannot hide its earlier non-atomic one. -/
structure Access where
  naRead  : TId → Origin → Option Nat
  naWrite : TId → Origin → Option Nat
  atRead  : TId → Origin → Option Nat
  atWrite : TId → Origin → Option Nat

structure Thread where
  st : State           -- the sequential state; its `Mem` field is a stale copy, ignored
  clock : Clock
  view : View
  relFence : Option Snap   -- the snapshot at the last release fence
  acqPend : Snap           -- joined from non-acquire reads, taken at an acquire fence
  tls : TlsMap             -- this thread's instances (4.3)

inductive CState where
  | run (ths : TId → Option Thread) (m : Mem) (mo : Loc → Option (List Entry))
        (acc : BlockId → Nat → Access) (scF : View) (chan : Nat → Snap)
        (nextId : EntryId)
  | wrong | envWrong | halted | trapped
```

`m` is the authoritative memory. For a location with a history, its
bytes in `m` are those of the last entry of `mo ℓ`. Non-atomic accesses
read and write `m` directly. In an execution without races, a non-atomic
read of a non-atomic scalar sees the unique visible side effect
(5.1.2.4p20 and NOTE 9), which for a location without a history is the
last write in the interleaving. **What decides is whether the span has
an atomic history, not its declared type**: two threads can make GNU
atomic stores to an ordinary `int`, and a plain read after joining both
is race-free although the two stores are unordered; the span has a
history, so the read gets the last entry of its modification order,
as below. That rule does not select a write for a
representation read of an atomic object, such as a `memcpy` of it,
whose writes need not be ordered with each other. **The model's rule
for such a read is the last entry of the object's modification
order**, which `m` holds, and which need not be the last
write executed: in 5.3's middle-insertion schedule, A's store of `1`
executes before B's exchange installs `2`, but A's store is last in the
order, so a race-free `memcpy` of the object after joining both
writers reads `1`. The middle-insertion row of 3.7 adds that read. Any other case is a race, which
the machine detects.

**A location without a history** (`mo ℓ = none`) behaves as if its
history were a single **initial entry**, holding the current bytes of
`ℓ` in `m`, with no writer, no head, and published. The first atomic
access to `ℓ` creates that entry. This covers:
- static initialisation (the startup memory);
- the initialisation of automatic and TLS objects, which is not atomic
  (7.17.2.1, and the frontend's *Static and thread storage*: "an object
  of atomic type is initialised as its non-atomic type");
- but **not `atomic_init`** (7.17.2.2). It reaches the semantics as a
  relaxed atomic store, by two routes: the frontend lowers
  `__c11_atomic_init` to a relaxed `atomicStore` for a lock-free object
  and to a generic `libatomic` store otherwise
  (`CFrontend/Elab/Body.lean` at `82abe900d`, the revision this design
  was reviewed against and the one `origin/main`'s `lake-manifest.json`
  pins), and GCC 11's
  `<stdatomic.h>` defines the `atomic_init` macro as a relaxed
  `atomic_store_explicit`, which no elaborator can tell apart from an
  explicit relaxed store after expansion. The machine reads it as what
  it receives, a relaxed store. That is strengthening 1.2.12.

The race check makes these non-atomic writes happen before the first
atomic access, or the access is a race (7.17.2.2p3: "concurrent access
to the variable being initialized, even via an atomic operation,
constitutes a data race"). A non-atomic write to bytes of a location
with a history removes the history (`mo ℓ := none`). The race check has
shown that every earlier access to the location happens before the
write, so the write is last in the modification order (5.1.2.4p25), and
by write-read coherence every later read must read it or a later store
(5.1.2.4p31). The implicit initial entry is exactly that. Views that
name a removed entry are then void. **The removal keeps the span's
ordering record**: it is the same per-byte, per-origin record as a
retirement's (1.2.6): the block keeps, for each byte of the removed
history's span, one join of the clocks of its `prog` accesses and one
of its `env` accesses, so a later atomic access of another offset or
width must still be ordered after them, and its verdict follows the
origins of the pairs it violates. A variant of 1.2.6's partial-retirement
regression has a plain write to byte 0 of a 4-byte atomic location and
then another thread's unordered GNU atomic store to byte 2, and expects
the overlap verdict; an environment-only variant has the 4-byte access
made by a foreign thread, the plain write by a unit ordered after it,
and a third, unit thread's unordered atomic access to byte 2, and
expects `envWrong`.

### 3.3 One step of one thread

A step of thread `t` runs one step of the sequential relation `Step` on
`t`'s state, with the global memory plugged in. If the step performs an
atomic load or RMW, the memory plugged in is a *view memory*
`m[ℓ ↦ e.bytes]`. Here `e` is the entry of `mo ℓ` that the operation
reads, chosen among those that the rules of 3.4–3.6 allow. The step's
atomic access is its `AtomicStep` label, and its ordinary accesses are
in the access journal (4.1). The concurrent rule then:

1. **checks for races** (5.1.2.4p4, p35). For each byte that an access
   of the step touches, it looks at the byte's `Access` record. Two
   accesses conflict when at least one writes. A conflicting record of
   another thread `u` races with this access when its clock value is
   greater than the checking clock's entry for `u`, so that it does not
   happen before this access, and when at least one of the two is
   non-atomic. **The checking clock depends on the access and its
   place in the step.** For the step's ordinary accesses that come
   before its atomic access (the journal, 4.1, such as the read of
   `*expected` before a compare-exchange), it is `t`'s clock before the
   step. For those that come after an acquire in the same step (a
   failed compare-exchange's write-back of `*expected` after a failure
   read with acquire order, 4.1), it is the joined clock. A positive
   test: a producer only reads `*expected` and then makes a release
   store; a compare-exchange whose failure read, with acquire order,
   reads that store writes `*expected` back without a race. For the step's atomic access itself, when it is an acquire
   (an acquire or `seq_cst` load, or an RMW whose order includes
   acquire), it is `t`'s clock joined with the snapshot that the access
   synchronizes with (3.5). An acquire load that reads a release store
   is ordered after everything that happens before the store, including
   a non-atomic initialisation of the same object by the storing thread
   (5.1.2.4p11, p18, p35), so that pair does not race. A race takes the
   step to `wrong`, or to `envWrong` (3.3, below). The granularity is the
   byte (strengthening 1.2.11), except that a bit-field access's
   footprint is the bytes that its run of bit-fields occupies (3.14;
   4.4, R9). The access is then recorded under its thread and kind;
2. **updates the location's history** for an atomic store or RMW. The
   entry goes in at a position allowed by 3.4, with a fresh identity.
   A read by a thread other than the entry's writer sets `published`.
   Then, **for every atomic access, read-only ones included**, the new
   global memory is the step's output memory with the contents of `ℓ`
   set back to the bytes of the last entry of `mo ℓ`. A stale load or a
   failed compare-exchange ran on the view memory, whose bytes at `ℓ`
   are an older entry's. Taking its output memory as it is would roll
   `ℓ` back. Discarding it would lose what the step changed besides
   contents (exposure, placement constraints, provenance picks from the
   decode). So only the contents of `ℓ`'s bytes are restored, and every
   other field of the output memory is kept. After a store inserted
   before the end, the last entry is not the new one;
3. **updates `t`'s clock, view, `relFence` and `acqPend`** (3.5, 3.6).

   **Ticks.** A thread's own clock entry starts at 0, and it is
   incremented **before** each access or operation the thread makes,
   so every access is recorded with a fresh tick of at least 1. A
   thread that has seen nothing of `t` has 0 for `t`, so the strict
   comparison of step 1 sees even `t`'s first access, the
   initialisation of a new thread's TLS among them (2.3). A release
   snapshot is taken after the release operation's tick, so it
   includes the operation itself.

   **For an RMW, the acquire comes before the release.** The new
   entry's `head` (3.5) is taken from `t`'s state after the RMW's
   acquire join, so an `acq_rel` or `seq_cst` RMW passes on what it
   acquired. In the relay where A writes a payload and release-stores
   `x`, B reads that store with an `acq_rel` RMW and then relaxed-stores
   `x`, and C acquires B's store, C's acquire finds B's RMW at the head
   of the release sequence through B's store, with A's snapshot joined
   in, so C reads the payload without a race. The step builds the entry
   after step 3's join and installs it in step 2's position. A litmus
   row checks the relay (3.7).

Steps that make an event (external calls, returns, `volatile` accesses)
are taken by one thread and are tagged with it. **Every step that
applies an operation list goes through the concurrent checks.** These
are `extRet`, `envStep`, `callIn` and `threadEnd`, and also `exit`,
`abort`, `asmStep` and `asmRet`, which apply operation lists in
`VerifiedCCSpec/C/Step.lean` already. Each applies its operations as
now, one after another, with the race checks, the history updates for
the atomic operations of 2.6 and the channel updates of 2.2. So an
`exit` makes its final buffer reads with race checks against live
workers before the machine halts, **each stream flush as its own
pending-exit step** (the target finishes stream cleanup before
`Event.exit` and can wait on a stream's lock between flushes, 5.2), so
a prefix can hold a racy flush read and its verdict without the final
`exit` event, and an assembly `armw` (7.2) updates
the object's history before `asmRet` returns. Each event permits the
operations the sequential rule permits, plus `spawn` where 3.3 allows
it. A regression has `exit`'s stream flush read a buffer that a live
worker writes without ordering, and expects the race; a variant has the
worker call `_Exit` after that flush read while the exiting thread
waits on a second stream's lock, and checks that the prefix keeps the
read and its verdict with no `exit` event.
**Each operation of the list is a point of its own in the thread's
clock**: the thread's entry is incremented before each one, as for
any access (below), so each operation has a fresh tick of at least 1. An event
`write p; syncRel k; write q` releases the write of `p` and not that
of `q`. A thread that acquires `k` and reads both races on `q` only,
which a litmus row checks (3.7).

**Steps with several events.** The C semantics has a pending-events
state (on `origin/main` since `33f6e0af`), whose event sequencing the
concurrent wrapper reuses, **but not its memory transition**: a step that makes several events (the uses on `origin/main`,
such as a `volatile` `+=` or `++`; a `volatile` atomic RMW, exchange or compare-exchange would
be one too, but stays refused, below) takes one silent step to
`State.emit evs s'`, with its whole memory effect applied, and
`Step.emitCons` then emits the events one per step. In the concurrent
machine, **other threads may step between those events**, so the
wrapper keeps the step's accesses with their events: it holds a
**pending write** for each write the step makes, applies none at the
silent step, and applies each access, with its race record and history
update, when its own event is emitted (below). **Values are produced at their own phase**: the silent step carries a
continuation, not precomputed values; each read takes its value at its
own event, and what depends on it (the arithmetic of `++v`, its
undefined behaviour, the value the write event carries) is computed
after that event. So for `++v` with `volatile int v = INT_MAX`, a peer
can call `_Exit` before the read event (no read, no `wrong`), and a run
that goes on emits the read event and then goes `wrong` at the
overflow; fixed-schedule regressions cut before the read and between
the read and the failure. **The checks run at each
event, against the memory then**: an event's own validity checks and
provenance effects (`VolAbi.ptr` for a pointer value written, the
access's liveness and permissions) are made when it is emitted, not
precomputed at the silent step, so a later event that fails them goes
`wrong` (or `envWrong`, by the origins of what made it fail) at that
event. A fixed-schedule test runs `p++` on a `volatile` pointer and has
a peer free the pointee between the read and write events, and checks
the write event's verdict. That fits a `volatile` read-modify-write of a non-atomic
object, which the target performs as two instructions, a read and a
write, each with its own event (5.2), with other threads free to run
between them. **The accesses are split with the events**: the wrapper
applies and race-checks each access when its own event is emitted,
not all at the silent step. For a `volatile` `v++` the read and its
race check come with the read's event, and the write, with its race
check and its effect on memory, with the write's event, deferred like
`Red.defer`'s store (4.1). So if one thread reads `v`, another makes
the load of `v++`, and the first then calls `_Exit` before the store,
no write is recorded and there is no race, as in the target trace,
which has two reads; a fixed-schedule regression exits between the
load and the store and checks that. **A `volatile` atomic RMW, exchange or compare-exchange
stays refused** in milestone 10, as the atomics PR refuses it (4.2) and
C2's negative test checks (5.2): its lowering is one locked
instruction, and a target step emits at most one event, so supporting
it needs a target emission rule for several events of one instruction.
That is future work, outside the PR plan. Under the interleaving rule
above, the matching source execution would emit the events with no
other thread's step between, which the rule allows.

**Who a race is charged to does not depend on which access comes
second.** Every record keeps its origin (`Origin`, 3.2). A race between
two accesses of origin `prog` goes to `wrong`; a race in which either
access has origin `env` goes to `envWrong`. **When one step races with
several records**, `wrong` takes precedence: if any of the conflicting
pairs is `prog` with `prog`, the verdict is `wrong`, since an
independent race of the program is not excused by the environment's.
**The precedence is per step**: the machine collects the violations of
every access the one indivisible step performs (a `memcpy` step's
reads of its source and writes of its destination, a list's
operations) before it chooses the verdict, and a separately scheduled
phase (a pending write, a later event) is its own step, so a prefix
that stops before it does not count it. A two-range regression has one
`memcpy` step read a source that races with a foreign write and write a
destination that races with a unit read, and expects `wrong`. **The
precedence spans every check of the access**, not only the race
check: the race check, the different-width overlap check (1.2.6) and
the lifetime check of the step are all evaluated before the verdict is
chosen, and any `prog`-with-`prog` violation among them gives
`wrong`. A test has a unit's four-byte atomic store race with a
foreign plain read of the object and also overlap an unordered
one-byte atomic read by another unit thread (the two reads do not
race with each other), and expects `wrong`.
A three-thread test has a unit and a foreign thread both read a plain
object, and a third unit thread write it unordered with both, and
expects `wrong`. The check looks at the
records of both origins, so a unit's read that races with an earlier
write the environment made on its own account is `envWrong`, as the
reverse order is. 2.6 says which environment accesses have which
origin. The interleaving is free: any thread
that can step may step. There is no fairness assumption, and **no
eventual visibility either**: 7.17.3p16 recommends that atomic stores
become visible to atomic loads within a reasonable time, but 3.4 lets
a reader that keeps executing relaxed loads read the initial entry for
ever after a writer stored `1`, even when it keeps stepping, and the
finite-prefix validation theorem (3.1) does not establish otherwise.
That is a recommendation (a "should"), so the model's executions stay
C17's. An execution in
which one thread starves is a behaviour, and the theorem quantifies over
all source behaviours, so this costs nothing.

### 3.4 Reads, writes and coherence (5.1.2.4p7, p23, p25–p31; 7.17.3p12)

A thread's `view ℓ` names the entry at or after which it must read. It
covers every store to `ℓ` that happens before the thread's current point,
and every store the thread has read or written. Positions are looked up
from identities in the current order.

- **A load** of `ℓ` by `t` may read any entry at or after `view ℓ`, and
  its new view is the entry it read. Only executed stores can be read,
  so the load never reads a store that happens after it (p23). The view
  gives write-read coherence (p31: a store that happens before the load
  is at or before the view) and read-read coherence (p27: views only
  move forwards, and travel along happens-before, 3.5).
- **A store** by `t` is inserted at a position after `view ℓ`, after
  every published entry (1.2.3), and not immediately after an entry that
  an RMW read. The last condition keeps an RMW's write right after the
  entry it read: 7.17.3p12, "atomic read-modify-write operations shall
  always read the last value (in the modification order) stored before
  the write". The new view is the new entry. This gives write-write
  coherence (p25, and p7: a store that happens before it is at or before
  the view) and read-write coherence (p29: a read that happens before it
  read an entry at or before the view). Insertion before entries that
  other threads have stored but nobody else has read is allowed, as
  x86-TSO needs (5.3).
- **An RMW** reads an entry `e` at or after `view ℓ` that no RMW has read
  yet and after which no entry is published, and inserts its write
  immediately after `e`. Its view is the new entry. The condition on
  published entries is the store rule's, applied at the only position an
  RMW may take. On x86-64 an RMW is a locked instruction that reads
  memory, so it reads the last store that has reached memory. Every
  entry after that one is still in some buffer, and so unpublished.

### 3.5 Synchronisation (5.1.2.4p10–11, p16, p18; 7.17.4p2–4)

- **Release sequences.** The snapshot that a read of entry `e`
  synchronizes with is the join of the `head` snapshots of the entries
  `h` at or before `e` such that every entry after `h`, up to and
  including `e`, was written by `h`'s writer or is an RMW (5.1.2.4p10).
  The `head` of a modification that is not a release is the writer's
  last release-fence snapshot, which is the hypothetical release
  sequence of 7.17.4p2–3. This applies to relaxed stores and to RMWs
  with relaxed or acquire order alike. The snapshot is computed from the
  current order when the read happens. **The synchronisation it gives
  is stable**, though the computed snapshot itself can change in one
  case: if A release-stores `1`, relaxed-stores `2` and acquire-loads
  its own `2`, B can still insert a relaxed store between the two,
  which removes A's release from the sequence; that loses no ordering,
  since A has its own snapshot (below). If the reader is not `e`'s writer, `e` is now published, and no store
  can be inserted before it (3.4). If the reader is `e`'s writer, the
  heads it can gain anything from are other threads': its own heads
  give it nothing it does not have. For a head `h` of another thread,
  `e` is not by `h`'s writer, so it is in `h`'s sequence only if `e` is
  an RMW, and then so is every entry between `h` and `e` that is not by
  `h`'s writer. Each RMW sits immediately after the entry it read, and
  nothing can be inserted there (3.4). **Adjacency alone is not
  enough**: an insertion further back, between `h` and a later store by
  `h`'s writer, would also end the sequence. It is excluded because
  each such RMW's read published the entry it read, when the RMW's
  thread did not write that entry, and no store can be inserted before
  a published entry (3.4); when the RMW's thread did write it, that
  entry is neither by `h`'s writer nor (unless it is an RMW, the same
  argument again) in `h`'s sequence. For example, A release-stores
  `x = 1` and relaxed-stores `x = 2`, and B's RMW reads `2` and B
  acquires from it; C's plain store cannot then be placed between `1`
  and `2`, since B's read published `2`, and a fixed-schedule test
  attempts exactly that insertion after B's acquire and checks that the
  machine refuses it. So no later insertion breaks a
  release sequence that a read has already synchronized through. In
  particular, if A release-stores `x = 1`, B does a relaxed RMW on `x`
  and then a plain relaxed store `x = 3`, and B acquire-loads its own
  `3`, then B's plain store ends A's sequence (it is neither A's nor an
  RMW), the acquire gains nothing from A, and B's later read of A's
  payload races, before and after any insertion by C between B's two
  entries. A fixed-schedule litmus row checks it (3.7).
- **Acquire.** An acquire load, or the read of an RMW whose order
  includes acquire, joins that snapshot into `t`'s clock and view
  (5.1.2.4p11). **Every other atomic read joins it into `acqPend`**:
  a relaxed load, the read of a relaxed or release-only RMW, and the read
  of a failed compare-exchange whose failure order is relaxed. An
  acquire fence joins `acqPend` into `t`'s clock and view. That is
  7.17.4p4 (a release operation synchronizes with an acquire fence
  after any atomic operation `X` that reads from its release sequence,
  RMWs included) and 7.17.4p2.
- **Release.** A release store's or release RMW's `head` is `t`'s
  snapshot at the store. A release fence sets `relFence` to `t`'s
  snapshot (7.17.4p2–3). **A fence that is both** (`acq_rel`, and
  `seq_cst`, 7.17.4.1p2) acquires first: it joins `acqPend` into `t`,
  and then sets `relFence` from the joined state, so it passes on what
  it acquired. In the fence relay where A release-stores `x`, B reads
  it relaxed, executes an `acq_rel` fence and relaxed-stores `y`, and C
  acquire-loads `y`, A's earlier payload write happens before C's read
  (7.17.4p3–4), and a litmus row checks that C reads it without a race.
- **Happens-before** is the order the clocks track: (sequenced-before
  ∪ synchronizes-with)⁺. Without consume, 5.1.2.4p16 and p18 reduce to
  that, and the order is acyclic (p18) because every edge goes forward
  in the interleaving. The race check is exact for it.

### 3.6 `seq_cst` (7.17.3p6, p9–11)

S is the interleaving order of `seq_cst` operations. The machine
executes each operation in one step, so S is total and consistent with
happens-before. `scF` is a global view, the `seq_cst` frontier:
- a `seq_cst` store or RMW to `ℓ` is inserted after `scF ℓ` (as well as
  after `t`'s view and every published entry), and sets `scF ℓ` to
  itself. This makes S consistent with the modification orders (p6),
  and gives the first two cases of p11 (a modification after a fence in
  S is later in the modification order than the stores sequenced before
  the fence; a modification sequenced after a fence is later than the
  `seq_cst` modifications before the fence in S);
- a `seq_cst` load, and a `seq_cst` RMW's read, read at or after
  `max (view ℓ) (scF ℓ)`: the last `seq_cst` modification preceding in
  S, or later (p6; strengthening 1.2.4);
- a `seq_cst` fence joins `t`'s view into `scF`, then `scF` into `t`'s
  view. This gives p9 (a read after a fence reads the last `seq_cst`
  modification before the fence in S, or later), p10 (a read in S after
  a fence reads the stores sequenced before the fence, or later), and
  the third case of p11 (fence to fence). It also gives strengthening
  1.2.5. A `seq_cst` fence is also an acquire and a release fence
  (7.17.4.1p2).

### 3.7 What the machine forbids and allows, in litmus terms

These are the expectations the validation tests check (section 8). Each
one follows from the rules above and the paragraphs cited.

| Shape | Orders | Machine | Reason |
|---|---|---|---|
| message passing | release store / acquire load | forbidden to read stale data | 5.1.2.4p11, p20 |
| message passing | relaxed | the payload read reaches `wrong` (a race), whatever value it would read | 5.1.2.4p35 |
| message passing | release / acquire | the payload read does not reach `wrong` | 5.1.2.4p11, p35 |
| store buffering (SB) | release / acquire | `r1 == r2 == 0` allowed | no rule forbids it |
| SB | `seq_cst` | `r1 == r2 == 0` forbidden | 7.17.3p6 |
| SB | relaxed, with `seq_cst` fences | forbidden | strengthening 1.2.5 |
| load buffering (LB) | relaxed | `r1 == r2 == 1` forbidden | strengthening 1.2.2 |
| out-of-thin-air (7.17.3p15) | relaxed | forbidden | strengthening 1.2.2 |
| coherence (CoRR, CoWW, CoRW, CoWR) | relaxed | forbidden | 5.1.2.4p25–p31 |
| IRIW | acquire | allowed | no rule forbids it |
| IRIW | `seq_cst` | forbidden | 7.17.3p6 |
| dependent IRIW with a fifth thread storing `a + b` (1.2.2) | relaxed or acquire | `a + b == 2` allowed by the machine (source witness: both readers see `(1, 0)`); forbidden by the bounded TSO enumeration; the hardware run cross-checks | the acyclicity reading of 7.17.3p13 (D15) |
| two RMWs reading one store | any | forbidden | 7.17.3p12 |
| A's payload and release store of `x`; B's relaxed RMW of `x`, relaxed store `x = 3`, acquire load of its own `3`; in one variant C's store is inserted between B's two entries at this point; then B's payload read | release, relaxed RMW, relaxed, acquire | B's payload read races in both variants | 5.1.2.4p10, 3.5 |
| middle insertion, by a fixed schedule: A stores `x = 1` (buffered) and loads 1 from it; B exchanges `x` with 2 and reads 0; A's store drains; a final load reads 1, and so does a `memcpy` of `x` after joining both | relaxed store, `seq_cst` exchange | the source matches this schedule, step by step: B's exchange read the initial entry, so its write goes immediately after it, before A's unpublished store, and A's `1` is last (5.3) | 3.4, 5.3 |
| release sequence through another thread's RMW | release / relaxed RMW / acquire | synchronizes | 5.1.2.4p10 |
| release sequence through another thread's plain store | release / relaxed / acquire | does not synchronize | 5.1.2.4p10 |
| a store inserted into a release sequence after an acquire read through it | release, relaxed store; acquire; third thread's store | the insertion is not possible | 1.2.3, 3.5 |
| fence-to-fence | release fence, relaxed store, relaxed load, acquire fence | synchronizes | 7.17.4p2 |
| release store, release-only RMW reading it, acquire fence | release; `fetch_add` release; acquire fence | synchronizes | 7.17.4p4 |
| two producers each write a payload and release-store their own flag `1`; a consumer relaxed-loads both flags, and, only if both read `1`, runs one acquire fence and reads both payloads | release, release; relaxed, relaxed; acquire fence | in every execution where both loads read `1`, both payload reads are race-free (`acqPend` joins both snapshots) | 7.17.4p4 |
| two atomic writers, one non-atomic reader synchronized with one writer | relaxed, relaxed + release flag, acquire | race with the other writer | 5.1.2.4p35 |
| A's ordinary write of `x`, then A's relaxed GNU atomic store to `x`; B's relaxed GNU atomic load of `x`, unsynchronised | plain, relaxed, relaxed | B races with A's earlier ordinary write, though A's latest access is atomic (the records are kept per kind) | 5.1.2.4p35, 3.2 |
| free, then reallocation of the region on another thread | `free`, `malloc` | a separate live payload object, written before `free` and outside the freed region, is read after the reallocation on the other thread without a race (a read of the new block alone shares no race record with the old one, so it could not detect a missing edge) | 7.22.3p2 |
| first atomic load of a statically initialised `_Atomic int` | any | reads the initial value | 3.2 |
| an automatic `_Atomic int` initialised by its declaration (non-atomic, 7.17.2.1), its address passed to another thread with no other edge, a release store, and an acquire load there that reads it | declaration initialiser, release, acquire | no race on the atomic object | 5.1.2.4p11, p35; 3.3 |
| `ready = (data = 1)` against an acquiring reader of `ready` that reads `data` | `seq_cst` operator | race-free (C17: a race) | strengthening 1.2.8 |
| `(data = 1) + (ready = 1)` against the same reader | `seq_cst` operator | race | 1.2.8: `ready` may be stored first |
| `(data = 1, ready = 1)` against the same reader | `seq_cst` operator | race-free | 6.5.17p2 |
| plain payload, `mtx_lock` of a private mutex, relaxed flag store; another thread acquire-loads the flag and reads the payload | relaxed, acquire | race on the payload | 7.17.4p2–3: a library barrier is not a fence (2.2) |
| a plain predicate written without the mutex, then `cnd_signal` | `cnd_wait` | race on the predicate | 7.26.3.6, 2.2 |
| a `realloc` that moves, then the old region allocated on another thread | `realloc`, `malloc` | a separate live payload, written before `realloc`, is read after the allocation on the other thread without a race | 7.22.3p2, 7.22.3.5p2 |
| a write by the environment on its own account, then an unsynchronised read by a unit | env, plain | `envWrong` in both orders | 2.6, 3.3 |
| fence relay: A's payload and release store of `x`; B's relaxed load of `x`, `acq_rel` fence, relaxed store of `y`; C's acquire load of `y` | release, relaxed, `acq_rel` fence, acquire | C reads the payload without a race | 7.17.4p3–4, 3.5 |
| relay: A's payload and release store, B's `acq_rel` RMW then relaxed store, C's acquire of B's store | release, `acq_rel`, relaxed, acquire | C reads the payload without a race | 5.1.2.4p10–11, 3.3 |
| release-only relay with two payloads: A writes payload `a` and release-stores `x`; B writes payload `b` and performs a **release** RMW of `x` that reads A's store; C acquires B's result and reads `a` and `b` | release, release RMW, acquire | C reads both payloads without a race: it needs both heads, A's and B's, which keeping B's head alone would fail (B imported nothing from A) | 5.1.2.4p10–11 |
| fence-headed sequence through another thread's RMW: A's payload, release fence, relaxed store of `x`; B's relaxed RMW of `x`; C's acquire load reads B's result | release fence, relaxed, relaxed RMW, acquire | C reads the payload without a race; with B's RMW replaced by a relaxed store, the read races | 7.17.4p3, 5.1.2.4p10 |
| compare-exchange that fails by reading a producer's release store, then a payload read | failure order acquire / relaxed | acquire: no race, `expected` updated to the store's value; relaxed: race | 7.17.7.4p3, 5.1.2.4p11 |
| one event `write p; syncRel k; write q`, another thread acquires `k` and reads `p` and `q` | channel | race on `q` only | 3.3 |
| a freed region, a subrange of it allocated at another base on another thread | `free`, `malloc` | a separate live payload, written before `free`, is read after the allocation on the other thread without a race | 7.22.3p2, 2.2 |
| a runtime-order load (the frontend's `__atomic_load(4, p, &tmp, o)`) and a constant-order inline release store on one `_Atomic int`, from frontend-generated ASTs | generic helper, release / acquire | one modification order; message passing synchronizes; `tmp` holds the value read, written by an ordinary access | 1.2.9 |
| another thread's write to a thread's automatic object, not ordered before the function returns | plain | `wrong` as a **lifetime violation** with the end of the lifetime, and no data-race verdict for that pair (3.1, 6.2) | 1.2.10 |

## 4. How the sequential atomics and TLS PRs fit

The milestone-9 slices give atomics and TLS their sequential meaning
first (PLAN.md, milestone 9: "atomics under the sequential semantics").
The concurrent machine reuses their rules unchanged, with two
exceptions: R14 reorders the compare-exchange's loads (4.2), and C3
changes what `Red.compoundRead` returns (4.1). For that, they must
have the shape below. **Both have since merged**: the sequential
atomics as #165 (`e53fc60b7`) and TLS as #156 (`0f69aad87`), so 4.2
and 4.3 were written against those branches and now refer to the
merged definitions on `origin/main` (where a merged definition differs
from what they describe, the requirement applies to the merged one), and their
requirements (R1 to R14) are follow-ups on those definitions, queued
with the coordinator and taken up by the PRs of section 9 that need
them.

### 4.1 Atomic accesses are labelled; ordinary accesses are journalled

The concurrent machine has to know which accesses a sequential step
made: which bytes, read or written, atomic or not, and with which order.

**Atomic accesses** come with their label. The sequential atomics PR
(slug `atomics`, `VerifiedCCSpec/C/Atomic.lean`) gives every atomic
operation and fence one step of a labelled relation,
`AtomicStep X r m acc r' m'`, which `Step.atomic` (a silent step) and
`Step.atomicUB` consume (`Step.atomicUB` without a label today; R12
below). The label `acc : AtomicAcc` is one of:
- `access o blk off size read written`: one indivisible access to the
  location `(blk, off, size)` with order `o`, with the value read
  (`some v` for a load, an RMW, an exchange and either outcome of a
  compare-exchange) and the value written (`some v` for a store, an RMW,
  an exchange and a successful compare-exchange);
- `casOk o blk off size old new eblk eoff expected`: a successful
  compare-exchange: the atomic RMW of `(blk, off, size)` with the
  success order `o`, reading `old` and writing `new`, and the ordinary
  read of `*expected` at `(eblk, eoff)`, which read `expected`;
- `casFail o blk off size v eblk eoff expected`: a failed
  compare-exchange, in one sequential step: the atomic read of
  `(blk, off, size)` with failure order `o`, which found `v`, the
  ordinary read of `*expected`, which read `expected`, and the
  ordinary write of `v` back to `*expected` (7.17.7.4p3).

  The sequential rules (`origin/sem-atomics` at `ddb75648`) make the
  atomic read first and the `*expected` read after it, on both paths,
  and their docstrings note that with one thread the order of the two
  reads is not observable and C17 does not fix it. **The concurrent
  machine fixes its own order, as a concurrency-layer rule** (below):
  on the inline and exact-width paths the `*expected` read comes first,
  checked with the pre-step clock, as GCC's `mov` of `*expected` comes
  before the `lock cmpxchg`; on the `libatomic` lock path the atomic
  read comes first (5.4). A failure acquire therefore orders the
  write-back, and on the lock path the `*expected` read, but on the
  other paths not the earlier read of `*expected`. **The phases reuse the sequential subrules, not the whole
  `AtomicStep`**, because the `*expected` read must be able to run
  where no `AtomicStep` exists: with a readable `expected` and a null
  atomic operand, a peer can call `_Exit` after the `mov` and before
  the `lock cmpxchg`. The expected-read phase is `AtomicStep`'s
  `*expected` premise alone (`Mem.Load (casChunk c) al'` at `pe`), with
  its own undefined behaviour (below); the comparison phase is the
  atomic premises (`Mem.ACas` or `Mem.ACasFail`) on the **current**
  shared memory at the comparison (the view memory for the entry it
  chooses), not on a snapshot the first phase left: it carries forward
  from the first phase only the saved operand bytes and that phase's
  committed effects (its journal record and race check), so a peer's
  free of the atomic operand's allocation between the phases is seen,
  with its lifetime verdict (3.3, R12), at the comparison; a
  fixed-schedule test frees that allocation between the phases and
  expects the lifetime verdict there. **The comparison is
  `AtomicSame`**, with its checks and its effects (the placement
  constraint it records for live pointers), exactly as the sequential
  rule makes it, **with one exception the sequential rule cannot
  meet**: when the saved operand is a pointer whose pointee was live at
  the expected-read phase and has died before the comparison (only
  another thread can do that), `AtomicSame`'s pointer case
  (`Mem.PtrEq`) has no answer, and the comparison is by representation
  (the address bits), as `lock cmpxchg` compares the bits already
  loaded (7.17.7.4p3 and its NOTE, `memcmp`), adding no placement
  constraint. So every single-thread execution composes to
  `AtomicStep`, R14's reordering included, and the exception only adds
  outcomes where the sequential rule has none. A single-thread test
  stores a heap pointer in the atomic slot, frees its pointee, and
  compares the slot with a null `expected`, and checks that the phased
  verdict is the sequential one; a fixed-schedule test has a null
  atomic slot and a non-null saved `expected` whose pointee a peer
  frees between the phases, and the compare-exchange fails, does not
  go `wrong`, and writes back null; with
  the atomic operand's access failures (`AtomicUB.access`, R12) checked
  only there; the write-back phase is as below. **The sequential rules
  are reordered to match** (R14): `AtomicStep.casOk` and
  `AtomicStep.casFail` make the `*expected` load first, as their
  docstrings allow, since the order of the two reads is not observable
  with one thread and C17 does not fix it. The load order matters
  beyond the bytes (`Mem.Load` can assign fresh ambiguity identifiers
  to decoded pointers in load order, `Mem.Decode.ptrInts`, so swapping
  the loads would rename them), and with the reordering the phases
  compose to `AtomicStep`'s memory transition exactly, so no commuting
  lemma is needed. A fixed-schedule test has a readable `expected` and
  a null atomic operand, lets a peer call `_Exit` after the first
  phase, and checks that the source has the `*expected` read and no
  `wrong`; the same program run to the comparison goes `wrong` there;
- `fence o`;
- `signalFence o`.

The concurrent machine refines `Step.atomic` by reading the label.
- **A compare-exchange is phased by the machine, and its first phase
  does not depend on the outcome.** The phases are its target
  instructions: the read of `*expected` (the `mov`), the comparison (the
  `lock cmpxchg`) and, on failure, **the write-back, a pending phase**.
  (1) **The expected-read phase**, common to `casOk` and `casFail`: the
  ordinary read of `*expected`, race-checked with `t`'s clock before the
  step, whose bytes the machine saves as the operand. Its undefined
  behaviour is checked here, before any atomic access: the access
  failures of `*expected`, and `AtomicUBSome.volExpected` (origin/main,
  `VerifiedCCSpec/C/Atomic.lean`), a `*expected` that touches an object
  defined `volatile` through the non-volatile `C *` lvalue (6.7.3p7,
  7.17.7.4p1), which needs no history entry (R12). (2) **The comparison
  phase** selects the history entry (3.4) and compares it with the
  saved operand, which decides the outcome: on success it is the atomic
  RMW, with its acquire, if any, joined before its head is taken (3.3),
  and the operation ends; on failure it is the atomic read, a load from
  the history with the failure order, whose acquire, if any, joins as
  for a load, and **it saves the entry's bytes** for (3). (3) On failure,
  **the write-back phase**: the ordinary write of `*expected`,
  race-checked with the joined clock and recorded as a non-atomic write
  (origin `prog`), with no modification order and no synchronisation
  effect. Each phase is checked and recorded in the concurrency layer's
  order, not the sequential rule's (above).
  So a peer can write `*expected` and call `_Exit` after the `mov` and
  before the `lock cmpxchg`, leaving a prefix with the racing ordinary
  read and no comparison, which the source matches with the first
  phase alone; a fixed-schedule test runs that schedule and expects the
  read's race and no atomic access. **The pending write is built from
  the comparison**, not from `Mem.CasWriteBack`: the failed comparison
  gives the destination (`expected`) and the bytes (the entry read), so
  the wrapper has them even when `*expected` is read-only and
  `AtomicStep.casFail`'s `Mem.CasWriteBack` premise fails. **The pending
  phase writes the saved bytes**, not `Mem.CasWriteBack`, which rereads
  the object from the memory it is given: by then a peer may have
  stored to the object, and 7.17.7.4p3 copies the value the comparison
  read. The phase **resolves the saved destination again** against the
  current memory, requires it live and writable (the premise of
  `Mem.CasWriteBack` checks only `isWritable`, which is not enough once
  the phases are apart), and writes the saved bytes there; when the
  destination is not writable it goes to `wrong`
  (`AtomicUBSome.casFailBack`'s case, R12) only then. A peer's free of
  `expected` between the comparison and the write-back conflicts with
  the first phase's read of `*expected`, which no edge can order before
  the free while the call is inside its phases, so the free's step has
  already gone `wrong` or `envWrong` by both origins (1.2.10); the
  revalidation is the fail-closed check that no store reaches a dead
  block or a reused address, and a test frees `expected` between the
  phases and checks that no write-back store is applied. **The
  write-back is an ordinary write in every respect**, so it goes
  through 3.2's ordinary-write rule: when `*expected` overlaps an atomic
  history (with `_Atomic int a` and `int b` overlapping in a union,
  `&u.b` passed as `expected` for a compare-exchange on `u.a`), it
  updates that history as any ordinary write of `b` does (1.2.11's
  extension: a store to `a`, latest in its order), even for a spurious
  weak failure that writes back the same bits; a test makes that weak
  compare-exchange fail spuriously and checks the history update. A
  fixed-schedule regression has the failed comparison read `x == 1`, a
  peer store 2 to `x` atomically before the write-back, and checks that
  `*expected` receives 1. On the target the write-back is a separate `mov` after the
  `lock cmpxchg`, and a peer can read a shared `expected` and call
  `_Exit` between the two, so the target prefix has the failure read
  and no write. The pending phase lets the source match that prefix. A
  fixed-schedule regression has the peer read `expected` and call
  `_Exit` after the failed `lock cmpxchg` and before the write-back,
  and checks that the source execution has no write of `expected` and
  no race. Other interleavings commute as before: an access by another
  thread in between either touches other memory or conflicts with the
  write-back, and is then a race in either order.
- An `access` with `read = some v` is a load from the history: the
  machine plugs the chosen entry's bytes into the view memory (3.3, R3),
  and `v` is what `AtomicStep` decoded from them.
- An access with `written = some w` is a store into the history at a
  position chosen by 3.4. It is an RMW when `read` is `some` too.
- The location in the label is the history's key (`Loc`).
- `fence o` and `signalFence o` are the fence rules of 3.5–3.6; the
  signal fence does nothing.

So the concurrent machine's atomic rules are one rule per label shape,
over `Step.atomic` taken unchanged **for every operation but
compare-exchange**; a compare-exchange is phased (above), its phases
reusing `AtomicStep`'s subrules, including where no whole `AtomicStep`
exists (a readable `expected` and a null atomic operand). This replaces requirements R1
and R4 of the first draft, and makes milestone 10 simpler: no atomic
access has to be found in a journal. The history stores the entry's
bytes (`List AByte`, with pointer fragments). A label's value is the
`Val` that `AtomicStep` encoded or decoded at the access's chunk, so the
two agree by `Mem.encode`/`Mem.Decode`. PR C4a proves that agreement
once, as a lemma about `AtomicStep`.

**Ordinary accesses** (non-atomic loads and stores, initialisation)
still leave no label, and reads leave no trace in the memory. So they
cannot be recovered by comparing memories. The proposal for them is an
**access journal in `Mem`**: a field `journal : List MemAccess` that
every operation reading or writing a block's contents appends to (block,
offset, size, read or write). That is `Mem.Load`, `Mem.Store` and
`Mem.Initialise`, and also the rules that read and write bytes directly:
`Red.memcpy` uses `Mem.getBytes` and `Mem.setBytes` on blocks
(`VerifiedCCSpec/C/Expr.lean`), and does not go through the scalar
operations, and the aggregate operations `Mem.LoadAgg`, `Mem.StoreAgg`
and `Mem.InitAgg` (`VerifiedCCSpec/C/Mem.lean`) access bytes directly
too, so they journal their whole ranges. PR C3 therefore routes every direct use of a block's
contents in `Expr.lean` and `Step.lean` through two journalled
operations, `Mem.ReadBytes` and `Mem.WriteBytes`, or journals the range
in the rule. A check in its tests lists the uses of `Block.contents`,
`getBytes` and `setBytes` everywhere, `Mem.lean` included, and fails on
one outside the journalled operations, except the listed bookkeeping
reads that are not accesses of the program: the pointer scan of
`Mem.Reachable` that `Mem.ExposeClosure` runs at an external call
reads no object on the program's behalf, so it is exempt and not
journalled. So is `Mem.CasWriteBack`'s extraction of the bytes of a
failed compare-exchange's read (`VerifiedCCSpec/C/Atomic.lean`): the
read is the atomic one already recorded, and only the ordinary write of
those bytes to `*expected` is a new access. A test has a relaxed
compare-exchange fail against a peer's atomic store with a private
`expected`, and expects no race. A test has one thread pass `&shared` to a no-op external
function while another writes a pointer member of `shared` with no
ordering, and expects no race. A litmus test copies a shared
structure as a whole (`dst = shared`) while a peer writes one member
with no ordering, and expects the race. A regression test journals both ranges of a `memcpy` that leaves
memory unchanged (copying an object onto an equal one), whose read would
otherwise leave no trace. **A read that fails in decoding is journalled**: C3 records a load's
resolved span before it decodes the bytes, so a load with no
successful `Mem.Load.mk` (a `_Bool` byte `2`, which `Mem.Decode.bool`
rejects) still leaves its read. Tests have foreign code write byte `2`
to a shared `_Bool` on its own account and a unit read it with no
ordering, and expect `envWrong`; and the same write ordered before the
read, and expect the program's `wrong`. **A `volatile` load goes
through `Step.volUB`**, which returns `wrong` with no output memory, so
C3 carries the resolved span through that rule as well. The same two
regressions run with a `volatile _Bool` load. **The undefined-behaviour rules keep the
accesses made before the failure**: `Step.exprUB` and
`Step.exprUBSome` go to `wrong` with no output memory, so C3 gives them
the journal of the accesses the expression made before it failed, and
the concurrent step race-checks those first, as R12 does for atomics
(4.2). So if foreign code writes `INT_MAX` to a shared `int g` with no
ordering and a unit then evaluates `g += 1`, the read of `g` races with
the environment's write and the verdict is `envWrong`, not the
overflow's `wrong`; a test runs that schedule. **`Step.volRMWUB` is
covered too**: it derives the `volatile` compound's read separately
(`VolRMWReadEvs`), emits the read's event and discards the memory, so
C3 gives it the journal of that read, and the concurrent step
race-checks it before the `wrong`. A test runs the same schedule on a
shared `volatile int g` and expects `envWrong`. The sequential semantics ignores the journal,
and its rules do not change, with one exception. `Red.compoundRead`
requires the early read to leave the memory as it is (`m₁ = m`), and a
journalled `Mem.Load` changes the journal. It also returns `m`, not
`m₁`, so the read's entry would be lost. C3 states the premise without
the journal, comparing the memories with their journals cleared, and
makes the rule return `m₁`, which differs from `m` only by that
entry, marked held. A C3 test checks the journal immediately after a
`compoundRead` step. A test in C3 lists every rule that compares `Mem` values for
equality and fails on one that does not do so. The concurrent step
clears the journal before the step and reads it after. **Held reads
are tentative until the compound commits them.** A compound
assignment's early read (`compoundRead`) is given up by
`compoundDrop` when a call in its right operand becomes ready, and
then made again after the call (6.5.16.2p3, 6.5.2.2p10). C17 has no
read at the early point in that case, so the journal marks the
early read as **held**. The concurrent wrapper records it at once in
the race records, with the thread's clock at the read, but as
tentative, **in a slot of its own**, beside the thread's latest
committed read of the byte and not in place of it. Otherwise a held
read that replaces an earlier committed read and is then dropped would
drop that read's conflicts too. A conflict that the held read takes part in, whether
against an earlier write or a later one, is noted against it and is
not yet a verdict. Each note keeps the conflicting access's origin.
**A held read becomes irrevocable as soon as it can no longer be
dropped.** If its right operand has no call left to make, no
`compoundDrop` can follow, so the read is committed at once and its
notes become verdicts at that step. **The step that makes that so is a
commit point**, whatever it is: in `g += c ? f() : y * 2`, the step
that resolves the conditional to the call-free branch commits the
read, not the later `compoundHeld`. A read whose operand still has a
call stays tentative. If the process ends before that call becomes
ready, the read is discarded, because in C17 it is sequenced after a
call that was never made. A fixed-schedule regression has thread A
take the early read of `g += y * 2`, and thread B write `g` without
ordering and then call `_Exit` before A's compound store, and expects
the race. **The replayed load is not a second read.** `Red.compoundHeld` runs
the ordinary compound rule on memory patched with the held bytes, so
a journalled `Mem.Load` would record a read at the compound step. The
wrapper keeps the original record from `compoundRead`, with its tick,
and filters out that replayed load. A test checks that a retained
early read gives exactly one read record followed by one store.
Otherwise, the read is committed at the first commit point (the branch
resolution above, or `compoundHeld` if none comes earlier), and each noted conflict then gets
3.3's verdict for its origins: `wrong` for a race between two
accesses of origin `prog`, and `envWrong` for one in which the
environment's access takes part. A regression uses
`g += c ? f() : y * 2`, with the early read taken while the branch is
not yet chosen, so a call may still follow and the read is tentative.
A foreign worker writes `g` on its own account, and then `c` selects
the call-free branch. Committing the read gives `envWrong`, not
`wrong`; a variant has a peer call `_Exit` right after the branch is
chosen and before `compoundHeld`, and checks that the committed read
and its `envWrong` verdict are in the prefix. `compoundDrop` discards the read
and its notes. Deferred stores are likewise committed when the store
is made, not when it is deferred. `Red.defer` derives a store step and
then restores the original bytes, so the wrapper drops only the write
records of that step's journal and records the write at `pendFire`.
The step's reads stay where they happened: `g++` loads `g` for the
expression's value before the store is deferred (`Red.incDec`). A
fixed schedule has a peer read the location after `defer` and before
`pendFire`, and expects no race. A variant then runs `pendFire` with
no synchronisation after the peer's read, and expects the race at that
step. Another has a peer write `g` with no ordering after a deferred
`g++`'s load and the process exit before `pendFire`, and expects the
race with the retained read. Regressions: in `g += y * 2` the early
read is irrevocable at once, because its operand has no call. So an
unordered peer write of `g` made after the read goes `wrong` at that
write, and one made before the read goes `wrong` at the read, even
if the compound's store never executes. And
`g += join_worker()`, where the worker writes `g` and the early read
is dropped before the join, has no race. In
`g; g += join_worker(y * 2)`, the worker's unordered write still races
with the first, committed read of `g`, and the run goes `wrong` even
though the held read is dropped. **Lifetime ends are journalled too.** A block exit or a
function return can end a block's lifetime without touching its
contents, so the journal also records an entry `MemAccess.kill blk`
for every block a step frees (`Mem.free`, which the scope exits, the
return rule and `free`'s contract all go through), and the concurrent
wrapper checks it as a conflicting write on the whole block (1.2.10).
Tests cover an escaped local whose block ends at a block exit and one
whose block ends at the function's return, each with an unordered
access from another thread.

**Atomic accesses are also in the journal**, since `AtomicStep`
implements them with `Mem.Load` and `Mem.Store`. The machine does not
drop the journal of an atomic step: a compare-exchange also reads
`*expected`, an ordinary access. It **subtracts the label's access**, **by entry identity, not by
span**: the atomic access is the journal entry at the label's position
in the step's access order (R14: the `*expected` load first, then the
atomic access), and in the phased compare-exchange each phase has its
own journal, so an `expected` that aliases the atomic object exactly,
with the same `(block, offset, size)`, cannot have its ordinary read
removed in place of the atomic one. For `access o b off size read
written`, it removes that read entry if `read` is `some`, and that
write entry if `written` is `some`. A test makes `expected` alias the
object's span and asserts each journal entry's kind and phase. Every other entry is an ordinary access. PR C4a proves, by
cases on `AtomicStep`, that the journal of an atomic step is the
label's entries plus the step's ordinary accesses
(`AtomicStep.journal_split`), so the subtraction removes exactly the
atomic access. A test in C4a runs a compare-exchange whose `expected`
pointer aliases nothing else, on both paths: on success (`casOk`) the journal
yields one ordinary read of `*expected` and then one atomic RMW access; on
failure (`casFail`), one ordinary read of `*expected`, one atomic
read, and one ordinary write of `*expected`, in that order, as 4.1's
split checks them. A race case goes with it: a producer writes
`expected`'s object and then release-stores the compare-exchange's
object; an acquire compare-exchange that fails by reading that store
races on its read of `*expected` (checked before the acquire) and not
on its write-back (checked after).

**The journal is hidden from contracts.** `Contract.pre` sees
`Mem.envView`, which already erases `extDefs` so that a contract cannot
tell two memories apart by bookkeeping (`docs/C-SEMANTICS.md`, *The
environment*). PR C3 erases `journal` in `envView` too, with the lemma
`env_view_ignores_journal`. Otherwise a contract could distinguish two
byte-identical memories by a silent load. The alternative is to change `Step`'s signature to return the
accesses, which would touch every rule. Decision D6. The journal is a
change to a shared definition (`Mem`), so it has its own small PR, C3,
and needs the coordinator's approval before it starts. The non-atomic
read and store that a failed compare-exchange makes to `expected` (in
the atomics PR's `casFail` step) are journalled like any other access.

### 4.2 The sequential atomics PR (slug `atomics`), as it stands

The PR adopted these requirements as written:
- **R2.** Atomic accesses go through named operations that take the
  order. In the sequential semantics they are `Mem.Load` and
  `Mem.Store` on the object's chunk, so the sequential meaning is
  "every atomic is `seq_cst` on one thread", as the frontend's
  interpreter has it.
- **R3.** The value an atomic load returns is decoded from the object's
  bytes in the memory the step is given. So the concurrent machine can
  supply a stale entry by plugging in a view memory (3.3).
- **R5.** A weak compare-exchange may fail spuriously whatever the
  comparison gives (7.17.7.4p5). The comparison is on bytes
  (`docs/AST.md`), as C17's 7.17.7.4p3 says: it "compares the contents
  of the memory".
- **R7.** Compare-exchange on an object that is not writable is
  undefined even when it fails (1.2.7).

It met the others differently, and the concurrent machine follows its
choices:
- **R1 and R4** (one step per operation, fences their own rules): each
  atomic operation and each fence is one `AtomicStep`, not a `Red`
  constructor (4.1). A failed compare-exchange is one step with
  the label `casFail` (an earlier version had a separate `writeBack`
  step): the atomic read, the non-atomic read of `expected`, and the
  non-atomic store of `expected` after them (the concurrent machine's
  order of the two reads is its own, 4.1), as
  7.17.7.4p3 describes the update of `expected`. The concurrent machine splits the
  label into its accesses (4.1).
- **R6** (`consume`): the labels record `consume` as `acquire` (1.2.1).
  The validity checks of constant orders are the frontend's; runtime
  orders are checked by the helpers' preconditions (2.6).
- **R8** (`volatile _Atomic`): a `volatile` atomic load or store is one
  step with both effects, the atomic access and the `Event.vol`. A
  `volatile` RMW, exchange or compare-exchange is still refused. The
  source side is no longer the blocker: `origin/main` has ordered
  multi-event steps (`State.emit`, `Step.emitCons`, 3.3). What remains
  is the target: one locked instruction would have to emit several
  events (3.3, 5.2). The concurrent machine inherits that refusal.
  **A `volatile` atomic load or store takes its own concurrent rule**:
  the atomics branch (`origin/sem-atomics` at `d56b774c`) makes it
  `Step.atomicVol`, whose outer step carries `Event.vol` and not the
  `AtomicAcc` label, which is only in the nested `AtomicVolStep`
  derivation. The concurrent rule takes the label from that derivation
  and treats the access exactly as `Step.atomic`'s rule does (history
  entry, acquire or release, race records), tagged with the thread,
  with the `Event.vol` carrying the value of the chosen entry; and
  `Step.atomicVolUB` is checked against the same entry as R12 says for
  `Step.atomicUB`. A test makes a `volatile` acquire load that reads a
  release entry that is not the latest, and checks both the event's
  value and the acquire (a payload read after it does not race).

One requirement is new:
- **R12. Undefined behaviour of an atomic operation is checked against
  the history entry the operation reads.** `Step.atomicUB` has no
  `AtomicAcc` label today: it holds when some `AtomicStep` from the
  given memory is undefined (`x += 1` on an `_Atomic int` that holds
  `INT_MAX`, 6.5.16.2p3). In the concurrent machine the memory is the
  view memory, and the value an atomic read sees is chosen from the
  history (3.4), not taken from the latest bytes. **Two kinds of
  undefined behaviour are kept apart.** (i) *Access failures*, which do
  not depend on any value read: a null, dead or misaligned operand, an
  access outside its object, a store or compare-exchange on an object
  that is not writable (1.2.7), and an inline compare-exchange's
  `*expected` that touches an object defined `volatile`
  (`AtomicUBSome.volExpected`), checked at its expected-read phase
  (4.1), not at the comparison or the write-back. These need no history entry; the label
  names only the operation and its address (`AtomicUB.access o a n`),
  and the concurrent rule checks them against the view memory's blocks
  and permissions, as the sequential rule does today. **A dead operand
is still race-checked against its lifetime end**, for an atomic access
here and equally for an ordinary or `volatile` one (4.1: when
`Mem.Resolve` fails on a pointer to a dead block, C3 journals the span
the pointer would have named, from its block, offset and the access's
size, and the concurrent step checks it before the `wrong`): an operand that
identifies a block whose lifetime has ended is checked, as an access of
its range, against the block's lifetime-end record (1.2.10) before the
failure. If the end has origin `env` and is unordered with the access,
the verdict is `envWrong`, as when the access comes first (3.3: the
attribution does not depend on the order). If the end happens before
the access, or has origin `prog`, it is the program's use after the
lifetime (`wrong`). Tests: foreign code frees its own allocation and a
unit then makes an unordered atomic load through a retained pointer
(`envWrong`), and the same with the free ordered before the load
(`wrong`); fixed-schedule variants make a plain and a `volatile` load
instead, the free coming after the pointer is evaluated and before the
load. **The accesses
  that precede the failure are still made and race-checked first**, in
  4.1's order: an inline compare-exchange reads `*expected` before its
  `lock cmpxchg`, so if a foreign thread wrote `*expected` with no
  ordering and the atomic operand is read-only, the verdict is
  `envWrong`, not `wrong`. A regression checks that case. (ii)
  *Value-dependent* undefined behaviour: an overflow in the update of
  an RMW, entry bytes that do not decode at the access's type (an
  invalid representation), and **a compare-exchange's write-back to
  `*expected` when that object is not writable**, checked **in the
  write-back's pending phase** (4.1), when the write is attempted, not
  at the comparison: a peer that calls `_Exit` between the comparison
  and the write leaves the prefix defined, for the GNU form, whose
  `expected` need be writable only if it is written; tests run both
  schedules, an exit before the write (defined) and an attempted write
  (`wrong`). Such an `expected` points, through a cast, to an object
  defined `const`. The write
  happens only on a mismatch or a spurious weak failure, so for a
  strong compare-exchange it is undefined only for the entries that
  mismatch, while a weak one may also take the undefined write-back on
  a matching entry, as the sequential `AtomicUBSome.casFailBack`
  already treats it (with `weak = true`). A strong match with the same
  operands is defined. Regressions: a strong compare-exchange whose
  entry matches, with a read-only `*expected`, is defined; the weak
  form on the same entry may go `wrong` (the spurious failure). The label carries the location, the order
  and the **entry's bytes**, not a decoded value (`AtomicUB.value o
  loc bs`), so a decode failure is expressible. The concurrent rule
  chooses the location and an eligible history entry first, plugs the
  entry's bytes into the view memory as for a load (R3), **race-checks
  the accesses that precede the failure first**, in the order 4.1 gives
  them (on the inline compare-exchange path the ordinary read of
  `*expected`, then the atomic read), each by its footprint and origin
  (a race with an environment write is `envWrong`, 3.3), and only then
  goes to `wrong` when the operation is undefined for that entry. A
  test has a foreign thread write `INT_MAX` non-atomically to a shared
  `_Atomic int` and a unit then run `x += 1` with no ordering, and
  expects `envWrong`, not `wrong`. Another has a foreign thread write
  `expected` on its own account with no ordering while a unit's
  compare-exchange selects an entry that makes the comparison
  undefined, and expects `envWrong`. Since
  undefined behaviour of one execution is enough (4p2), the source goes
  `wrong` if any eligible entry makes the operation undefined.
  Regressions: an atomic load through a dangling pointer goes `wrong`
  with no entry chosen; an inline strong compare-exchange whose
  `expected` points to a `const`-defined object is defined when the
  only eligible entry matches, and goes `wrong` when an eligible entry
  mismatches (each with the eligible entries fixed by the schedule,
  the inline counterpart of the helper tests); `x` starts at `INT_MAX`, another thread stores
  0 with a relaxed store, and `x += 1` may still read `INT_MAX`, so
  the source goes `wrong` even though the operation is defined against
  the latest bytes; and the same program after the incrementing thread
  has acquired the store of 0, where `INT_MAX` is no longer eligible,
  does not go `wrong`. A third regression checks **RMW eligibility,
  not load eligibility**: a third thread reads the 0 with a relaxed
  load, which publishes it without advancing the incrementing thread's
  view; the control, a separate run from the same pre-state, is a
  relaxed atomic load of that thread, which may still read `INT_MAX`
  (an ordinary load would race with the unordered atomic store and
  read memory, not an older entry, 3.2), while the RMW cannot be
  inserted before the published 0 (3.4), so it reads 0 or later and
  `x += 1` must not go `wrong`. This goes to the coordinator for the `atomics`
  PR.
- **R13. `_Atomic` aggregates reach the helper contracts.** On the
  `atomics` branch the sequential layer refuses atomic objects that
  are not scalars (`atomicScalarOk`), so `objSize` cannot size their
  storage, and a 16- or 24-byte `_Atomic struct` never reaches a
  `libatomic` call. GCC's public `atomic_flag` is an atomic structure
  too. So object layout and intake for `_Atomic` structures and unions
  (sized as their non-atomic type, at least as aligned) are a
  prerequisite of the aggregate tests of 8 and of the `atomic_flag`
  tests through the public macros. Until R13 lands, the helper
  contracts are tested on ordinary storage through the GNU builtins,
  in their source form: `__atomic_load(&s, &out, order)` with `s` and
  `out` of a non-atomic 24-byte structure type (the frontend's
  `atomicBuiltin` takes three arguments and derives the width from the
  pointee type), and a test asserts that the frontend emits the
  four-argument helper call `__atomic_load(24, …)`; contract-level
  tests construct that call directly. **Lock-free aggregates are
  inline, not helper calls.** For an `_Atomic struct` or `union` of
  size 1, 2, 4 or 8 that GCC makes lock-free (a two-`short` structure,
  aligned to 4, say), the frontend emits the inline `atomicLoad` and
  `atomicStore` nodes, as GCC does (`movl s, %eax` for the load and
  `xchgl` for a `seq_cst` store, GCC 11.5.0 `-O2`, observed), but the
  sequential atomic rules take their chunk through the scalar
  `accessOf`, so those nodes would not step. R13 therefore also covers
  them: the inline atomic rules take the chunk from the object's size
  when its type is such an aggregate (an access of that many bytes,
  copied as abstract bytes, as `Red.memcpy` copies), so they step as
  the integer access of the same width would, and the lowering is the
  integer one of that width. **Until R13 lands, `Intake` refuses** an
  inline atomic operation on an aggregate type, so no such program is
  in the fragment (recorded in 1.4, *Known restrictions*). Tests: through the driver, a four-byte `_Atomic`
  two-`short` structure loaded and stored by `atomic_load` and
  `atomic_store` is refused before R13 and, after it, steps and
  compiles to `movl` and `xchgl`. This goes to the
  coordinator for the `atomics` PR.
- **R14. The sequential compare-exchange reads `*expected` first.**
  `AtomicStep.casOk` and `AtomicStep.casFail` make the ordinary load of
  `*expected` before the atomic access, so that the concurrent phases
  of 4.1 compose to their memory transition, fresh ambiguity
  identifiers included. Their single-thread results are unchanged up to
  that order, which C17 does not fix. This goes to the coordinator for a
  follow-up to the `atomics` PR. **Ruled** (coordinator, 2026-12-17):
  the sequential order changes, and no commuting lemma is added. C17
  7.17.7.4 leaves the order open, and under decision 43 GCC 11 settles
  it: it loads `*expected` into `rax` before `lock cmpxchg`, so the new
  order is GCC's. Definedness does not narrow (decision 72): with one
  thread the order is not observable, an invalid operand makes the step
  `wrong` in either order, and the cross-check precedence (3.3) decides
  which `wrong` comes first. A test runs a single-threaded
  `atomic_compare_exchange_strong` with an invalid `*expected` and a
  valid object, and checks that it is `wrong` under both the old and the
  new order. The same follow-up updates `docs/C-SEMANTICS.md`'s
  access-order entry for the compare-exchange labels (*Atomics*, the
  `casFail` and `casOk` orders), which now reads atomic first.

### 4.3 The TLS PR (slug `tls`), as it stands

The PR adopted these requirements as written:
- **T2.** TLS blocks are allocated by a function that the concurrent
  machine can call again at `spawn`. They are initialised from the
  symbol's initialiser image as static objects are (the frontend: "a
  thread-local object's initialiser gives the initial value in every
  thread").
- **T3.** TLS blocks are not pinned to link-time addresses
  (`Main.pins`); their addresses are revealed lazily.
- **T4.** Cross-thread indirect access is ordinary access while the
  block lives (2.3), so that the sequential PR doesn't refuse what the
  concurrent one needs.

**T1** (names resolve through a per-thread instance map) is half done.
The PR defines the map, `TlsMap`, and name resolution through it,
`Linked.resolveIn`. It also defines the initial thread's map,
`Linked.mainTls`, with `resolveIn_main : resolveIn mainTls = resolve`.
But `Red.globalVar` still resolves names with `L.resolve`. That is
correct while there is one thread, and the lemma says so. Milestone 10
takes the remaining step itself, in PR C4a's first commit (section 9),
which is a trusted change:
1. add the thread's map to `Act` (a field `tls : TlsMap`, set from the
   caller's activation on every internal call and from the thread's map
   on every `callIn`);
2. change the premise of `Red.globalVar` from `L.resolve` to
   `L.resolveIn a.tls`;
3. start the initial thread with `Linked.mainTls`. Then, by
   `resolveIn_main`, the sequential semantics is unchanged: a
   regression test checks that every existing `SemTests` example still
   holds;
4. give each spawned thread the map its `spawn` allocated (2.3).

### 4.4 A requirement on the bit-field slice

- **R9.** For race detection, the footprint of a bit-field access is the
  bytes holding its run of adjacent non-zero-width bit-fields (3.14).
  **C3 records it from the struct layout, not from the access.** On
  `origin/main`, `Mem.BFRead` and `Mem.BFWrite`
  (`VerifiedCCSpec/C/BitField.lean`) touch only `bfBytes`, the bytes
  covering the field's own bits (`bfCoverOff`, `bfCoverLen`), not its
  whole storage unit, so journalling those would miss a race between
  adjacent fields in different bytes of one run, which are one memory
  location. C3 must widen only the race footprint, to the run, and must
  not reintroduce storage-unit accesses, which could cover an adjacent
  ordinary member that is a separate memory location. C3 adds a layout function giving, for a bit-field
  member, the bytes of its run (the maximal sequence of adjacent
  non-zero-width bit-field members, ended by a zero-width bit-field or
  a member that is not a bit-field): **the union of its fields' byte
  spans** (`bfBytes`), not the contiguous range from the first to the
  last, which can include padding bytes that no field occupies (`struct
  { unsigned a : 1; unsigned b : 32; }` puts `a` in byte 0 and `b` in
  bytes 4 to 7). The bit-field rules journal those bytes (as a read for a read, and as a read and a write for a
  store, which reads the unit first). A regression has two threads
  write `a` and `b` of `struct { unsigned a : 30; unsigned b : 30; }`,
  which the profile places in different 4-byte storage units, and
  expects the race. A padding-only regression reads `a` of `struct {
  unsigned a : 1; unsigned b : 32; }` while another thread writes byte
  2 through an `unsigned char *`, and expects no race.
  It does not include the whole declared storage unit when that unit
  also covers other memory locations (3.14's example). The compiler must
  not widen a bit-field store over another memory location
  (5.1.2.4 NOTE 19, p37). Section 7.3 lists this obligation.

### 4.5 Requirements on the frontend

- **R10** (only under decision D13 (b)). `atomic_init(obj, v)`, through
  the public macro of `<stdatomic.h>` as the driver sees it, reaches the
  semantics as an ordinary, non-atomic store of `v` to `*obj` through
  the object's non-atomic type, for every object size. That needs the
  frontend to own the header's definition of the macro (or to keep the
  distinction at preprocessing), not only the `__c11_atomic_init`
  builtin, since GCC 11's header expands `atomic_init` to a relaxed
  store. A test then goes through the driver with the public macro, for
  an `_Atomic int` and for a 16-byte `_Atomic` structure, and checks
  that the machine finds the race with a concurrent atomic load.
- **R11.** An atomic operation on a `volatile` object **that lowers to
  a `libatomic` call**, because its order is not a constant or because
  the object is not lock-free, is rejected by the frontend, or keeps
  the qualifier through the helper call. Today `genLoad` passes the address
  as `void *`, so the `libatomic` call loses the `volatile`, and the
  access would make no `Event.vol` where the same access with a
  constant order makes one. `__c11_atomic_load` of a non-lock-free
  object takes the same `genLoad` route with a constant order. The
  proposal is rejection, with frontend-to-trace tests: a runtime-order
  load of a `volatile _Atomic int`, and a constant-order load of a
  `volatile _Atomic` 16-byte structure, are both refused, **with R11's
  own diagnostic**: before kim-em/lean-c-frontend#228 intake refuses
  every generic helper call anyway, so a test that only expects a
  rejection would pass with R11 missing. The tests check R11's message
  (or test the pre-lowering check directly), and once the gate is
  lifted the end-to-end comparison runs with an accepted non-volatile
  control. **The same
  holds for a `volatile` buffer argument** (`out`, `val`, `ret`,
  `expected`, `desired`): `typedBuf` refuses a `volatile` buffer for the
  inline lowering, but the fallback passes it as `void *`, so a
  generic `__atomic_load` from an ordinary object into a `volatile`
  result buffer would make an ordinary `writeRep` with no `Event.vol`.  It is refused too, **with R11's diagnostic** (or with the
  pre-lowering check tested directly), since before #228 the gate alone
  would refuse the call; a frontend-to-trace test qualifies only the
  buffer, and once the gate is lifted an unqualified-buffer control is
  accepted. **What intake cannot see is treated as non-`volatile`.** A
  cast through `void *` removes the qualifier without any non-volatile
  lvalue access (`atomic_load_explicit((const _Atomic int *)(void
  *)&v, o)` with a runtime `o` and `v` defined `volatile _Atomic int`).
  The helper call is then an ordinary atomic access with no
  `Event.vol`, a weaker guarantee recorded in 1.4, and not a `wrong`
  (decision 72). A test makes that cast, and checks that the program
  does not go `wrong` and that the access makes no `Event.vol`. **The `atomic_flag` operations** are lowered inline at the
  reviewed revision (`__atomic_clear` and `__atomic_test_and_set`,
  through `derefAs p ucharT`), and for GCC's structure-based
  `atomic_flag` that cast drops `volatile`: a clear of a `volatile`
  flag would lose its write event, and a test-and-set would get past
  the refusal of `volatile` RMWs. R11 covers them too: the frontend
  keeps the qualifier, or refuses `atomic_flag_clear` and
  `atomic_flag_test_and_set` (and their `_explicit` forms) on a
  `volatile` flag. Tests use the public macros on a `volatile
  atomic_flag`. **A cast-hidden flag is treated as non-`volatile` here
  too.** A `volatile atomic_flag` passed through a `void *` variable
  reaches the inline lowering with no qualifier in sight, and 7.17.8.1
  and 7.17.8.2 take `volatile atomic_flag *`, so the call is defined in
  C17. The root cause is the frontend: its inline lowering drops the
  qualifier of the parameter type, which C17 makes part of the access
  (kim-em/lean-c-frontend#177). Until #177 is fixed, the inline access
  is the frontend's atomic store or exchange of the flag's byte
  (`atomicStore`, `atomicExchange`, as for a non-`volatile` flag), with
  its atomic label and no `Event.vol` (1.4). A regression
  stores `&vflag` into a `void *` and passes it to `atomic_flag_clear`
  and to `atomic_flag_test_and_set`. For each it checks that the
  program does not go `wrong` and makes no `Event.vol`. A two-thread
  variant has both threads test-and-set the same cast-hidden flag with
  no other synchronisation, and expects no race and exactly one of them
  to see the flag clear. This is the first item of the frontend request (11).

## 5. The target side: x86-TSO over Kraken

### 5.1 What the SDM says

**On the AMD bench host these are a platform premise.** The source for
the ordering rules below, the locked instructions' total order and
drain, and `mfence` is Intel's SDM, and the bench machine is an AMD
host, for which no recorded source states them (the design's sources
are C17, the SDM, the GCC manual, POSIX and observed behaviour). So
`docs/TRUST.md` records "the host implements the x86-TSO properties of
SDM 11.2.2–11.2.4 that 5.2 models" as a hardware premise, sourced for
Intel and unsourced for AMD, beside the 16-byte atomicity premise, and
the hardware litmus runs (8) check its forbidden outcomes on the bench.
Kraken is sequential: a locked instruction means the same as its
unlocked form (`Instr.regular … lock`, "a single thread cannot observe"
it), and `mfence` is a no-op. For write-back memory, SDM 11.2.2 states,
for one processor:
- reads are not reordered with other reads;
- writes are not reordered with older reads;
- writes to memory are not reordered with other writes, except
  non-temporal moves and string operations (11.2.4.1);
- reads may be reordered with older writes to different locations, but
  not with older writes to the same location;
- reads or writes cannot be reordered with I/O instructions, locked
  instructions, or serializing instructions;
- reads cannot pass earlier `lfence` and `mfence`; writes cannot pass
  earlier `lfence`, `sfence` and `mfence`; `mfence` cannot pass earlier
  reads or writes;

and for several processors:
- individual processors use the same ordering principles;
- writes by a single processor are observed in the same order by all
  processors;
- writes from an individual processor are not ordered with respect to
  the writes from other processors;
- memory ordering obeys causality (transitive visibility);
- any two stores are seen in a consistent order by processors other than
  those performing the stores;
- locked instructions have a total order.

11.2.2 also lists store-buffer forwarding: "a read passes a write to the
same memory location". 11.1.1 guarantees that reads and writes of
naturally aligned bytes, words, doublewords and quadwords are atomic, as
are unaligned 16-, 32- and 64-bit accesses to cached memory that fit
within a cache line. Accesses split across cache lines are not
guaranteed atomic. `LOCK`-prefixed instructions are atomic (11.1.2), and
`XCHG` with a memory operand follows the `LOCK` semantics automatically
(11.1.2.1). 11.2.4.1 adds, for string operations on write-back memory,
that stores within a single string operation may execute out of order or
be repeated; that all stores of an earlier string operation complete
before any store of a later one; and that string operations are not
reordered with other stores.

### 5.2 The model: per-thread store buffers

These rules are formalised as a machine with a shared `DataMem` and,
for each thread, its Kraken machine state (registers, flags, `pc`,
`fsBase`) and a FIFO **store buffer**:

```lean
namespace VerifiedCC.Target.X64.Tso

structure BufEntry where
  addr : Nat
  bytes : List (BitVec 8)
  group : Nat            -- the instruction that wrote it (5.4)

structure Thread where
  s : MachineState       -- registers, flags, pc, fsBase; its `dmem` is ignored
  buf : List BufEntry    -- oldest first
  ctl : List Open.Ctl    -- as in `Open.OState`, per thread
  stack : StackRegion    -- this thread's stack and guard (2.4)

inductive TState where
  | run (mem : DataMem) (ths : TId → Option Thread) (heap : Open.Heap)
  | fault | failHw (t : TId) (f : Fault) | unsupported (t : TId) (msg : String)
  | halted | trap
```

Steps:
- **instruction.** Thread `t` executes the instruction at its `pc`. The
  memory it is given is `mem` overlaid with `t`'s buffer, newest entry
  winning: a load sees the thread's own buffered writes (forwarding).
  The step runs through the existing lifting's interpreter
  (`Target/X64/Lift.lean`: `Out`, permissions checked, faults kept
  apart from unsupported instructions, all choices quantified). It
  collects the write spans from the `require_write_access` hooks that
  Kraken's `MachineData.store` issues, in order, and reads the written
  bytes from the resulting memory. Then:
  - if the instruction is **locked** (`lock` is set, or it is `xchg`
    with a memory operand) or is **`mfence`**, the step is possible only
    with `t`'s buffer empty, and the writes go straight to `mem`. Locked
    instructions are therefore atomic and totally ordered, and nothing
    passes them;
  - otherwise the writes are appended to `t`'s buffer as one group, and
    `mem` is unchanged.

  **Volatile accesses make their events here.** The sequential lifting
  matches `Event.vol` through the compiler's checked correspondence
  from each volatile access to the instruction and PC that performs it
  (PLAN.md, *Volatile accesses*; `Open.Step.vol` and the image's `vol`
  table). The TSO instruction rule uses the same correspondence.
  **The volatile ranges include every live TLS instance**: the check
  that unmarked instructions do not touch volatile memory
  (`Open.NoVolTouch`, over `Open.Image.volRanges`) covers fixed image
  ranges only, while a spawned thread's `volatile _Thread_local`
  object lives at its `fsBase` plus the symbol's offset. The
  concurrent state keeps, for each live thread, the volatile ranges of
  its TLS instance, added at `spawn` (and for the initial thread from
  `Tso.MainTls`) and removed at `threadEnd`, and the check covers them
  too; a negative test has an unmarked instruction of a spawned thread
  access its instance of a `volatile _Thread_local` object and checks
  that the image is rejected. **An access that the source treats as
  non-volatile is the exception** (1.4, decision 72): a volatile flag or
  `_Atomic` object reached through `void *` gets no `Event.vol`, though
  its target access touches a volatile range, fixed or live TLS. The
  image records the instructions that lower inline atomic operations,
  the inline flag operations among them, in a table like `vol`. Such an
  instruction may touch a volatile range with no volatile event, and it
  is matched to the source step's atomic label at that address (the
  inline flag lowering's too, an atomic store or exchange of the flag's
  byte), neither erased nor matched as a volatile event. **Each entry is tied to
  checked lowering evidence**: the lowering emits the table from the
  atomic node it lowers, with that node's site, and the image checker
  verifies that every entry is the instruction of an inline atomic
  node's lowering (an `AtomicAcc` site) and never of a volatile access;
  the match then requires the source step at that site to be that
  node's step. A mistaken entry could otherwise erase a genuine
  volatile access and let the trace match another source execution (a
  relaxed flag that decides whether a genuine volatile load runs, with
  the skipped branch as the alternative), so a negative test mis-tags
  such a load's PC and checks that the image is rejected. Unrecorded instructions keep the check.
  Regressions pass a static `volatile atomic_flag`, and a spawned
  thread's `volatile _Thread_local atomic_flag`, through `void *` to an
  inline `atomic_flag_clear` on a peer. Each checks that the image is
  accepted, that the compiled program completes on the target model,
  that the trace has no volatile event for the clear, and that the flag
  is clear afterwards.
  `Open.Step.vol` today needs exactly one data access (`OutA … [a]`),
  so a read-modify-write instruction has no `vol` step. The `seq_cst`
  store to a `volatile _Atomic` object is an `xchg` with memory (7.1),
  which Kraken reports as a read and a write of the same span. PR C2
  therefore adds a checked case to `Open.Step.vol`: an instruction
  that **is `xchg` with a memory operand** (checked on the decoded
  instruction, not only on its footprint), whose table entry is a
  write, with exactly one read and one write of the same span, emits one
  volatile write event with the value written. A negative test marks a
  `lock xadd` and a `lock cmpxchg` as volatile writes and checks that
  neither has a `vol` step: a volatile RMW stays unsupported.
  It is tested with that exact lowering under the sequential semantics,
  and again under the TSO model in C5. When thread `t` executes an instruction that the
  correspondence marks, the step emits `(t, Event.vol …)` with the
  address, width and value of the marked access, the value read
  (through the buffer) or written (as it enters the buffer). The source
  emits the event when the access executes too (3.3), and the
  simulation of 5.3 places a buffered store in the source's order at
  the instruction, not at the drain. So the events line up, and a
  single-threaded race-free volatile load has the same trace on both
  sides. PR C5 includes the rule and a test with a volatile load and a
  volatile store on two threads.
- **the boundary's own memory accesses go through the buffer.**
  `Open.Step.extCall` reads the return address from the stack, and
  `callIn` writes a return slot and requires it to hold the foreign
  return address. Neither is a Kraken instruction or an `EnvOp`. In
  the TSO model they are accesses of the acting thread like any other.
  `extCall` reads through the thread's view memory, so it sees the
  return address that the `call` just pushed, still in the buffer.
  `callIn`'s write of the return slot, and any argument bytes it
  places on the stack, are appended to the thread's buffer, after any
  older write to the same slot. FIFO order then makes the newer value
  the one that survives, and the thread reads it by forwarding. A test
  calls back into compiled code on a slot that an earlier, still
  buffered write used, and checks the callee's return.
- **drain** (silent). For any thread with a non-empty buffer, an entry
  of its **oldest group** is written to `mem` and removed. A group is
  the writes of one instruction (5.4). Groups drain in FIFO order; an
  ordinary store is a group of one entry, so for it this is "the oldest
  entry". Inside the oldest group, any entry may go first, which is
  the latitude 11.2.4.1 gives a fast-string operation's stores. Tests
  check both boundaries: two stores of one `rep stos` may become
  visible in either order, and a store after it never before any of
  its stores. Buffers are FIFO and `mem` is single,
  so every processor sees one thread's writes in one order, and any two
  stores in one order.
- **environment.** As in `Open.Step`, per thread, with the operations
  of 2.6 interpreted by the mapping of 7.1. An event's `ops` list is
  applied in order, one operation after another, within the one step.
  **An operation that needs an empty buffer first drains the acting
  thread's buffer into `mem`, oldest first, as part of the step.** The
  library code it stands for does the same: its locked instruction or
  `mfence` waits for the buffer to drain. Other threads take no steps
  inside the list. **So a list must be linearisable as one step**: a
  contract groups operations into one list only where no peer can
  observe an interleaving inside it, that is, one locked instruction
  with its drains, a whole-object access (D14), or accesses of the
  acting thread's private storage around one shared access. **A caller
  buffer is not private storage**: `*ret`, `*out`, `*val`, `*expected`
  and `*desired` may be read or written by another thread, so each
  buffer access is its own phase, even while the lock path holds its
  locks (the hash locks exclude a peer helper on the object, not a
  plain access to the buffer). Operations
  that a peer could observe in between, such as a foreign call's store
  of `x` followed by its load of `y`, are separate `envStep`s while the
  call is pending (2.2), so a peer can run between them, on both sides
  alike. A foreign component's contract therefore issues each shared
  access as its own step. C5c proves, for each grouped list of the
  `libatomic` and library contracts, that the pinned code's
  instructions linearise to it. A fixed-schedule test has a foreign call
  store `x = 1` and then load `y`, both `seq_cst`, while a peer waits
  for `x == 1` and stores `y = 1`, and checks that the load may return
  1.
  The source applies the list in one step as well (3.3), so the two
  match operation by operation:
  - a read reads through the thread's buffer;
  - a non-atomic, relaxed or release write is buffered;
  - a `seq_cst` store, an RMW, a failed compare-exchange
    (`acasFail`) and a `seq_cst` fence need an empty buffer and act on
    `mem`;
  - **`libatomic` operations follow the path the helper takes**, by
    size and alignment, as the pinned `libatomic` implements them, a
    premise recorded in `docs/TRUST.md`. **The runtime is pinned on its
    own**, not through the compiler: on the bench and development hosts
    GCC is Red Hat 11.5.0-5, but the `libatomic.so.1.2.0` it resolves
    is from the package `libatomic-14.2.1-7.amzn2023.0.3.x86_64`,
    SHA-256 `02fef229ee9bee4d3373d21857c92da7b90b054af70dcd3a87620031975f4ae8`.
    `docs/TRUST.md` records the package and the hash, and the hardware
    tests check the hash before they run. An object of 1, 2, 4 or 8
    bytes naturally aligned takes the **word path**: inline
    instructions on the object's own word. **The sized symbols act on
    their full width `N`** (`__atomic_load_N`, `__atomic_store_N`,
    `__atomic_exchange_N`, `__atomic_compare_exchange_N`,
    `__atomic_fetch_OP_N` and `__atomic_OP_fetch_N`), except
    `__atomic_test_and_set_N`, which reads and writes one byte for every
    `N`, 16 included (the pinned `__atomic_test_and_set_4` is
    `xchg %al,(%rdi)`, at `0x36b9`, and the AVX-selected
    `__atomic_test_and_set_16` at `0x4950` is one byte `xchg` too), so
    its footprint and history key are the byte at its address; a
    regression checks the footprint for `N` = 1, 2, 4, 8 and 16. A load is a plain `mov` with no drain. **A store,
    an exchange, an RMW and a compare-exchange are locked whatever the
    order**: the pinned `libatomic.so.1.2.0` implements `__atomic_store_4` as `xchg %esi,(%rdi)`, and
    the generic `__atomic_store` with `xchg` (observed by disassembly).    Its `lock cmpxchg` loops for a partial word are not reached by
    accepted programs (1.2.13). **The word-sized bitwise RMWs retry
    too**: the pinned `__atomic_fetch_and_4` loads the word with a plain
    `mov` (`0x35b4`) and retries `lock cmpxchg` (`0x35bc`) until no peer
    has changed the word, and the other forms without a locked
    instruction of their own (`or`, `xor` and `nand` returning a value)
    do the same. These sized entry points are not gated on #228. As for
    the 16-byte loop (below), the plain load and each failed attempt
    are target-side state of the pending call, mapped to no source
    step; only the successful `lock cmpxchg` is the source RMW, and a
    call that loses every attempt stays pending. A fixed-schedule
    regression has a peer change the word between the load and the
    first `lock cmpxchg`, and checks one source RMW, which reads the
    peer's value. **The exact-width exchange also writes the result after its
    release**: the pinned four-byte path's `xchg` (at `0x2e8e`) precedes
    the store to `*ret` (at `0x2e90`), so its list is `armwR` with
    `ret = none` and then `writeRep ret`, through the buffer; only the
    24-byte lock path writes `*ret` inside the operation. A test checks
    that the exact-width result can still be buffered at return. **The
    exchange and the result copy are separate pending-call steps**: a
    peer can acquire the value the `xchg` installed and call `_Exit`
    before the helper's store to `*ret` executes, so the target trace
    has the exchange and not the copy. The exchange is one `envStep` of
    the calling thread while its call is pending, and the `writeRep` is
    a second, as for the 16-byte store below. A fixed-schedule
    regression lets the peer acquire the installed value and call
    `_Exit` between the two, and checks that the matching source
    execution has the exchange's `envStep` and not the copy's. So they drain, unlike
    the units' inline relaxed and release stores (7.1). The helper
    behaviour is pinned to that build, and a test runs store buffering
    with two runtime-relaxed helper stores: `r1 == r2 == 0` is
    forbidden. On the hardware side the test calls the sized entry point
    `__atomic_store_4` through **a non-builtin C identifier whose
    assembler name is `__atomic_store_4`** (`extern void
    store4(volatile void *, unsigned, int) __asm__("__atomic_store_4");`),
    or an assembly wrapper, since GCC 11.5 at `-O2` emits an inline
    `xchg` for a naturally aligned 4-byte store with a runtime order
    through the generic builtin and also for a direct C call spelled
    `__atomic_store_4`, which it recognises as the builtin; the harness
    checks the binary's disassembly for the transfer to that symbol.
    The sized-load fixtures take the same precaution, since GCC inlines
    `__atomic_load_4` as a `mov`; the frontend's lowering to the helper is
    checked separately. **A naturally aligned 16-byte object takes a
    path the helper selects at run time from the CPU's features.** The
    model fixes one: **the helpers resolve to their `vmovdqa` and
    `lock cmpxchg16b` paths**. Two CPUID bits are not enough: the
    pinned resolver (at `0x30a0`) also checks the vendor, though only
    leaf 0's ECX word, for `ntel` or `cAMD` (the comparisons at `0x30e4`
    and `0x30ec`), so any vendor ID with either suffix passes; it
    clears the AVX bit it dispatches on otherwise, and AVX
    must be enabled by the operating system, **which the resolver (at
    `0x30a0`) does not check** (it reads neither OSXSAVE nor `XCR0`), so
    it can select the `vmovdqa` path where the AVX state is not enabled
    and the helper would fault. So there are two premises, recorded in
    `docs/TRUST.md`: the resolved path itself, and **OS enablement of the
    AVX state** (CPUID.1:ECX.OSXSAVE set, and `XCR0` bits 1 and 2 set, as
    read by `xgetbv`); the hardware harness checks both at startup (the
    bench machine takes them). **Atomicity
    is a separate premise from dispatch**: SDM 11.1.1 guarantees aligned
    16-byte AVX loads and stores to be atomic on Intel processors that
    support AVX, and the resolver also admits AMD, for which no
    recorded source says so; the bench machine is an AMD host. So
    `docs/TRUST.md` records "aligned 16-byte `vmovdqa` loads and stores
    are single-copy atomic on the host" as a hardware premise, sourced
    for Intel and unsourced for AMD, and the tearing test (8) checks it
    on the bench. On it, `__atomic_load_16` is a plain `vmovdqa`
    with no drain, indivisible by that premise (5.4), and the
    read-modify-writes and compare-exchanges are `lock cmpxchg16b`,
    which drains, except `__atomic_test_and_set_16`, which is byte-wide
    (above). **The 16-byte exchange and RMWs are loops, modeled
    path-exactly.** The pinned
    `__atomic_exchange_16` (CPU-selected at `0x42f0`, or `0x4a10`
    without AVX) is a `lock orq` (a drain), two 8-byte loads of the
    object that sample it, then `lock cmpxchg16b` with the sample as
    expected value, retrying with the value a failed attempt returned,
    and a trailing `lock orq` (a drain). **The sample has no source
    counterpart.** The two half-loads are separate reads, so a peer
    that replaces `(A, A)` with `(B, B)` between them makes the helper
    sample `(A, B)`, which no history entry holds. The sample never
    becomes the operation's read. A **completed** exchange takes its
    value from its successful attempt. Under the model's no-fairness
    rule (3.3), a peer can change the object before every attempt, so
    the exchange may never complete. In such an execution the call stays
    pending, and there is no source RMW to linearise. So the half-loads, the comparison and each failed attempt
    are target-side state of the pending call only, mapped to no
    source step (they write nothing and the successful attempt's read
    covers them), and the source list is `drain`, the copy-register
    form `armwR a 16 rOld rNew o (ret := none)` with the exchange's
    order at the successful `lock cmpxchg16b` (not the byte-valued
    `armw`, which is for foreign code that observes the representation
    and fills no copy register), and `drain`; the generic wrapper's
    write of `*ret` follows from `rOld`, buffered, as for the
    exact-width exchange, but **as two ordinary copy steps**, not one
    `writeRep`: the pinned wrapper stores the low half with one `movq`
    (`0x2e4e`) and the high half with another (`0x2e52`), so the source
    list ends with `writeRep ret 8` of the low half and then
    `writeRep (ret + 8) 8` of the high half, each its own pending-call
    step and its own journal entry. The exchange itself stays one
    indivisible step. A fixed-schedule regression lets a peer read
    `*ret` after the low half has drained and before the high-half
    store executes, and another lets a peer call `_Exit` there; each    checks that only the low half is written and journalled. **Every
    16-byte caller-buffer copy of the helpers is split the same way**,
    at the pinned instructions, without splitting the atomic access:
    the generic `__atomic_load` writes `*out` at `0x2360` and `0x2364`,
    the generic `__atomic_store` reads `*val` at `0x2582` and `0x2586`,
    and the AVX-selected `__atomic_compare_exchange_16` reads `*expected`
    at `0x42a4` and `0x42a7` and writes it back on failure at `0x42d6` and
    `0x42db` (observed by disassembly). Each half is its own ordinary
    access, step and journal entry, and regressions cut between the
    halves of each. **The generic load and store are phased like the
    exchange**: for an exact-width generic load, the object load and the
    write of `*out` are separate pending-call steps, so a peer can call
    `_Exit` after the load and before `*out` is written; for a store,
    the read of `*val` and the atomic update are, so a peer can call
    `_Exit` after the read and before the update. Fixed-schedule
    regressions cut at each point and check the source prefix, not only
    the bytes copied at return. A regression exchanges two 16-byte
    aggregates holding pointers and checks that the returned pointers
    stay usable and that their pointees are not exposed. Its peer
    installs the pointer-bearing old value after the helper's `extCall`
    (the call's `Mem.ExposeClosure` would otherwise expose the pointees
    through the object argument), as 1.2.9 does for the helper load. Two fixed-schedule
    tests have a peer store `(B, B)` over `(A, A)`, once between the
    two half-loads (a torn sample) and once between the sample and the
    attempt, and check that the exchange returns `(B, B)`, the value its
    successful attempt replaced. **`__atomic_store_16` is `vmovdqa` followed by
    `mfence`.** The store can reach memory before the fence executes,
    so it is not a locked instruction. The model appends the write to
    the buffer and then drains the buffer, both within the helper's
    environment step (5.2: no other thread steps inside a list). On the
    hardware, though, the `vmovdqa`'s buffer entry can commit to memory
    before the `mfence` completes, and a peer's `seq_cst` load can read
    the new value in between. So its **linearisation point, in S for a
    `seq_cst` store (7.2), is the commit of its buffer entry to memory**,
    not the fence's completion; putting it at the fence would place a
    load that read the store before the store in S (7.17.3p6). The
    source cannot schedule a peer between the commit and the fence,
    since both are inside the helper's one environment step, so that
    case is checked at the instruction level instead: a `lean-verified-asm`
    harness test runs the pinned `vmovdqa; mfence` sequence on the TSO
    model, lets the peer's `seq_cst` 16-byte load run after the buffer
    entry commits and before the `mfence` retires, and checks that the
    load returns the new value.    **The commit is the abstract store point, as a rule**: the source
    step for the helper's store is placed at the commit of the
    `vmovdqa` entry, since the helper's older buffered entries have
    drained before it (FIFO) and the trailing `mfence` adds no
    publishable write; the call itself stays pending until its `ret`. A
    peer that loads the committed value and calls `_Exit` before the
    `mfence` is matched by a source prefix with the store's step and
    the call still pending. The harness test above exercises the
    instruction-level commit-to-fence window; a source fixed-schedule
    test exercises the abstract step with the return still pending.
    The simulation maps that whole target
    sequence to the helper's one step, placed in S at the commit, so the
    peer's load, which follows the commit, maps to a source step after
    the store, and the source's S puts the store first, as the harness
    trace requires. A mapping regression reuses the harness schedule:
    it takes the target trace, builds the matching source execution
    through the simulation, and checks that this execution's S places
    the helper's store before the peer's load, so a simulation that
    linearised the store at the fence's retirement would fail it.
    **The store's effect does not wait for the return.** A peer can read
    the committed value and end the process (`_Exit`) before the storing
    thread's `mfence` retires or its call returns, so the target trace
    has the effect and no `extRet` for it. So a helper's memory
    operations are applied by an `envStep` of the calling thread while
    its call is pending (as the condition wait's first step is, 2.2),
    and its `extRet` applies none. The simulation maps the commit to
    that `envStep`, and the return, if it comes, to the `extRet`. A
    fixed-schedule test lets the peer read the new value after the
    commit and call `_Exit` before the `mfence`, and checks that the
    matching source execution has the store's `envStep` and no `extRet`
    for the storing thread. The other
    dispatch paths are outside the theorem, and the premise keeps out
    two faults they have on supported programs: without AVX the load
    is a `lock cmpxchg16b`, which needs writable memory and so faults on
    a `const` atomic in `.rodata`; without `CMPXCHG16B` the lock
    fallback reads and writes `*expected` with aligned vector moves, and
    faults on a valid but unaligned `expected` buffer. C5 records each
    16-byte entry point's instructions on the pinned build. A
    store-buffering test puts a 16-byte helper load of an independent
    object between each thread's inline relaxed store and load, and
    checks that `r1 == r2 == 0` is allowed; another loads a `const`
    16-byte atomic. Any larger object, or one that no aligned
    16-byte word contains, takes the **lock path** for every
    operation: the helper takes a lock with a locked instruction, so
    the operation needs an empty buffer. **The lock path takes several
    hashed locks, and can block.** The pinned routine at `0x2fc0` takes,
    from a table of 64 mutexes, `ceil(min(n, 4096) / 64)` locks, so at
    most 64, counted **from the size, not from the lines the object
    touches** (a 24-byte object 56 bytes into a line straddles two lines
    and takes one lock), in circular order starting at index
    `(addr >> 6) & 63`, and releases them after the copy. Two
    objects whose lock arcs overlap at both ends (two disjoint 4096-byte
    objects with different starting indices, say) can therefore
    deadlock, each helper holding part of the other's arc. So the
    contract does not make a lock-path call one indivisible step: the 64
    lock owners are environment-private contract state (no channel, no
    program-visible bytes), and the call takes its locks one per
    environment step, in that order, **waiting** while another thread    holds the next one; once it holds all of them its operation runs
    under the locks as a sequence of steps, the object's accesses
    grouped and **each caller-buffer access its own pending step**
    (above): the 24-byte exchange's copy of the old value to `*ret` is a
    step before the publication at the first unlock, so a peer can read
    `*ret` and call `_Exit` before any unlock, and a fixed-schedule
    regression runs that schedule; it then releases them. A cycle leaves the calls
    pending for ever, on both sides. C17 promises no progress for an
    atomic object that is not lock-free, so this is the runtime's
    behaviour, not a departure, but `docs/TRUST.md` records it with the
    other `libatomic` facts. A fixed-schedule regression starts two
    helpers on 4096-byte objects at lock indices 0 and 32, interleaves
    their acquisitions until each holds 32 locks, and checks that
    neither helper can acquire its next lock or return, while silent
    waiting stays possible on both sides (2.5), so the run diverges
    rather than going `.stuck`; another runs two 24-byte operations on objects in
    one line and checks that they serialise; another holds the lock of
    the line after a line-straddling 24-byte object (at offset 56) and
    checks that an operation on that object does not wait for it. While the process has a single
    thread, glibc may take that lock with plain stores; the model still
    drains, which is unobservable then, since no other thread reads
    `mem`. **It also unlocks with one**,
    after the result copy: a failed 24-byte `__atomic_compare_exchange`
    copies the observed value into `*pe` and then calls
    `pthread_mutex_unlock`, which for the default mutex type is an
    `xchg` on the lock word in the pinned glibc (`libc.so.6` of
    `glibc-2.34-231.amzn2023.0.8.x86_64`) in a multi-threaded process.
    So the lock path's list ends with a `drain` after its last write,
    unconditionally (in a single-threaded process the drain is again
    unobservable), and the helper never returns with its result copy
    buffered. A test checks the thread's buffer at the helper's return
    in a multi-threaded process.
    **Mappings are page-granular.** `Open.Ops.alloc` does not change
    mappings: it requires the allocation's bytes to be mapped already and
    updates only the heap (`VerifiedCCSpec/Target/X64/Open.lean`). What
    maps or unmaps bytes is `Open.Scribble`, which can do so at
    byte granularity, while the kernel maps whole pages. Permissions
    are not state: write permission comes from the fixed image, so a
    reprotection of bytes that stay mapped (`mprotect`) is outside the
    model, recorded in `docs/TRUST.md` with the kernel premises. So
    the target model keeps
    an invariant that mappings are **page-granular**
    (the environment maps whole pages, as `mmap` does), recorded in `docs/TRUST.md` with the kernel
    premises. The invariant holds initially
    by the statements' premise `Tso.PageMapped s₀` (6.2), and the
    preservation obligation falls on `Open.Scribble` steps, the only
    environment transitions that change mappings;
    allocation bookkeeping leaves them alone. A test checks that an
    initial state that satisfies `Open.LinkLoaded` with a mapped
    three-byte object and an unmapped rest of its page does not satisfy
    `Tso.PageMapped`, so the statements' premises exclude it.
    **The supported paths are decided by the type** (restriction
    1.2.13). Accepted programs make atomic operations only on three
    kinds of object (the generic-helper forms only after the
    kim-em/lean-c-frontend#228 gate, 1.1; before it, through the sized
    entry points and inline code):
    - naturally aligned objects of 1, 2, 4 or 8 bytes (the word path);
    - naturally aligned 16-byte objects (the 16-byte entry points,
      selected by CPU);
    - objects over 16 bytes (the lock path).

    Intake refuses the types that would reach the partial-word or mixed
    paths. One mixed case is a 9-byte object at offset 0 of an aligned
    16-byte word. On the pinned runtime its generic load reaches
    `__atomic_load_16`, a `vmovdqa` with no lock on the AVX path, while
    its compare-exchange takes the mutex-and-copy path, so a load could
    see a compare-exchange's copy half done. C5's validation runs every
    combination of operations on the three accepted kinds on the pinned
    runtime, and checks the path each takes against this list. A
    store-buffering test puts a sized `__atomic_load_4` helper call on
    an independent aligned `int` between each thread's inline relaxed
    store and its inline load of the raced-on `int`s. It checks that
    `r1 == r2 == 0` is allowed on the word path (8);
  - acquire and release fences do nothing;
  - **`syncRel k` is buffered**: it appends a release marker to the
    thread's buffer, and the release becomes acquirable on the target
    when the marker drains. `syncAcq k R` needs every release in `R` made by
    **another** thread to have drained, and does not drain the acting
    thread's buffer. The acting thread's own releases in `R` need not
    have drained: they add nothing that program order does not already
    give, and its own buffer is forwarded to it. An in-place `realloc`
    acquires only the releases of the bytes it obtains from free
    storage (the tail by which it grows, 2.2) and publishes its own
    releases last, so it never acquires its own new markers. When the
    tail's previous deallocation was the same thread's, its markers may
    still be pending, and the rule above lets the acquire proceed
    without a drain. Tests run an in-place growth whose tail the same
    thread freed with stores pending, and check that the acquire names
    only the tail's last deallocation; and a same-size in-place
    `realloc`, which acquires nothing. Since
    buffers are FIFO, the stores a thread made before a release are in
    `mem` by the time any thread acquires it. The source's `R` is the
    target's, so the two agree. A library operation that is a barrier
    says so with `drain` (2.2), which drains the buffer and does nothing
    else;
  - a deallocation or allocation is ordinary bookkeeping plus the
    allocator's channels, with no drain (glibc's `free` can be plain
    stores). A thread's own pending stores to a region it frees stay in
    its buffer in FIFO order. A later reuse of the region by the same
    thread sees them first and overwrites them. **`calloc`'s zeroing is
    ordinary stores of the acting thread through its buffer**, queued
    behind those pending stores (glibc zeroes a reused chunk with
    `memset`), not part of the allocation's bookkeeping, so the old
    stores drain first and the zeros win (7.22.3.2p2). **On the source
    the zeroing is journalled with origin `prog`**: it is the
    initialisation of the program's new object that 7.22.3.2p2 makes
    part of the allocation, not memory the environment reaches on its
    own, so a read of the zeros by another thread that is not ordered
    after the `calloc` is the program's race (`wrong`), not `envWrong`.
    Tests publish the result pointer with a relaxed store and read a
    byte through it on another thread (`wrong`), and the same with a
    release store and an acquire load (defined, reading 0). A test frees a
    region with a nonzero store still buffered and reuses it at once
    with `calloc` on the same thread, and checks that every byte reads
    zero after the buffer drains. A reuse by another
    thread acquires the free's buffered release markers, so it comes
    after they, and the stores before them, have drained;
  - **an operation that removes a mapping** (`munmap`, or a `free` that
    returns memory to the kernel) drains the acting thread's buffer
    first. That is a premise about the kernel, recorded in
    `docs/TRUST.md` with the thread premises: a thread's stores to a
    page complete before its own unmapping of the page.

  The source's `envTop` (2.1) has a target counterpart: a thread with
  no pending call and the environment in control may take
  `Event.envStep ops`, interpreted as above.

  `spawn` drains the creating thread's buffer (2.2) and adds a thread
  with an empty buffer and the registers the environment gives,
  checked as in 2.4. **`threadEnd` appends its release marker (2.2),
  then drains the ending thread's whole buffer, marker included**, and
  only then removes the thread. So the end release is acquirable when
  the thread is gone, and the stores before it are in `mem`. A test
  joins a thread and reads an ordinary payload the child wrote just
  before it ended. The SDM does not make entering the
  kernel serializing (11.3 lists `IRET`, which a terminating thread
  need not execute), so this is not derived from the SDM. It is a
  premise about the thread library and the kernel. The join protocol
  publishes a thread's end through a locked instruction or a futex
  wake, and a thread that joins it sees the stores the ending thread
  made before it ended. `docs/TRUST.md` records the premise in that
  form. The thread's state is removed only then, except for the last
  thread (below).

  **Exit processing on the target.** When the last thread ends, the
  state keeps it as an **exiting** thread: its identifier, its stack
  region, an empty buffer, nothing pending, and **only the
  library-private part of its TLS area** (2.4) (its memory-model state,
  the clock, views, `acqPend` and frontier, belongs to the source machine,
  which keeps it across `threadEnd`, 2.1; the simulation carries it
  forward, and the TSO state has none): the C thread-local
  objects have ended, but a handler can call a library function that
  writes the runtime's private TLS (`strtol` setting `errno` on
  overflow) without naming any dead object, so that part stays mapped
  and private through exit processing, on both sides. A slot that
  `tlsShare` had made program-visible returns to it: the C block ends
  with the thread, and its backing bytes become runtime-private again,
  so the library may write them while the old pointer stays dead.
  **`tlsShare` is not available in that context**: the thread's C
  thread-local objects have ended (2.1), so `__errno_location`'s
  contract on the exiting thread cannot make the slot program-visible
  again, and a handler that evaluates `errno` afresh uses an ended
  thread-local object, which is undefined (`wrong`), the restriction
  that `atexit` handlers run without the last thread's TLS (D2). Tests
  have an `atexit` handler call an overflowing `strtol` after the last
  thread ended, once with `errno` never shared and once after the last
  thread evaluated `&errno`, without using the old pointer (defined),
  and another handler read `errno` afresh (`wrong`). That is
  the target's counterpart of the source's exit processing (2.1).
  From it, the environment may call in the `atexit` handlers on that
  thread, as `callIn` with a fresh stack pointer in its stack. A
  handler may end the process itself (`_Exit`, `abort`), as on any
  thread. An `exit` call or a return from `main` with other threads
  live is the same on the target: the call stays pending on its
  thread while the handlers run, the other threads keep their steps,
  and `Event.exit` halts them all. Only when every handler has
  returned, and the stream cleanup (2.1) has completed, its steps
  waiting on stream locks other threads hold, does the environment
  perform `Event.exit s ops`, which halts, with `s` **the requested
  status**: the argument of `exit`, the value `main` returned
  (5.1.2.2.3, 7.22.4.4p5), or 0 when the last thread ended
  (7.26.5.5p5: as if `exit(EXIT_SUCCESS)`). A test calls `exit(7)`
  with a handler registered and another returns 7 from `main`, and both
  check status 7 after the handlers ran. The `_Exit(7)` test (2.1)
  runs on both machines. A race-free program that
  registers a handler and ends its last thread with `thrd_exit` runs
  the handler on both sides. A test checks it (8). The environment is
  foreign code compiled with the same mapping (GCC's: section 7.1), so
  this is how its operations behave on the hardware. `docs/TRUST.md`
  records that as a premise.

Each rule corresponds to one or more items of 5.1. The note in
`docs/TARGET-SEMANTICS.md` will give the correspondence item by item.

### 5.3 Why the source needs insertion into the middle of the order

Thread A stores `x = 1`, and the store sits in A's buffer. A then reads
`x` and gets 1, from its own buffer. Thread B stores `x = 2` with a
locked `xchg`, which goes to memory at once. A's store drains later, so
memory ends with `x = 1`, and the hardware's modification order is
2, then 1. In the source, A's store executed first, at the point where
A's instruction executed: A's read must come after it. So B's store,
which executes later, has to be placed *before* A's store in the
modification order. Rule 3.4 allows that, because B has not seen A's
store and no other thread has read it (it is unpublished). This is the
only point where the machine needs more than "append at the end".

The converse is what makes strengthening 1.2.3 safe. On the hardware, the
modification order of a location is the order in which stores reach
`mem` (drain order, with locked writes at their instruction). A store
that another thread has read is in `mem`. So every store that executes
after that read reaches `mem` after it, and comes later in the order.
The source never needs to place a store before a published entry.

### 5.4 What the model does not cover, and the restrictions

- **Fast-string operations** (`rep movs`, `rep stos`, which the block
  operations of `lean-verified-asm` use). The SDM allows the stores
  *within* one string operation to become visible out of order. Stores
  of different string operations stay ordered, and so do a string
  operation and other stores (11.2.4.1). In the model, the writes of one
  instruction form one buffer group, and the drain rule (5.2) takes
  any entry of the oldest group, which gives the SDM's latitude for
  order. 11.2.4.1 also
  allows a store within a fast string operation to be repeated. A
  repeated store writes the same byte again, so it is observable only to
  a concurrent conflicting access, which for the units' accesses is a
  source race. The model does not repeat stores, and `docs/TRUST.md`
  records this with the single-copy atomicity premise below. (Whether Kraken
  steps `rep` one iteration at a time is to be checked in PR C5; the
  group would then be the run of iterations.)
- **Non-temporal stores, `clflush`, write-combining memory and
  `sfence`/`lfence` as ordering devices**: the compiler emits none of
  these on the paths the theorem covers. The model treats non-temporal
  moves as unsupported (`unsupported`, a stuck state that
  `ConcNoStuckStatement` rules out).
- **Single-copy atomicity** (decision D7). The model performs every
  access in one step, so it treats every access as indivisible. SDM
  11.1.1 guarantees that for naturally aligned accesses of up to 8
  bytes, unaligned ones within a cache line, locked instructions
  (11.1.2), and, on processors that enumerate AVX, the 16-byte accesses
  of `MOVDQA`, `MOVAPS`, `MOVAPD` and their VEX.128 forms (`VMOVDQA`
  among them) on aligned operands. That last case is what makes the
  16-byte helper load of 5.2 indivisible. An access split across cache lines, or a wider plain access
  (SSE, `rep movs`), may be split on the hardware, and the split is observable only to a
  concurrent conflicting access. For the units' accesses, such an access
  corresponds to a source race, which is undefined, so the theorem
  already permits anything there. For the environment's accesses, it is
  the environment's race (2.6). The difference is recorded in
  `docs/TRUST.md` as a premise of the model. The alternative is to split
  such accesses into byte accesses in the model.
- **Interrupts, signals and context switches** are not modelled. The
  model gives each thread its own buffer, not each processor. What
  that needs is a **scheduler hand-off property**: when the kernel
  stops a thread on one processor and resumes it on another, the
  thread's stores made before the switch are visible to every
  processor before the thread runs again, and a store buffer is never
  shared by two threads. A switch need not go through an interrupt and
  `iret`; a thread that blocks in a system call resumes by the
  system-call return path. So this is not derived from the SDM. It is
  a platform premise, recorded in `docs/TRUST.md` with the other kernel
  premises (thread creation, thread end, unmapping): Linux's
  scheduler takes run-queue locks with locked instructions on both
  sides of a migration.
- **Self-modifying code**: Kraken's code and data are separate. That
  stays.

### 5.5 Where it lives

Kraken's sequential step already gives everything the TSO wrapper needs.
Every data access goes through `MachineData.load`/`store`, which issue
`require_read_access`/`require_write_access` with the exact span before
touching `dmem`. The `lock` flag is on `Instr.regular`, and `xchg` and
`mfence` are separate operations. So **the model can be defined in this
repository, over the unchanged fork**:
`VerifiedCCSpec/Target/X64/Tso.lean`, beside `Lift.lean` and `Open.lean`,
documented in `docs/TARGET-SEMANTICS.md`. This also fits
`lean-verified-asm`'s PLAN, which states that "a concurrency model such
as x86-TSO is out of scope" there. PLAN.md says the TSO semantics is
"built on the Kraken fork's semantics" (decision D5, resolved (a)), so
the wrapper lives in this repository, over the unchanged fork.

What the model's correctness rests on, and what the proofs need from
the fork, is a **footprint theorem** about Kraken's step, **as the
lifting interprets it**. The raw `Effects` tree does not preserve the
mapping: `nonmem_load` and `nonmem_store` take a replacement `DataMem`
in their continuations. The lifting's `Out` interpreter
(`Target/X64/Lift.lean`) ends those branches in a fault, so the theorem
is stated for the successful `Out` outcomes, with `nonmem_*` terminal. Kraken's
memory is partial: a load or store of a byte that is not in `dmem` is a
`nonmem_load` or `nonmem_store` effect, and `MachineData.store` probes
its destination with `Mem.loadInt` after it has issued the
`require_write_access` hook. So the outcome depends on which bytes are
mapped, in the written spans too. The theorem therefore says:
- the final `dmem` has the same domain as the initial one, and differs
  from it only at bytes inside the `require_write_access` spans the step
  issued;
- if two memories agree on the domain at the bytes of every read and
  write span, and on the contents at the bytes of every read span, then
  the step issues the same hooks and has the same outcome, up to the
  memory. The final memories then agree on the bytes of the write spans
  and are unchanged elsewhere;
- every write is announced before it is made.

For the view memory of 5.2, the overlay is defined on `mem`'s domain
only: a buffered byte overrides `mem` where `mem` is mapped and is
ignored elsewhere. So the view memory and `mem` have the same domain by
definition. Mappings change only through `Open.Scribble`, the
environment's mapping and unmapping (5.2). An allocation or
deallocation is bookkeeping that leaves the mapped domain unchanged.
The C lifetime and the target mapping are kept apart:
- **a thread's own pending stores** to a region it frees stay in its
  buffer in FIFO order (5.2). While the region stays mapped they drain
  into it harmlessly: the source's object is dead, and no other
  thread's access to it is defined. A reuse of the region on the same
  thread is later in the same FIFO. A reuse on another thread acquires
  the free's release markers, which drain after those stores. An
  unmapping drains the unmapping thread's own buffer first (5.2), and
  **an unmapping by another thread is ordered after the free**: the
  allocator contract lets `Open.Scribble` unmap a page, on a thread
  other than the one that freed a range on it, only after that thread
  has acquired the release markers of **every** free of a range on the
  page (each range's last-free generation, the allocator's channel,
  2.2), and only when no live allocation or reservation remains on the
  page, so by `Tso.hb_drained` every freeing thread's stores before its
  free have drained. No pending store of a race-free program is discarded. A
  regression has a thread store to an allocation and free it with the
  store still buffered, and another thread's allocator call unmap the
  page; it checks that the store drained before the unmapping. A
  variant puts two allocations on one page, freed on two threads with
  stores pending, beside a live neighbour: no unmapping happens while
  the neighbour lives, and after it is freed the unmapping waits for
  both frees' releases. Writing to a heap object and
  then freeing it is not a race;
- **another thread's pending stores** to the region are stores that do
  not happen before the deallocation. On x86-TSO, a store that happens
  before an operation of another thread has reached memory by then:
  every synchronisation path goes through a read of memory or a locked
  instruction, after the store's FIFO predecessors. C7a proves this
  (`Tso.hb_drained`). The deallocation is an access with origin `prog`
  (2.6) to the whole region when the program frees it, so the source
  has already gone `wrong` (3.3) at such a deallocation when the pending
  store is the program's, and `envWrong` when it is the environment's
  (the verdict uses both origins, 1.2.10). When foreign
  code frees an allocation on its own account, the end has origin
  `env` (1.2.10) and the source has gone `envWrong` instead: the
  refinement is still excused, but as the environment's violation, not
  the program's undefined behaviour, which the safety proof keeps
  apart. The same holds for every end of a
  lifetime (1.2.10): a thread's return or block exit, which frees stack
  slots for reuse, and `threadEnd`, after which its stack and TLS area
  may be given to a new thread. A store pending in another thread's
  buffer to such storage does not happen before the end of the
  lifetime, so the source has gone `wrong` there when the end and the
  pending store both have origin `prog`, and `envWrong` when either has
  origin `env` (1.2.10: a foreign worker's exit on its own account ends
  its TLS and stack as the environment);
- the target model is still total there. A drain of a byte that is no
  longer mapped is discarded. If the region has been mapped again for
  a new allocation, the drain writes into it, as the hardware would.
  Both happen only after the source has gone `wrong` or `envWrong`,
  so the refinement does not constrain them; after `envWrong` the
  safety proof is excused by the environment's violation, not by
  program undefined behaviour.
The C lifetime change (the block dies, 7.22.3.3p2) is the source's;
whether the environment unmaps the pages is the target's. They are
different events, and the contract of `free` says the memory may stay
mapped.

For the trusted model this is a fact the definition relies on: if Kraken
wrote a byte without announcing it, the model would put the write
straight into `mem`, past the buffer. It should be proved where Kraken's
semantics lives, so that it keeps holding as Kraken grows. Section 11
drafts the request to `lean-verified-asm`. Until it lands, PR C5 can
check the property per instruction on the instructions the compiler
emits (a proved lemma in this repository, by cases), and the model
does not wait for it.

## 6. The theorems

*In part B (the next PR in the stack, #149).*

## 7. The compiler's obligations and the proof strategy

### 7.1 The mapping of atomics to x86-64

This table is what GCC 11.5.0 emits at `-O2` (observed), what
`lean-verified-asm`'s building blocks implement (its PLAN.md,
*Atomics*), and what the SDM justifies:

| C operation | x86-64 | Why it is enough (SDM) |
|---|---|---|
| load, any order (`relaxed`, `acquire`, `seq_cst`) | `mov` | reads are not reordered with reads; writes not with older reads |
| store, `relaxed` or `release` | `mov` | writes are not reordered with writes or older reads |
| store, `seq_cst` | `xchg` (GCC and the asm library) | `xchg` with memory is locked: it drains the buffer, so a later load cannot pass it; the `xchg` leaves the old value in its register, but an assignment's value is the stored one (6.5.16p3): a regression runs `return (*p = 7);` on an `_Atomic int` holding 3 and checks that it returns 7 and leaves 7 |
| exchange, any order | `xchg` | locked |
| fetch-add/sub, any order, and `++`, `--`, `+=`, `-=` on an integer object **other than `_Bool`, whose computation type is an integer type** (6.5.16.2p3: the usual arithmetic conversions of the object's type and the operand's) | `lock xadd` with the operand, **negated** for a subtraction (`atomic_fetch_sub(&x, 3)`, `x -= 3`, `x--`: `movl $-3`/`$-1`, then `lock xaddl`, observed); `xadd` returns the old value, which is the expression's value for the fetch operations and postfix `++`/`--`, while prefix `++`/`--` and compound assignment then add or subtract the operand to give the new value (`x -= 3`: `lock xaddl; subl $3, %eax`; `++x`: `lock xaddl; addl $1, %eax`, GCC 11.5.0 `-O2`, observed); `lock add`/`sub` when the result is unused | locked; regressions with the results used check both the stored value and the expression's value for `x -= 3`, `++x`, `x--` and `atomic_fetch_sub(&x, 3)`; the generic `atomic_fetch_add` wraps on signed overflow (7.17.7.5p3), while overflowing `+=` is undefined (R12): a frontend-to-semantics test runs `atomic_fetch_add` on an `_Atomic int` at `INT_MAX`, which returns `INT_MAX` and stores `INT_MIN` |
| `atomic_fetch_add`/`atomic_fetch_sub` on a pointer object (GCC's `__atomic_fetch_add`/`__atomic_fetch_sub`: the operand in **bytes**, unscaled, 1.2.16) | add: `lock xaddq` with the operand `n`, `lock addq $n` when the result is unused; sub: the operand **negated**, `movq $-n` then `lock xaddq` (`atomic_fetch_sub(&p, 3)`: `movq $-3, %rax; lock xaddq`, observed), `lock subq $n` when unused; either returns the old value | locked |
| `++`, `--`, `+=`, `-=` on a pointer object (the operand **scaled** by the pointee's size, as for `+=` on a non-atomic pointer; the sign is applied after scaling) | `lock xaddq` with `k·size` for `+=` and `++`, with `-(k·size)` for `-=` and `--`; `xaddq` returns the old value, which is the expression's value for **postfix** `p++` and `p--` (6.5.2.4p2–3; `p--`: `movq $-4, %rax; lock xaddq`, observed), while **prefix** `++p`, `--p` and compound assignment then add or subtract `k·size` to give the new value (`--p`: `movq $-4, %rax; lock xaddq; subq $4, %rax`; `p -= 3` on an `_Atomic(int *)`: `movq $-12, %rax; lock xaddq; subq $12, %rax`); result unused: `lock addq`/`lock subq $k·size` (`lock subq $12`) (GCC 11.5.0 `-O2`, observed) | locked; regressions with the results used: `atomic_fetch_sub(&p, 3)` returns the old `p` and leaves `p` three bytes lower (after kim-em/lean-c-frontend#146 is fixed, since 1.4 refuses the GCC fetch builtins at intake until then; before it, as a lowering test that bypasses intake); and, end to end now, since the scaled operators stay accepted: `p -= 3` on an `_Atomic(int *)` yields and leaves `p` twelve bytes lower; `old = p--` yields the old `p` and leaves `p` four bytes lower; and `--p` yields the new `p` |
| fetch-and/or/xor/nand, result unused | `lock and`/`or`/`xor` (nand: the loop) | locked |
| fetch-and/or/xor/nand, result used; `&=`, `\|=`, `^=` with the result used | `mov`, then a `lock cmpxchg` loop | the RMW is the successful `cmpxchg`; failed attempts change nothing (below); the fetch forms yield the old value the successful `cmpxchg` compared, while a compound assignment yields the value it installed (6.5.16p3), not a later load (`x &= 3`: `andl $3, %r8d; lock cmpxchgl %r8d, x; jne; movl %r8d, %eax`, GCC 11.5.0 `-O2`, observed); a regression with `_Atomic unsigned x = 15` checks that `x &= 3` yields 3 and stores 3, and that `atomic_fetch_and(&x, 3)` on a fresh 15 yields 15; a fixed-schedule target test lets a peer store 7 to `x` after the successful `cmpxchg` and before the result is moved to `%eax`, and checks that the expression still yields 3, which a lowering that reloads `x` would not |
| other read-modify-writes: compound assignment and `++`/`--` on an `_Atomic` object whose operation has no locked instruction (`*=`, `/=`, `%=`, `<<=`, `>>=`; `*=` and the rest on a pointer are not valid; any operator whose computation type is floating, including an integer object with a floating operand, and any operator on a `_Bool` object; notes below the table) | `mov`, compute, then a `lock cmpxchg` loop | the source's one `atomicRMW` step is the successful `cmpxchg`; each failed attempt is a failed `lock cmpxchg`, which changes nothing and whose returned old value (in `rax`) is the next attempt's input, with no new plain load (only the first attempt's input is the initial `mov`; below); the simulation maps them to no source step, and the footprint obligation counts their reads of the object as covered by the RMW's read |
| compare-exchange, strong or weak, any orders | `lock cmpxchg`; on failure, a plain store of the observed value to `expected` | locked; `expected` is not atomic |
| fence `acquire`, `release`, `acq_rel` | nothing (a compiler barrier) | TSO already orders everything but older writes against later reads |
| fence `seq_cst` | `mfence` (the asm library); GCC 11 emits `lock or $0, (%rsp)` | both drain the buffer and are totally ordered |
| `atomic_signal_fence`, any order | nothing | no signal handlers in the model |
| objects that are not lock-free, sizes over 8 | calls to `libatomic` | external calls, under their contracts |

**Notes on the compound read-modify-write row.**
- **The row is chosen by the computation type, not the object's type.**
  With `_Atomic int x = -1`, `x += 0.5` computes `-0.5` in `double` and
  stores its conversion, `0`, where converting the operand first and
  using `xadd` would leave `-1`; GCC 11.5.0 `-O2` emits `cvtsi2sd`,
  `cvttsd2si` and a `lock cmpxchg` loop (observed), and a regression
  checks both the stored value and the expression's value, `0`.
- **`_Bool` objects always take the loop.** `_Bool` is an integer type
  and `b += 1` computes in `int`, but the result is converted back to
  `_Bool` (6.3.1.2): with `b` true, `lock xaddb` would store the byte
  `2`, while C stores `1`. A regression checks that `b += 1` on an
  `_Atomic _Bool` holding true yields `1` and leaves the object's byte
  `1`. (`atomic_fetch_add` does not apply to `atomic_bool`: 7.17.7.5p1 says
  none of the fetch-and-modify operations is applicable to it, and GCC's
  builtin and the pinned frontend's `atomicObjArg` reject it
  accordingly.)
- **The floating computations covered** are those the sequential rules
  admit (`AtomicRMWOpIn`: `+ - * /` in `float` or `double`, with the
  conversions of the slice). **A complex computation is stuck in the
  source** (the atomics PR has no rule for it, so `x += 2.0 * I` on an
  `_Atomic double`, which the frontend emits as an `atomicRMW` with
  complex arithmetic, has no source step), and the compiler refuses it,
  as it refuses other operations the semantics leaves stuck; a test
  checks that refusal for an `_Atomic double`. An `_Atomic double
  _Complex` is 16 bytes and not inline: the frontend lowers its
  compound assignment (`atomicRMWOrLoop`) to a helper load, an ordinary
  complex compound assignment and a compare-exchange loop (1.2.18),
  bypassing `AtomicRMWOpIn`, so its treatment is the sequential
  semantics' treatment of ordinary complex arithmetic, refused where
  that is stuck; a test checks that it behaves as the ordinary
  complex `+=` does.
- **The floating-point environment.** For a floating computation type
  the proposed profile lowering does not touch it, since the profile
  fixes the control modes and does not observe the status flags
  (`docs/C-SEMANTICS.md`, floating point), so no
  `feholdexcept`/`feupdateenv` calls and no trace events. GCC 11.5.0 at
  plain `-O2` does otherwise (observed: `stmxcsr`, `ldmxcsr` and a call
  to `__atomic_feraiseexcept` for `_Atomic double x; x += d;`), and
  emits the plain loop with `-fno-trapping-math`; the differential
  tests compile the GCC side with `-O2 -fno-trapping-math`, and the two
  lowerings agree on everything the profile observes. An Annex F
  implementation (6.5.16.2p3, footnote) would wrap the loop in them and
  discard each failed attempt's exceptions; that is not in milestone
  10.

`mov` followed by `mfence` is not used for a `seq_cst` store. It gives
the same orderings among the processor's memory accesses, but its
linearisation point (the commit of the `mov`'s buffer entry to memory,
which can come before the `mfence` retires, as for `vmovdqa; mfence`
in 5.2) and its event point (5.2: the `mov`, for a `volatile` atomic
store, when it enters the buffer) differ: the commit can come after
the event. Another thread could then make a
`volatile` `seq_cst` load event that reads the old value after the
store's event, which the source forbids (S follows the event order).
With `xchg` the two points are one instruction.

**A fault inside a compare-exchange loop.** The loop computes the
candidate before its `lock cmpxchg`, so for signed `/=` with a runtime
divisor, `idiv` can fault on `INT_MIN / -1` after another thread has
already replaced the sampled value: there is no successful
`cmpxchg` to match, and the sampled entry may no longer be eligible
at the fault. The proof matches such a fault to the source's undefined
behaviour **at the sample**: when the loop's `mov` read the value, that
entry was the latest the RMW could read (an RMW reads the entry just
before its own, 3.4), so the source can take the RMW's value-dependent
`wrong` step there (R12), and everything the target does after that
point, the fault included, is allowed. A fixed-schedule regression
samples `INT_MIN`, lets another thread store 5, and then divides by
-1: the source goes `wrong` at the sample. **Every failed `cmpxchg`
is a sample point too**: it returns the latest value, which is the
next candidate's input, and at that point that entry is the one an RMW
would read, so a fault computing from it is matched to the source's
`wrong` there. A second regression samples 1, loses its first
`cmpxchg` to a store of `INT_MIN`, and faults dividing the returned
`INT_MIN` by -1 after a third thread has replaced and published a safe
value: the source goes `wrong` at the failed `cmpxchg`.

Two consequences for the proof and for interoperation:
- **The barrier is on the store side.** GCC puts the `seq_cst` cost on
  stores and leaves `seq_cst` loads plain. Code from this compiler shares
  atomic objects with GCC-compiled code (PLAN.md, *Foreign code*), so it
  must use the same convention. A compiler that fenced loads instead and
  left stores plain would break SB between the two. The convention goes
  into `docs/PROFILE.md` (PR C1), owned by `lean-verified-asm`, which
  already implements it.
- **A failed `lock cmpxchg` writes.** It writes back the value it read,
  atomically, with the buffer empty, so memory is unchanged and no
  thread can observe the write. The proof maps it to a source read with
  the failure order. Its only visible difference, the need for write
  permission, is restriction 1.2.7.

### 7.2 The proof strategy

*In part B (the next PR in the stack, #149).*

### 7.3 What every optimisation must respect

These obligations are part of step 2. Each is a property of every pass's
simulation proof, not of a particular pass:
- **No invented stores** to memory that is or may become shared,
  including widening a bit-field store or a structure copy over another
  memory location (5.1.2.4 NOTE 19, p37; R9).
- **No movement of shared accesses across a sync event**: in the first
  version, every atomic operation, fence and external call is a full
  barrier to the compiler, which excludes "roach motel" motion into
  critical sections. A later relaxation may move non-atomic accesses
  across some relaxed atomics, but not by looking at the operation's
  order tag alone: a relaxed operation can still carry synchronisation
  through a fence or a release sequence (in `payload = 1;
  atomic_thread_fence(memory_order_release);
  atomic_store_explicit(&flag, 1, memory_order_relaxed)`, an
  acquire load that reads `flag` must see `payload`, 7.17.4p3), so the
  relaxation must preserve the orderings fences and release sequences
  give, and is left for later.
- **Speculative reads** of shared memory are allowed only where the
  memory bridge proves the address mapped and readable. x86-TSO tolerates
  races (5.1.2.4 NOTE 20, p38), but the footprint obligation counts the read,
  so a speculative read must be covered by a source access in the same
  region (7.2); a read whose result is dead gets no exemption, and a
  pass that would introduce one on a path with no source access must
  remove it instead.
- **Atomic operations are never removed, merged or reordered** with each
  other in the first version, even where C would allow it (two adjacent
  relaxed loads of one location).
- Register promotion, GVN of loads, LICM and dead-store elimination of
  **non-atomic, non-`volatile`** shared accesses within a region between
  sync events are allowed. `volatile` accesses keep their events, as
  under the sequential theorems. They are exactly the transformations DRF justifies (5.1.2.4
  NOTE 18, p36).

## 8. Validation

- **Litmus tests of the source machine**, definitions-only, like
  `SemTests*.lean`: the shapes of 3.7, plus the standard's own examples
  (7.17.3p14, p15). An allowed outcome is shown by an explicit execution.
  A forbidden outcome needs all executions, so a small decision
  procedure for finite litmus programs (bounded threads, loop-free
  code with forward branches on loaded values, so 7.17.3p15's
  conditional store and the two-producer row's guarded fence and reads
  keep their guards; an unconditional store would change the
  out-of-thin-air fixture) enumerates them (PR C4d). It is proved **sound and complete
  within its bounds**: every execution it reports is one of the
  machine, and every execution of the machine within the bounds is
  reported, including every eligible schedule, every allowed read and
  every allowed insertion position. Soundness alone would let a dropped
  branch make a forbidden-outcome test pass. Running out of the bounds
  is reported as such, and is never read as "forbidden".
- **The axiomatic transcription and the soundness theorem** (3.1, PR C4e).
- **Fixtures that need a generated generic call** run in one of four
  forms, and each says which: a raw frontend check (the AST, before
  intake), an explicit contract-level fixture (the helper's contract
  applied to a hand-built call), a sized-symbol hardware control, or a
  post-#228 end-to-end test. Before kim-em/lean-c-frontend#228 intake
  refuses every generic call, so the runtime-order load of 3.7, R13's
  source-form generic fixtures and the helper-path and `lean-cc`
  hardware runs are contract-level or sized-symbol fixtures until the
  gate is lifted, and end-to-end tests after.
- **Fixed-schedule `seq_cst` frontier tests** (3.6): thread A does a
  relaxed `x = 1` and then a `seq_cst` fence; thread B, scheduled after
  A's fence, does a `seq_cst` store `x = 2`; a load after joining both
  threads must read 2, never 1 (7.17.3p11: a modification after the
  fence in S is later in the modification order than a store sequenced
  before it). The test fixes the schedule and checks that the machine
  inserts B's store after A's entry, the bound `scF` gives. A second
  schedule uses **two fences and relaxed stores only**: A relaxed-stores
  `x = 1` and does a `seq_cst` fence; B, after A's fence in S, does a
  `seq_cst` fence and then a relaxed store `x = 2`, with nothing
  publishing A's store to B in between. Only the fence-to-fence rule
  of 7.17.3p11 places B's store after A's in the modification order,
  so a load after joining both writers must read 2 (and the test also
  asserts the history's order of the two entries directly); it checks that a relaxed store honours
  the frontier its own thread's fence imported, which the store
  buffering test does not. A third schedule covers the **second** case
  of 7.17.3p11, a `seq_cst` modification before a fence: A does a
  `seq_cst` store `x = 1`; B, after it in S, does a `seq_cst` fence and
  then a relaxed store `x = 2`, again with no read that publishes A's
  entry to B. The test asserts that B's entry follows A's in the
  modification order and that a load after joining both reads 2, which
  a fence that imported only earlier fences' entries would not give. A
  fourth schedule isolates the **read** rule of 7.17.3p10: A
  relaxed-stores `x = 1` and executes a `seq_cst` fence; B, after that
  fence in S, does a `seq_cst` load of `x`, with no other publication;
  the load must not read the initial 0, which catches a load rule that
  honours earlier `seq_cst` stores but ignores the entries the frontier
  took from a fence. A failed-compare-exchange schedule isolates the
  frontier on a CAS's read: A `seq_cst`-stores `x = 1`; B, after that
  store in S, performs a `seq_cst` compare-exchange with `expected = 2`.
  Both entries mismatch, and B's `*expected` must receive 1, never the
  initial 0. It runs on the inline path and on the helper path. A fifth schedule isolates **7.17.3p9**: A
  `seq_cst`-stores `x = 1`; B, after that store in S, executes a
  `seq_cst` fence and then a relaxed load of `x`, with no other
  publication; the load must not read the initial 0, which the p10 test
  (a `seq_cst` load) and the p11 tests (store placement) do not check.
  A sixth schedule isolates the **successful `seq_cst` RMW's read**: A
  relaxed-stores `x = 1` and executes a `seq_cst` fence; B, after that
  fence in S, performs a `seq_cst` exchange of `x` with 2, with A's entry
  not yet published by any read; B must return 1, never the initial 0,
  and its entry must follow A's, which the load, failed-CAS and
  store-placement schedules would not catch if the successful RMW
  alone ignored `scF`.
- **Litmus tests of the TSO model**: the SDM's own examples in its
  *Memory Ordering* section, each with its stated allowed and forbidden
  outcomes, checked by the same kind of enumeration (PR C5b).
- **Hardware litmus runs**: the same shapes compiled by GCC and by
  `lean-cc`, run many times on the pinned bench machine. Every observed
  outcome must be allowed by the model. Run nightly, never on the merge
  path.
- **Mixed-compiler litmus runs**: each thread runs the same compiler,
  either one can pass alone, and an incompatible `seq_cst` convention
  (7.1: the barrier on the store side) shows only when compilers mix. So
  store buffering with `seq_cst` accesses is also run with one thread's
  store compiled by `lean-cc` and its following load by GCC (separate
  functions in separate objects), and the other way round, in every
  combination over the two threads. `r1 == r2 == 0` must never be
  observed. The same is done for message passing with release and
  acquire.
- **Channels are not barriers**: store buffering with `call_once` on
  a completed flag between each thread's relaxed store and load, on the
  TSO model and on the hardware: `r1 == r2 == 0` is allowed and
  observed (2.2). The same with the first `mtx_lock` of a private
  mutex on each thread: **allowed by the model** (D14: the call has no
  `drain`, and distinct mutexes give no channel edge), and never
  observed on the hardware, whose locked instruction forbids it; the
  model over-approximates there, as a trusted target model may. And
  with a recursive re-lock of a mutex each thread already owns:
  allowed. Also with a
  sized `__atomic_load_4` helper call on an independent aligned `int`
  between each thread's inline relaxed store and inline load: allowed. With a
  16-byte helper load there: allowed, on the AVX and `CMPXCHG16B`
  processor the theorem assumes (5.2). The hardware run first checks
  that the processor enumerates both, that the OS has enabled the AVX
  state (OSXSAVE and `XCR0` bits 1 and 2, by `xgetbv`), and that the
  helper took the `vmovdqa` path.
- **Granularity and boundaries**: two threads writing different bytes
  of one `int` through `unsigned char *`, and different elements of an
  `unsigned char` array, both race-free (1.2.11), and both writes
  survive compilation; a callback on a stack slot whose older write is
  still buffered (5.2); a join that reads a payload the child wrote
  just before it ended (5.2); an in-place `realloc` with stores
  pending; a mutex destroyed and re-initialised in place (2.2); store
  buffering through failed `libatomic` compare-exchanges, where
  `r1 == r2 == 0` is forbidden (2.6).
- **Bit-fields (R9)**: two threads write distinct bit-fields of one
  run with no synchronisation, which must race even when the fields
  occupy different bytes; and two fields separated by a zero-width
  bit-field, which must not race. The second is also compiled and run,
  and both writes must survive, which catches a widened store. A third
  fixture shares a storage unit between a bit-field and an ordinary
  member, `struct { unsigned a : 4; unsigned char b; }`, which are
  distinct memory locations (3.14): one thread writes `a` and another
  `b`, with no synchronisation; the source reports no race, the
  emitted store for `a` touches only the byte that holds `a` (checked
  in the assembly), and, compiled and run, both writes survive.
- **Mutation testing** of the machine and the TSO model (PLAN.md,
  *Validation*): drop a rule's premise (the race check, the view bound,
  the empty-buffer premise of locked instructions), and the litmus tests
  must catch it.
- **Cerberus** has a concurrency mode. It may be used only as a black-box
  binary. Whether it covers the fragment, and its exploration bounds,
  are to be checked before relying on it, so it is optional.

The validation items for the threads, the library contracts, exit
processing and the end-to-end runs are in part B.

## 9. The PRs

*In part B (the next PR in the stack, #149).*

## 10. Decisions for Kim

Each item can be read on its own: the question, the options with what
each one costs, the recommendation, and where the document argues it.

**Every item is resolved**: D1, D3–D6 and D9–D11 by Kim on
2026-12-16 via umbrella decision 44; D2, D7, D8, D12, D13 and D15 by
Kim on 2026-12-16 via umbrella decision 43 (follow the pinned
implementation where C17 is loose); D14 by the coordinator's ruling.
Later departures of decision 43's kind (following the pinned
implementation where C17 is loose, and restrictions the pinned glibc
or frontend force) are listed in section 1.2 without a new decision;
architecture questions within the principle of layering on the
sequential semantics go to the coordinator.

- **D1. Which presentation of the C memory model is trusted?**
  (a) The operational machine of section 3 is trusted. An axiomatic
  transcription of C17 5.1.2.4 and 7.17.3–4 sits outside the trusted
  base and is tied to the machine by a proved validation theorem. It fits
  `Behaves`, traces and the open environment unchanged.
  (b) The axiomatic model is trusted. That needs a notion of behaviour
  for sets of events, and values guessed over `Mem`, which
  `Sem.Behaviour` does not have.
  (c) Both are trusted, with a proof that they are equivalent, at the
  cost of two trusted definitions.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Section 3.1.
- **D2. Should the semantics adopt the deliberate departures from C17
  listed in 1.2?** These are: consume read as acquire; no load
  buffering or out-of-thin-air; no store placed before an entry that
  another thread has read; `seq_cst` loads read at or after the
  frontier; `seq_cst` fences order relaxed accesses too; the operators
  on `_Atomic` objects are sequenced like calls (from the atomics PR);
  races are found per byte; `atomic_init` is a relaxed store; runtime
  orders that the frontend makes `seq_cst`, the read of a runtime
  order variable that it drops, and a non-lock-free RMW lowered to a
  helper load and a compare-exchange loop, accesses through a
  zero-size allocation's result, a static `atomic_flag` without
  `ATOMIC_FLAG_INIT` starting clear, and a compare-exchange whose
  `const` `expected` matches being defined. The implementation choice is that
  `atomic_fetch_add` on an atomic pointer adds bytes, as GCC does. The
  restrictions are:
  mixed-size atomics are undefined unless ordered (1.2.6: ordered reuse
  retires the old history; the unordered case is undefined by
  omission), compare-exchange on a read-only
  object is undefined, `atexit` handlers run without the last thread's
  TLS, the end of a lifetime counts as a conflicting access, and
  atomic operations on types that need partial-word or mixed
  `libatomic` paths are refused at intake (1.2.13), a lock-free query whose argument has side effects or races or contains an atomic operation
  is outside the fragment, and overlapping `val` and `ret` buffers of
  the generic exchange are undefined, `thrd_exit` and `pthread_exit` ending the
  thread's automatic objects before its TSS destructors, and a
  test-and-set of an uninitialised automatic `atomic_flag` is
  undefined, and 7.17.3p13 is enforced in its acyclicity reading only
  (D15). A further strengthening binds the runtime instead: a
  stream's lock orders memory as a mutex does (1.2.22). Each strengthening defines more than C17 and binds only
  the compiler, which x86 and the mapping of 7.1 meet. Each restriction
  refuses, or makes undefined, programs C17 defines, except where its
  item classifies it otherwise: the unordered mixed-width case is
  undefined by omission (1.2.6), and overlapping `val` and `ret`
  buffers of the generic exchange concern a GNU builtin C17 does not
  define (1.2.17).
  (a) Accept all of them.
  (b) Model consume, and drop the strengthenings, at a large cost in
  the machine and the proof (dependency tracking, and a model that
  allows load buffering).
  (c) Accept them, but turn chosen restrictions into supported features
  later, each a PR of its own.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 43.* Section 1.2 (items 1–23 at the ruling; items 24 to 27, which follow the pinned runtime, were added later under decision 43's rule for such departures).
- **D3. Who is charged for a data race that involves the environment
  (library or foreign code)?**
  (a) Charge by origin, in both orders. An access the environment makes
  through a call's arguments, through pointers the program gave
  earlier calls, or to state that C17 lets a function race on
  (`strtok`, `rand`) is the program's, and a race with it is undefined
  behaviour (`wrong`). Any other environment access is the
  environment's, and a race with it is a contract violation (`envBad`).
  This follows 7.1.4p5.
  (b) Every race involving the environment is `envBad`. That is
  simpler, but `memset(p)` racing with a read of `*p` would become the
  library's fault, against C17, and `Safe` would not cover it.
  (c) Every such race is undefined. That is also simpler, but it
  charges the units for foreign code's own internal races.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Sections 2.6, 3.3.
- **D4. How do the concurrency theorems relate to the existing
  single-thread statements?**
  (a) Add `ConcRefines`, `ConcNoStuck` and `ConcSafe` alongside
  `Refines`, `NoStuck` and `Safe`, and keep both families for good. The
  concurrent machine has undefined behaviour that the sequential one
  lacks (mixed-size atomics), so a corollary would be weaker than what
  the sequential theorems already say.
  (b) Later derive the sequential statements as corollaries, under
  hypotheses that exclude the concurrent-only undefined behaviour, and
  replace them. That leaves one family, but weaker statements.
  (c) Replace the three statements now by their concurrent versions,
  which stay unproved until PR C7d.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Section 6.1.
- **D5. Where does the x86-TSO target model live?**
  (a) In this repository (`VerifiedCCSpec/Target/X64/Tso.lean`), over
  the unchanged Kraken fork. A footprint theorem about Kraken's step is
  requested from `lean-verified-asm`, and is checked locally per
  instruction until it lands. PLAN.md's "built on the Kraken fork"
  would be reworded to "built on the Kraken fork's semantics".
  (b) In the Kraken fork. That changes `lean-verified-asm`'s scope,
  whose PLAN says TSO is out of scope there.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Section 5.5, and the first request in section 11
  (held unfiled until this design is reviewed).
- **D6. How does the concurrent machine learn which ordinary (non-atomic)
  accesses a sequential step made?** Atomic ones come from
  `AtomicStep`'s labels.
  (a) An access journal in `Mem`, appended to by every read or write of  block contents. The sequential rules do not change, except
  `Red.compoundRead` (C3, 4.1; R14 separately reorders the
  compare-exchange's loads), and contracts
  cannot see it (`Mem.envView` erases it). It is a change to a shared
  definition, so it is its own PR and needs the coordinator's approval.
  (b) A new output of `Step` listing the accesses. That touches every
  rule.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Section 4.1.
- **D7. Does the TSO model assume single-copy atomicity for every
  access of one instruction?**
  (a) Yes: every access of one instruction is one step, with the gap
  for misaligned and wide plain accesses recorded in `docs/TRUST.md`.
  The gap shows only in programs that already race.
  (b) No: split misaligned and wide plain accesses into byte accesses
  in the model, which costs simulation complexity for every such
  access.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 43.* Section 5.4.
- **D8. What does access to a thread-local or automatic object from
  another thread mean?** It is implementation-defined (6.2.4p4–5).
  (a) An ordinary access while the object lives, subject to the race
  rules, as GCC and glibc behave. This needs a `docs/PROFILE.md` entry.
  (b) Undefined, which refuses common programs that pass pointers to
  locals to worker threads.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 43.* Sections 2.3, 2.4.
- **D9. How is the C library's own synchronisation (thread creation and
  join, mutexes, `call_once`, the allocator, stream locks) modelled?**
  (a) Abstract environment channels, `syncRel`/`syncAcq` on keys:
  `thread t`, one key per initialisation of a synchronisation object,
  and per-byte keys for the allocator. Machine barriers are separate
  (`EnvOp.drain`), on the `libatomic` paths that need them;
  synchronisation-object calls are whole-object `objAcc` accesses with
  no barrier (D14).
  The library's internal objects are not program objects (7.1.4p5).
  (b) Atomic operations of the environment on blocks it allocates for
  the purpose. That needs the library's private memory to be blocks of
  the source, and ties every contract to an implementation's
  algorithm.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Includes the coordinator's opaque-but-readable sub-ruling (D14). Section 2.2.
- **D10. What is the source for the synchronisation rules of the
  `pthread_*` functions?** C17 specifies only `thrd_*`, `mtx_*` and
  `cnd_*`.
  (a) Add POSIX.1-2017 (*Memory Synchronization*, 4.12, and the
  `pthread_*` pages) to `docs/SOURCES.md` and write those contracts from
  it. The frontend and the milestone-12 programs use `pthread_*`.
  (b) Write them by analogy with the C17 text, as a recorded premise
  without a source.
  (c) Support only the C17 thread functions in milestone 10, which
  leaves the milestone-12 programs out.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Section 2.2.
- **D11. Is dynamic TLS (units in shared libraries) in milestone 10?**
  (a) No: static TLS only (local-exec and initial-exec, the models
  `docs/PROFILE.md` gives executables). Units in shared libraries come
  later.
  (b) Yes: model `__tls_get_addr` now, with a per-thread TLS map that
  the environment extends on first use, through that call's contract.
  That is a larger source and target change.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 44.* Sections 1.2 (item 9), 2.4.
- **D12. At what granularity are data races detected?**
  (a) Per byte, with bit-field runs as one location (R9). This is a
  strengthening, since writes to different bytes of one `int` through
  character pointers do not race. Two accesses conflict when their
  byte ranges overlap, a notion of the concurrency model's own (it is
  not the sequential `Touch.Same`, which is narrower). It needs no
  effective types, and x86 has byte stores.
  (b) C17's memory locations per scalar object (3.14). That needs
  effective types (6.5p6) in `Mem`, which the semantics does not
  model.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 43.* Section 1.2 (item 11).
- **D13. Is `atomic_init` a non-atomic store, as 7.17.2.2p3 says, or a
  relaxed atomic store, as GCC 11's `<stdatomic.h>` and the frontend
  make it?**
  (a) A relaxed atomic store. This is a strengthening: a program that
  races with its own initialisation becomes defined. It needs no
  frontend change, and GCC-compiled code behaves the same.
  (b) A non-atomic store, as C17 says. That needs requirement R10: the
  frontend has to own `<stdatomic.h>`'s `atomic_init` macro, which is
  the conditional second item of the frontend request in section 11.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 43.* Sections 1.2 (item 12), 3.2, 4.5.
- **D14 (resolved by coordinator ruling). How closely must the library
  contracts follow the pinned glibc's internal paths?**
  (a) Path-exact everywhere: every glibc path's byte spans and locked
  instructions, from disassembly.
  (b) Opaque synchronisation objects whose bytes the program may not
  access at all.
  (c) Opaque synchronisation objects, path-exact `libatomic`.
  *Ruling: the opaque-readable variant of (c).* Each library call on a
  live `mtx_t`, `cnd_t` or `once_flag` is one whole-object `objAcc` per
  object and step (a read where it changes nothing, otherwise an update
  with bytes the environment chooses), atomic for race detection; a
  program read of the bytes is defined and unspecified (not undefined,
  since C17 defines reading any object's bytes through `unsigned
  char`), and races with a concurrent call that updates the object
  (not with a read-only one); a program write is allowed, and a later
  library call before reinitialisation is undefined when the bytes no
  longer match those the environment last wrote (7.1.4p1). Path-specific spans, contended writes and bookkeeping are
  not modelled. The calls carry no `drain` (a barrier the hardware
  might not execute would forbid real executions; a missing one only
  adds target behaviours). `libatomic` stays path-exact. Section 2.2.

- **D15. Which reading of 7.17.3p13 does the machine enforce?** The
  literal "finite sequence of evaluations, each observing the last
  prior assignment" also excludes a dependent independent-reads
  outcome (1.2.2), which the machine allows and x86-TSO never shows.
  (a) The acyclicity reading (sequenced-before ∪ reads-from acyclic),
  as now: the literal reading's extra exclusions become a restriction,
  and the C17 corollary's p13 claim is narrowed to that reading.
  (b) Strengthen the machine to forbid the outcome, for example by
  making stores visible to all other threads at once (multi-copy
  atomicity, as TSO is), at a large cost: relaxed loads could no
  longer read different entries in different threads, which changes
  3.4 throughout.
  (c) Transcribe the literal reading in `C17Exec` and exclude the
  executions it rules out from the corollary by hypothesis.
  *Resolved: (a), Kim, 2026-12-16, via umbrella decision 43.* Nothing in the target can produce the outcome,
  and (a) keeps 3.4 as it is. Section
  1.2 item 2.

## 11. Cross-repository requests (drafts, not filed)

*In part B (the next PR in the stack, #149).*

## 12. Open for implementing PRs

*In part B (the next PR in the stack, #149).*
