# Concurrency: the C11-fragment memory model, x86-TSO and the concurrency theorem

Status: **design note for milestone 10** (PLAN.md, *Milestones* 10;
ledger decision 25: finishing the C semantics includes this milestone).
There is no Lean code yet. The note proposes the source memory model, how
threads enter the open semantics, the target-side shared-memory model,
the theorem statements, the compiler's obligations and a sequence of PRs.
It changes theorem statements (section 6), so it waits for Kim's review.
Every choice that needs a decision is collected in section 10, with
options and a recommendation.

**This is part B of two, and the whole note.** Part A (PR #281) is the
memory model and its mechanisms: section 1 except item 13 of 1.2, the
generic channel definition at the opening of 2.2, sections 3, 4 and 5,
7.1, 7.3, part of section 8, and section 10. Part B (this PR, stacked on
part A) adds item 13 of 1.2, 2.1, the rest of 2.2 (the keys in detail
and the per-function contracts), 2.3 to 2.6, section 6, 7.2, the rest of
section 8, and sections 9, 11 and 12.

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
2. Threads in the open semantics
3. The source memory model: lifting the sequential semantics
4. How the sequential atomics and TLS PRs fit
5. The target side: x86-TSO over Kraken
6. The theorems
7. The compiler's obligations and the proof strategy
8. Validation
9. The PRs
10. Decisions for Kim
11. Cross-repository requests (drafts, not filed)
12. Open for implementing PRs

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
   (restriction, fail-closed at compile time).** On the pinned runtime
   an atomic object takes one indivisible family of paths only in two
   cases (5.2). One is the **exact-width path**, taken when its type
   has size 1, 2, 4, 8 or 16 and alignment at least its size, inline or
   through `__atomic_*_N`. The other is the **lock path**, for a size
   over 16, since no aligned 16-byte word can contain the object. Any
   other type reaches a different path. Such types are those of size 3,
   5, 6, 7 or 9 to 15, and those of a power-of-two size up to 16 with
   smaller alignment, such as a structure of two `char`s or an
   `_Atomic` aggregate that GCC 11 leaves at its base type's alignment.
   They reach the **partial-word** paths, which load and update a
   containing word that may hold other storage, or the **mixed** paths,
   whose load and compare-exchange are not indivisible with respect to
   each other. Making those accesses `wrong` would give a program that
   C17 defines undefined behaviour, and the semantics must never do that
   (decision 72's direction principle). So **`Intake` refuses** every
   atomic operation whose object type is one of these, taking the type
   as written at the operation after any cast. That covers the operators
   and generic functions on an `_Atomic` object, `atomic_init`, and the
   GNU `__atomic` builtins. The refusal is static, because the type
   decides it. **Raw references to the generic helper symbols are
   refused too**: a declaration or call that names `__atomic_load`,
   `__atomic_store`, `__atomic_exchange` or `__atomic_compare_exchange`
   directly, through an `asm` label or through an alias, passes a byte
   count and a `void *`. It could reach a mixed path, such as size 4 at
   offset 7 of a 16-byte-aligned buffer, with no atomic operand type for
   intake to check. The frontend's own lowering of the builtins is the
   only accepted route to them. The pinned frontend lowers a builtin
   to an ordinary external `.call` (`libatomicCall`,
   `CFrontend/Elab/Expr.lean`), which can reuse an existing declaration
   of the symbol. So the call's shape cannot tell a generated call from
   a handwritten one, and the check runs **on the unit before
   lowering**: a declaration whose name or `asm` label is one of those
   symbols, or an `alias` attribute that targets one, is refused there.
   The calls that lowering then generates are the only references left.
   The negative driver fixture declares
   `extern void ld(size_t, void *, void *, int) __asm__("__atomic_load")`
   and calls it, and expects the refusal. Its accepted pair is a unit
   with no such declaration that calls the `__atomic_load` builtin on a
   24-byte structure, which the frontend lowers to a call to the same
   symbol. **Assembly is covered too.** Intake refuses an inline or
   top-level `asm` template that names a generic helper symbol, or that
   defines a symbol alias (`.set`, `.equ`, `.weakref`). The
   linked-image check also rejects any reference to those symbols other
   than the call sites that the compiler records for its own lowered
   calls. It checks the loader's binding of each symbol (its
   `R_X86_64_JUMP_SLOT` in `.rela.plt`) separately, as a validated PLT
   binding and not as a call site. The positive fixture runs through
   the final link. The exact relocation forms are for C4c (section 12). A negative fixture has a supported builtin bring
   in the link reference to `__atomic_load`, and an `asm` template call
   it with size 4 at offset 7 of an aligned buffer, and expects the
   refusal. Whether an access goes to a whole, dedicated block cannot
   be decided at intake, so these types are refused outright. An
   accepted program therefore never reaches a partial-word or mixed
   helper **through a generated helper call or a reference that intake
   can identify**. An indirect call through an environment-supplied
   pointer can reach either path, under the ordinary foreign-call
   contract (2.6). **No generated path touches a byte outside its object**, so
   generated code needs no race exemption for neighbouring bytes:
   every inline atomic instruction of 7.1 (`mov`, `xchg`, the `lock`
   forms, the `cmpxchg` loops, `cmpxchg16b`, the flag's byte `xchg`)
   has the object's width, at an address aligned to it (1.1: sizes 1,
   2, 4, 8 and 16, aligned to their size; 1.4 refuses the rest); the
   accepted sized and generic helper paths (exact-width, and the lock
   path's copy of exactly `size` bytes, 5.2) access exactly the object;
   and the paths that touch neighbouring bytes (partial-word and mixed)
   are reached only by the types this item refuses. An exact-width type's alignment keeps every
   address the program can form without undefined behaviour
   (6.3.2.3p7) on the exact-width path. **The semantics does not check
   that conversion** (an `int *` formed through `void *` from offset 7
   of a byte buffer is unchecked, `docs/C-SEMANTICS.md`, *Alignment*),
   so the check is made at the call, fail-closed: a generated helper
   call of an exact-width type whose address is not aligned to the size
   is `wrong`, since its pointer came from a conversion that 6.3.2.3p7
   makes undefined. A reject fixture makes a runtime-order
   `__atomic_load` through such an `int *` and expects `wrong`. A larger
   object is always on the lock path. **Every generated call or
   identifiable reference to the four generic symbols, whatever its
   size** (the lock path, and the exact-width
   generic calls such as a runtime-order load of an aligned `_Atomic
   int`, 1.2.9), stays refused at intake until
   kim-em/lean-c-frontend#228 reports the lowering's call sites (6.2);
   the sized entry points and the lock-free query do not wait. Reject tests: the driver refuses
   - `atomic_load` on `_Atomic struct { char a[3]; }`;
   - the GNU `__atomic_load` on a three-byte structure of `char`s, with
     and without `_Alignas(4)`, passed as `&s`;
   - `__atomic_store` on a nine-byte structure;
   - `__atomic_exchange` on a structure of two `char`s.

   Each refusal's message names the type's size and alignment. A
   `char[3]` is not a fixture, because the pinned frontend's
   `atomicObjArg` already rejects a pointer to an array. Until kim-em/lean-c-frontend#228 reports
   sites, the accepted controls are inline or sized operations (an
   `__atomic_load_n` on an `int`, `__atomic_load_16` on naturally
   aligned 16-byte ordinary storage); after it, the generic forms join
   them, among them `__atomic_load` on a 24-byte structure (the lock
   path), whose final-link fixture is post-#228; `atomic_store` on a 16-byte
   `_Atomic` structure of alignment 16 joins them after R13 (4.2). 1.4 lists the refusal, and
   supporting odd-size atomics without a dedicated block is open
   (section 12).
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
   follows it (2.2). It binds only the runtime. An execution with a
   `cnd_wait` or `cnd_timedwait` at depth above 1 is outside the C17
   corollary (6.2), because C17 may require the wait to release the
   mutex, and POSIX warns that it may not.
29. **Reinitialising a completed `once_flag` reruns its function
   (follows the pinned runtime).** 7.26.2.1p2 says that `call_once`
   calls `func` "only the first time `call_once` is called with that
   value of `flag`". A program's ordinary write of `ONCE_FLAG_INIT`'s
   bytes to a completed flag, in the same lifetime, does not change the
   pointer, so C17 promises no second call. The pinned glibc calls the
   function again (observed: assigning the value of a separate
   `ONCE_FLAG_INIT` flag after a completed call reruns the
   initialiser). The design follows it (2.2). It binds only the
   runtime. **A second case is the reset during a `thrd_exit`
   unwind**: when an effective call's function ends its thread by
   `thrd_exit` (or `pthread_exit`), the pinned glibc resets the flag
   and wakes the waiters during the unwind (2.2), with no program
   write, and a later `call_once` runs the function again (observed:
   the first thread exits inside its initialiser, and a second
   `call_once` reruns it). Both cases are this one departure: glibc
   resets the flag and the function reruns, against 7.26.2.1p2. An
   execution that takes either reset path is outside the C17
   corollary (6.2); a fresh object at a reused address is not a reset
   and stays in.
30. **A `thrd_exit` from inside a TSS destructor restarts the
   destructor passes (follows the pinned runtime).** 7.26.5.5p3 and
   7.26.1p3 bound the destructor invocations of a thread's termination
   by `TSS_DTOR_ITERATIONS`. On the pinned glibc a `thrd_exit` (or
   `pthread_exit`) called from a destructor starts the passes again, so
   a destructor that re-arms its key runs up to `TSS_DTOR_ITERATIONS`
   more times, and the nested call's result replaces the first
   (observed: a destructor that re-arms its key and calls `thrd_exit(9)`
   on its fourth invocation is invoked four more times, and the join
   returns 9, not the start routine's 7). A destructor that writes a
   counter on each invocation therefore makes memory accesses C17 does
   not have. The design follows the runtime (2.1). It binds only the
   runtime. An execution in which such a `thrd_exit` restarts the
   passes is outside the C17 corollary (6.2).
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

The C library creates threads. `pthread_create(&t, attr, start, arg)` is
an external call, like any other. Its contract (2.6) lets the
environment, during the call, start a new thread whose first action is a
call into the units at `start` with argument `arg`. So:

- a **new environment operation** `EnvOp.spawn (t : TId) (base : Nat)` creates thread
  `t`, whose thread pointer is `base` (2.4), with the environment in control of it and nothing pending. A creation that reserved a place in the thread count (`EnvOp.threadReserve`, 2.2) names the reservation in its `spawn`, which consumes it. `t` is
  fresh: the environment chooses it, as it chooses addresses, and it
  appears in the trace;
- on the new thread, the environment then calls in at the start
  routine's address. This is the existing `Event.callIn fa args ops`,
  now tagged with thread `t`. `CallInTarget` is unchanged: the start
  routine is a function whose address has escaped (it was passed to
  `pthread_create`);
- **a foreign start routine** (separately compiled, run entirely by
  the environment, 2.2) makes no `callIn` and no `retOut`; its
  completion is the environment's: the contract lets the environment
  end the thread after running the destructor phase on it.
  When the thread ends through a compiled callback's `thrd_exit(r)`,
  the result `r` is visible in the tagged trace, and the join delivers
  it, as 7.26.5.6p2 requires. Otherwise `threadEnd` carries no
  result, so **the environment chooses the result at the join**: `thrd_join`'s contract writes to `*res` a value
  of its choice for a foreign worker (the foreign code's return value
  on the target). A thread can be joined only once (7.26.5.6p2, a
  second join is undefined), so choosing at the join is equivalent to
  choosing at the end. A mixed-unit regression has a foreign start
  routine call a compiled callback that calls `thrd_exit(7)`, and
  checks that the join gives 7. A
  mixed-unit test creates a worker whose start routine is a foreign
  function returning 42, joins it, and checks `*res`;
- the start routine's return is `Event.retOut v` on `t`. **The start
  invocation is marked**, as the hosted `main` is (2.1): the contract
  records which `callIn` on `t` is the start routine's, and that one's
  `retOut v` is `thrd_exit(v)` (7.26.5.1p3), so it begins phase 1
  below at once, with `v` as the join result. **The result's type is
  the API's**: a `thrd_create` start routine returns `int`, which
  `thrd_join` writes through `int *res`; a `pthread_create` start
  routine returns `void *`, which `pthread_join` writes through
  `void **`, with the pointer's provenance kept, and `pthread_exit(v)`
  takes a `void *` likewise. **The exit function need not match the
  creation API**, and the pinned glibc converts between them: a
  `pthread_create` worker that calls `thrd_exit(-7)` delivers the
  sign-extended value through `pthread_join`, and a `thrd_create`
  worker that calls `pthread_exit` delivers the low 32 bits of the
  pointer through `thrd_join` (observed). The contract follows those
  conversions (section 12, round 107). The termination phases are shared; the
  result's representation differs, and so do **the destructor-phase
  rules**: the C17 rules below (no `tss_create` from a destructor, no
  use of a key created after the thread began its passes) bind the
  `tss_*` functions only. POSIX has no such restriction, and on the
  pinned glibc a pthread destructor can call `pthread_key_create` and
  `pthread_setspecific`, and the new key's destructor then runs before
  `pthread_join` returns (observed), possibly in the current pass, so
  the contract allows that for the `pthread_key_*` functions and does
  not defer it to a later pass; a POSIX regression checks it, and the
  pass-limit case is in section 12 (round 102). A test returns a heap pointer
  from a pthread worker, joins it, and dereferences the joined result; no other `callIn` on `t`
  may come first, and `threadEnd` comes only after the destructors. A
  return from any other call-in on `t` (a callback) is an ordinary
  return, after which the environment may call in again. A test has a
  start routine set a TSS value with a destructor and return 42, and
  checks that the destructor runs before `threadEnd` and that
  `thrd_join` gives 42. `pthread_exit` is an
  external call that never returns. **Both pthread termination paths
  are `thrd_exit`'s phase 1** (below) before `threadEnd`: the pinned
  `thrd_exit` is a call of `pthread_exit` (at `0x9404d`), so the
  runtime does not tell them apart. **Cleanup handlers are outside the
  POSIX profile**: `pthread_cleanup_push` and `pthread_cleanup_pop`
  are macros that call `__pthread_register_cancel` and
  `__pthread_unregister_cancel` (with a `__sigsetjmp`), which have no
  contract (D10). A missing contract alone would not keep them out,
  since an unspecified external function gets `Contract.any`
  (`VerifiedCCSpec/C/Env.lean`), so **`Intake` refuses them
  explicitly**: a unit that references `__pthread_register_cancel`,
  `__pthread_unregister_cancel`, `__pthread_unwind_next`,
  `pthread_cancel`, `pthread_setcancelstate` or
  `pthread_setcanceltype` is refused by the driver, and is outside the
  fragment; on the pinned glibc such a handler runs during
  `pthread_exit`'s unwind and can still read a local of the frame that
  pushed it (observed), which the early unwind below would not allow. A
  driver test checks that a unit using `pthread_cleanup_push` is
  refused by that `Intake` rule, and another that one calling
  `pthread_cancel` is. **Foreign components are held to the same
  exclusion.** `Intake` sees only the compiled units, but a unit can
  call a foreign wrapper that cancels a worker blocked in
  `pthread_cond_wait`, which the runtime would then unwind and report as
  `PTHREAD_CANCELED`. No contract of `E` has a step that cancels or
  unwinds another thread, so such a foreign component acts outside its
  contract, which the refinement theorem excuses as it does a foreign
  race (2.6); `docs/TRUST.md` records the premise that foreign
  components do not cancel threads or register cleanup handlers. The
  separate-link driver also refuses a foreign object whose undefined
  symbols include any of the six symbols above, and a driver test links
  such a wrapper object and expects the refusal. **The scan also covers
`-fexceptions` cleanup builds**: a C worker that uses
`pthread_cleanup_push` and `pthread_exit`, built by the pinned GCC 11.5
with `-O0 -fexceptions`, references `__gcc_personality_v0`,
`_Unwind_Resume` and `__pthread_cleanup_routine` and none of the six
(observed), and runs its handler during `pthread_exit`'s unwind with no
cancellation; at `-O2 -fexceptions` it references only `pthread_exit`,
since GCC drops the landing pad, and no handler runs on the unwind
(observed). So the scan refuses a foreign object whose undefined symbols
include `__gcc_personality_v0`, `__pthread_cleanup_routine`,
`__pthread_register_cancel`, `__pthread_unregister_cancel` or
`__pthread_unwind_next`, besides the six, and **glibc's legacy
registration entry points** `_pthread_cleanup_push`,
`_pthread_cleanup_pop`, `_pthread_cleanup_push_defer` and
`_pthread_cleanup_pop_restore`, which the pinned `libc.so.6` still
exports: a worker built by the pinned GCC 11.5 at `-O2` that calls
`_pthread_cleanup_push` directly references none of the others, and
`pthread_exit` runs its handler, which reads the worker's local
(observed). `Intake` refuses a unit that references them, as it does
the six. The rejection fixture adds a foreign object with a direct
`_pthread_cleanup_push` reference. It does not refuse
`_Unwind_Resume`, which every exception-enabled C++ object references
(the coordinator's ruling). Driver tests link the `-O0 -fexceptions`
worker and expect the refusal, and the `-O2` build as an accepted
control. **What a static scan cannot see stays a premise** in
`docs/TRUST.md`: a registration reached through `dlsym` or a pointer
built at run time, hand-written assembly that supplies its own unwind
tables, and C++ cleanups (destructors and `catch` blocks) that
`pthread_exit`'s forced unwind runs. `pthread_exit` first ends the
  automatic objects of every frame on the thread's stack (the early
  unwind of 1.2 item 21), then runs the TSS destructors (the
  `pthread_key_create` ones too) while the thread-local objects live;
  a return from the start function has already ended the frames. Tests
  have a pthread worker set a non-null TSS value and end each way, with
  a destructor that reads a thread-local object (defined), and, as for
  `thrd_exit`, one that uses a saved pointer to the worker's local
  (`wrong` after `pthread_exit`). **A `pthread_exit` call from a TSS
  destructor that a `pthread_exit` or a start-routine return invoked
  is undefined** (POSIX.1-2017, `pthread_exit`), so the contract makes
  it `wrong` rather than starting a second unwind; a test calls it
  from such a destructor and expects `wrong`;
- when a thread ends, its remaining automatic objects and its
  thread-local objects die (6.2.4p4: the lifetime of an object of thread
  storage duration is the execution of its thread). Pointers to them
  become indeterminate, as `docs/C-SEMANTICS.md` already treats
  pointers to dead objects;
- **the last thread ends in three phases.** C17's `thrd_exit` first
  runs the thread's TSS destructors (7.26.5.5p2–4), then terminates the
  thread, and "the program terminates normally after the last thread has
  been terminated", as if `exit(EXIT_SUCCESS)` were called at that time
  (7.26.5.5p5; returning from a thread's start function is `thrd_exit`,
  7.26.5.1p3). The semantics keeps the phases apart:
  1. **`thrd_exit` first unwinds the thread's activations**: the
     lifetimes of all its automatic objects end there (each a
     `MemAccess.kill`, 4.1), before any destructor runs, as on the
     pinned glibc, which unwinds the stack first and runs the
     destructors on the freed stack. A return from the start function
     has already ended them, as C17 says; for an explicit `thrd_exit`
     C17 does not (7.26.5.5p2–4 runs the destructors before the thread
     terminates, and 6.2.4p6: calling a function does not end the
     caller's block), so ending them early is **a pinned-runtime
     restriction**, 1.2 item 21. Then the contract lets the environment
     call in the TSS destructors on the thread, as ordinary `callIn`s,
     while its **thread-local** objects live. **A destructor that is
     not in the verified units** (registered by a unit, but defined in
     a separately compiled component) is not a `callIn`, since
     `CallInTarget` requires a definition in the units. It runs entirely
     in the environment, as a foreign start routine does (2.1, below):
     the contract performs its effects as environment operations and
     counts its completion in the pass, with no `callIn`, `retOut` or
     `envBad`. Exit handlers that are foreign are run the same way. A
     mixed-unit test registers a foreign destructor and a foreign
     `atexit` handler, and checks that the pass counts and the exit
     completes. **glibc's C++ thread-local destructor list is outside
     the foreign profile.** `__cxa_thread_atexit_impl` (exported by the
     pinned `libc.so.6`; libstdc++'s `__cxa_thread_atexit`, which C++
     `thread_local` objects with destructors reach, calls it) registers
     a callback that glibc runs at thread exit and at normal process
     exit, outside the TSS passes and the exit handlers: a foreign
     object built by the pinned GCC 11.5 with `-fno-exceptions` that
     registers a compiled callback through it has the callback run
     before the worker's `thrd_join` returns, and before the first
     `atexit` handler at process exit (observed). No phase of the
     termination contracts runs it, and it needs neither cancellation
     nor an unwind, so the cleanup scan does not catch it. The
     separate-link scan therefore also refuses a foreign object whose
     undefined symbols include `__cxa_thread_atexit_impl` or
     `__cxa_thread_atexit`, and `Intake` refuses a unit that references
     them. A registration reached through `dlsym` or a pointer built at
     run time stays a `docs/TRUST.md` premise. Driver tests link a
     `-fno-exceptions` foreign object that calls
     `__cxa_thread_atexit_impl` and one with a C++ `thread_local`
     object with a destructor, and expect both refused. A destructor that uses a
     pointer to one of the thread's former locals uses a dead object,
     which is undefined (6.2.4p2); a test passes such a pointer through
     TSS and expects `wrong`. **The keys are contract
     state**: `tss_create` adds a live key with its destructor, whose
     value is null in every existing and future thread (7.26.6.1p3),
     and, on success, writes the key to `*key` (7.26.6.1p6), an ordinary
     write with origin `prog`; on failure C17 sets `*key` to an
     indeterminate value, a write, while the pinned glibc leaves the
     caller's bytes untouched, and the contract follows glibc: **no
     write, a runtime departure** recorded in `docs/TRUST.md` (an
     unordered read of `*key` races with C17's write but not with
     glibc's). A test exhausts the keys with a preinitialised output and
     checks that its bytes are unchanged; `tss_set` (which may fail, returning `thrd_error`, 7.26.6.4p4; C17
     does not say what the stored value is then, and the contract
     follows the pinned runtime, which leaves it unchanged; the pinned glibc fails the first non-null set of a
     higher-numbered key when its allocation fails, and returns
     `thrd_nomem` rather than C17's `thrd_error`, a status departure
     recorded in `docs/TRUST.md`. That failure also leaves `errno` at
     the failed `calloc`'s `ENOMEM` (observed), a write that the
     contract performs by 2.3's rule, as for the failed `atexit`
     registration. A regression clears `errno`, forces the failure, and
     checks that `errno` is `ENOMEM` and that the rejected value is
     neither returned by `tss_get` nor passed to a destructor)
     sets the calling thread's value for a
     live key, `tss_get` reads it, and `tss_delete` removes the key.
     Using a deleted key is undefined. **Destructor-phase rules**: each
     thread records when it began its destructor passes; `tss_create`
     called from a destructor is undefined (7.26.6.1p5), and a key
     passed to `tss_delete`, `tss_get` or `tss_set` must have been
     created before the calling thread began its destructors
     (7.26.6.2–4), else undefined. A deletion before a thread's passes
     begin means no pass visits that key; **a deletion concurrent with
     another thread's active pass** may or may not prevent an invocation
     that pass has already selected (7.26.6.2p2 leaves the number of
     invocations unspecified), and the contract allows both. Tests: the
     key `tss_create` returns, and an unordered read of `*key` by another
     thread, which races; a key deleted before exit, whose destructor is
     not called; a destructor using a key another thread created after
     the pass began, which goes `wrong`; and a deletion during another
     thread's pass, with either count allowed. For each key with a
     non-null destructor and a non-null value, it first sets the value
     to null and then calls the destructor with the old value
     (7.26.5.5p2), in an unspecified order. If keys with non-null
     destructors and values remain, it repeats the pass, **at most
     `TSS_DTOR_ITERATIONS` passes in all, the first one counted**
     (7.26.5.5p3, 7.26.1p3: the maximum number of invocations; 4 on the
     pinned glibc). **A `thrd_exit` from inside a destructor restarts
     the passes** on the pinned glibc: in a probe, a destructor that
     re-arms its key and calls `thrd_exit(9)` on its fourth invocation
     is invoked four more times, and the join returns 9, not the start
     routine's 7. The cap therefore applies per sequence of passes, and
     the nested `thrd_exit` result replaces the earlier one; the exact
     contract is section 12's (round 106). **The restart is departure
     1.2.30**: 7.26.1p3 and 7.26.5.5p3 bound the destructor invocations
     of the thread's termination, not of each nested `thrd_exit`, and a
     destructor that writes a counter on each invocation makes memory
     accesses C17 does not have. An execution in which a `thrd_exit`
     from inside a destructor restarts the passes is outside the C17
     corollary (6.2, citing 1.2.30). A regression has a destructor
     re-arm its key, count its invocations in a global and call
     `thrd_exit(9)` on its fourth invocation, and checks eight
     invocations, a join result of 9, and that its execution fails the
     6.2 hypothesis. A test's destructor re-arms itself every time and is
     called exactly `TSS_DTOR_ITERATIONS` times; another calls `tss_get`
     before any `tss_set`, on an existing thread and on a newly spawned
     one, and expects null. A test's destructor reads
     its key, which must be null, and sets it again, and the second call
     of the destructor must come before `threadEnd`;
  2. `Event.threadEnd ops` then ends the thread. Its automatic and
     thread-local objects die here (6.2.4p4), the last thread's too;
  3. if it was the last thread, the process is in **exit processing**.
     The count is the runtime's, decremented before `threadEnd`
     (`start_thread` at `0x8b192`), so a thread that decremented it
     earlier may still be between its decrement and its own
     `threadEnd` (until the exit syscall at `0x8b284`) when the count
     reaches zero. That thread stays live: it may finish, with its
     `threadEnd` and join release, while the handlers run, and its TLS
     lives until then. A fixed-schedule test pauses A after its
     decrement, lets B end last, and has a handler join A, which
     returns once A ends. The
     thread's synchronisation state survives `threadEnd`: its clock,
     views and `acqPend` carry over to the handlers, while its
     automatic and thread-local objects are retired. A regression has
     the last thread join a worker that wrote a plain payload, then call
     `thrd_exit`, and an `atexit` handler read the payload without a
     race. In exit processing
     the environment may call in the `atexit` handlers (7.22.4.4p3), on
     the ended thread's identifier with a fresh empty stack and no
     thread-local objects. **The thread a handler creates here whose
     end would leave no thread cannot end** (1.2.24): the contract keeps
     the runtime's thread count, which the ended last thread no longer
     counts in. A thread's end **first lowers the count** (the pinned
     `start_thread` decrements `__nptl_nthreads` at `0x8b192`, before it
     tests for zero), as its own step, apart from `threadEnd`; if that
     takes the count to zero in this exit processing, the thread has no
     `threadEnd` step and blocks forever, so a `thrd_join` of it never
     returns, and the process does not end through it. A thread so
     blocked no longer counts, so a second worker a handler creates
     after it can take the count to zero again and block too. In exit processing entered by
     an `exit` call the calling thread still counts, so such a thread
     ends and its join returns as usual. **That entry's thread may
     still end inside a handler**, by `thrd_exit`. If a later thread end
     then takes the count to zero, 7.26.5.5p5 makes it an implicit
     `exit` call while the first `exit` has not completed. That is a
     second call, undefined by 7.22.4.4p2, and the repeated-exit check
     below charges it by **the origin of the thread whose end makes the
     implicit entry**: `wrong` when that thread runs compiled code (a
     compiled start routine's return), `envBad` when it is a foreign
     worker that ends on its own account, as for an explicit second
     entry. A foreign-worker counterpart of the regression below has a
     compiled `atexit` handler call `thrd_exit` and an independent
     foreign worker then end as the last thread, and expects `envBad`. On the pinned glibc the late thread blocks
     at its end, because the ended thread still holds `__exit_lock`.
     The design does not model that blocking, since the program is
     already undefined. A regression returns from the hosted `main`
     with a worker alive, has an `atexit` handler call `thrd_exit`, and
     has the worker join the initial thread and return, and expects
     `wrong`. A regression creates and joins
     a worker from a handler in both cases: after `exit(0)` the join
     returns (observed: the worker's output, then the handler's), and
     after the last thread's `thrd_exit` the worker's output appears and
     the run then has no further event. A second regression has the
     handler create two workers, the first ending while the second still
     runs, and checks that the first's join returns and the second's
     does not; a third creates one worker, lets it block at its end,
     then creates a second, and checks that the second blocks too. A handler may itself end the process, by
     `_Exit(s)` (7.22.4.5p2: no further handlers run, status `s`),
     `abort`, or `exit` (undefined, 7.22.4.4p2, as now). These are
     external calls, and C4c supplies their terminal contracts (the
     default `Contract.any` would allow any status): `_Exit(s)` ends
     the process with status `s` and runs no handler and no stream
     cleanup, and `abort` ends it abnormally. The regression has a
     handler call `_Exit(7)` with a second handler registered, and
     checks that status 7 is the only outcome and that the second
     handler never runs. **When every handler has
     returned, the streams are cleaned up** (7.22.4.4p4: "all open
     streams with unwritten buffered data are flushed, all open streams
     are closed"): the pinned `exit` calls `_IO_cleanup`, which makes
     **two passes**. The first is `_IO_flush_all` (the call at
     `0x85e57`), so the contract performs the steps of `fflush(NULL)`
     (2.6) on the exiting thread. The second retakes the stream-list
     lock (`0x85e95`) and walks the streams again, taking each
     default-mode stream's lock (`0x85f7a`, skipped for
     `_IO_USER_LOCK`) and, **only for a stream that is buffered and has
     an orientation** (`_mode` nonzero, tested at `0x85efe`: a stream
     that no input or output operation has used yet is skipped), making
     it unbuffered through its `setbuf` operation (the call at
     `0x8604e`), which writes any output buffered since the first pass,
     and releasing the lock (`0x85f30`); it releases the list lock at
     `0x860a6`. So the contract performs a second traversal under
     `streamList`: for each stream on the list at that point (list
     membership, as in the first pass, 2.6), its `syncAcq` and `syncRel` in
     default mode and, between them, for an oriented buffered stream
     only, the output event of its pending bytes and the switch to
     unbuffered output, after which a write by a thread still running is
     written at once. **A pushback area is discarded first, on every
     visited stream**: before its unbuffered and orientation tests (at
     `0x85ef3`), whatever the stream's buffering, `_IO_cleanup` frees
     the stream's backup area and, if the stream is reading from it
     (`_IO_IN_BACKUP`, tested at `0x85f9b`), switches it back to the main
     get area (`0x86078`), so this happens on an already-unbuffered
     stream too, not only before `setbuf`, so the pushed-back bytes are dropped and the
     sync below starts from the main buffer's position, not the logical
     one that counts them (observed: on an already-unbuffered
     `fopencookie` stream, which the first pass did not sync, a later
     read by a second-pass callback returns `b`, not the pushed-back `X`;
     and a first-pass callback reads `b` and
     pushes back `X`, and the second pass's seek callback sees file
     offset 2, not 1). **The switch syncs input first**: the pinned
     `_IO_default_setbuf` calls the stream's sync operation before
     changing the buffer, and for a stream with unread input that sync
     seeks back to the logical position, with the effects of the null
     flush's input sync (2.6: pushed-back characters and buffered input
     dropped, the file repositioned, `errno` written on failure), but
     **without the descriptor condition**: a foreign component's
     `fopencookie` input stream with unread data, which `fflush(NULL)`
     skips for its negative descriptor, has its seek function called
     here (observed). So the second-pass contract performs that sync,
     including the call-in to a foreign seek function and its effects,
     and a regression checks that the seek callback of such a stream runs
     during `exit`, and a variant with a byte pushed back after the
     first pass visited the stream checks the offset the callback sees. **The switch can fail**: the pinned
     `_IO_default_setbuf` first syncs the stream and returns before
     marking it unbuffered when that sync fails (a seek error on an
     input stream, say), so the contract has a failure branch in which
     the stream keeps its buffer and later writes stay buffered.
     Observed with two `fopencookie` input streams whose seek fails: the
     first still had its 8192-byte buffer when the pass visited the
     second, while a successful switch leaves a one-byte buffer. A
     regression makes that failing sync and checks that a later write to
     the stream is not written at once. A stream unoriented when the pass visits it stays
     buffered, so a first write to it after the visit stays in its
     buffer, and is lost at `Event.exit` unless the writer flushes it;
     the pass **makes every stream it visits byte-oriented** (`_mode =
     -1`, the store at `0x85f06`, reached on both paths, after `setbuf`
     too, so a wide-oriented stream becomes byte-oriented) before
     releasing its lock, so after the visit `fwide(stream, 0)` is
     negative and wide output to it fails. Every step of both passes may block on a stream lock, or
     on the list lock, that another thread holds, while the other
     threads keep their steps. Regressions: a worker holds the
     default-mode `stdout` through `flockfile`, with output pending,
     while the last handler returns, and the process does not end until
     the worker's `funlockfile`, and then writes the output; and a
     fixed schedule in which the first pass has visited stream `A` and
     blocks on a later stream `B` that a worker holds, the worker writes
     to `A` and releases `B`, and the bytes written to `A` appear before
     the process ends; and a fixed schedule in which the second pass
     visits a stream `C` that no thread has used, then blocks on a
     stream a worker holds, the worker makes `C`'s first write and
     releases its stream, and the process ends without `C`'s bytes; the
     same schedule has the worker call `fwide(C, 0)` after the visit and
     checks that it is negative, and a variant starts with `C`
     wide-oriented (`fwide(C, 1)` before exit) and checks the same. **Only after that cleanup** does the environment perform `Event.exit 0 ops` (0, as
     for `exit(EXIT_SUCCESS)`; an `exit` call or a return from `main`
     carries its own status, 5.2). The
     handler order is a **live list** (7.22.4.4p3: reverse order of
     registration, "except that a function is called after any
     previously registered functions that had already been called at
     the time it was registered"): the contract keeps the pending
     handlers, a handler registered while exit processing runs goes to
     the front of the pending list, and the next handler called is
     always the front. So with `A` and then `B` registered, and `B`
     registering `C`, the order is `B`, `C`, `A`. A test checks that
     order, and the same holds for an `exit` call (2.1). **Registration
     orders the registrar's memory before the handler** (strengthening
     1.2.27): a successful `atexit` or `at_quick_exit` releases the
     handler list's lock (`__exit_funcs_lock`, the `xchg` at `0x41739`),
     and the exiting thread takes that lock (the `lock cmpxchg` at
     `0x41cf6`) before it selects each handler, and releases it again
     before calling the handler (the `xchg` at `0x41e1a`) and after
     closing registration (the `xchg` at `0x41db9`). So the contract
     performs `syncAcq` and `syncRel` on an `exitFuncs` key in each
     registration, successful or refused, and, on the exiting thread,
     `syncAcq` before selecting each handler, `syncRel` before calling
     it, and, at the cutoff step, a `syncAcq` (the lock is taken before
     the list is found empty, even when no handler was ever selected)
     and a `syncRel`. A regression has a worker write a payload and
     register an `at_quick_exit` handler, then normal exit, with no
     `atexit` handler, reads the payload in the stream cleanup (from a
     foreign stream's callback) with no race. The ordering then runs both
     ways: a handler's earlier writes are ordered before a later
     registration's reads. A fixed-schedule regression has one handler
     write a plain payload and a worker register after the next release
     and then read the payload, with no race, and a variant in which the
     worker's registration comes after the cutoff and fails, and its
     read is still ordered. A
     fixed-schedule regression has a worker make a plain write of a
     payload and register a handler that makes a plain read of it, with
     no join or other synchronisation, while the main thread returns
     from `main`. It expects the handler to read the written value with
     no race, which only the `exitFuncs` edge gives. **Registration
     closes when the list is found empty**: the pinned
     `__run_exit_handlers` sets `__exit_funcs_done` (the store at `0x41db0`) when
     it finds no pending handler, before the stream cleanup, and
     `__new_exitfn` (its test at `0x415c4`) refuses every registration from
     then on. The check is its own step, taken under the handler list's
     lock after the previous handler returns: a registration that comes
     between that return and the check is accepted and its handler runs
     next. So the contract's **cutoff step**, an environment step of the
     exiting thread that finds the pending list empty, closes
     registration; from it on, an `atexit` call on any thread returns
     nonzero and schedules nothing, while a registration before it
     (from a running handler, or from another thread after the last
     handler returned) goes to the front of the list, **unless it fails
     for lack of memory**: the pinned `__new_exitfn` allocates a new
     block of slots when the current one is full, and when that
     `calloc` returns null (the call at `0x4167d`, tested at `0x41688`)
     the registration returns nonzero (7.22.4.2p4, 7.22.4.3p4) with
     nothing queued and registration still open. **That failure writes
     `errno`**: the failed `calloc` sets it to `ENOMEM`, and the
     registration does not restore it (observed: `errno` cleared before
     the call is `ENOMEM` after it). So the contract performs that write
     by 2.3's rule: `tlsPriv` before `errno` is shared, and an ordinary
     write with origin `prog` after. A contract test fails one
     registration that way before the cutoff. It checks that `errno`
     is `ENOMEM`, that the handler never runs, that a later
     registration still succeeds, and that the list is not closed. **The cutoff is
     one flag for both lists**: `quick_exit` runs its handlers through
     the same `__run_exit_handlers`, and `at_quick_exit` reaches the
     same `__new_exitfn` test, so once either exit path has closed
     registration, `atexit` and `at_quick_exit` both return nonzero.
     Regressions: a worker calls `atexit`, and another `at_quick_exit`,
     while the exiting thread is blocked in the stream cleanup on a
     lock the worker held, and both calls return nonzero and neither
     handler runs; and a fixed schedule in which a
     worker registers a handler after the last handler returns and
     before the cutoff step, and that handler runs. A test registers a handler that
     calls `_Exit(7)` and checks that the process ends with status 7
     and that earlier-registered handlers do not run. A
     handler that uses a pointer into the ended thread's TLS uses a
     dead object, which is undefined (6.2.4p2), and a handler that names
     a thread-local variable finds no instance, which is undefined too.
     That is stricter than glibc, which runs the handlers with the last
     thread's TLS still in place. It is a restriction, recorded in
     `docs/C-SEMANTICS.md`.
  A state with no thread and no exit processing never arises, so a
  process whose threads have all finished is not stuck. The validation
  tests (8) end the last thread through `thrd_exit` with a TSS
  destructor and an `atexit` handler registered, and check the order of
  the call-ins and that the handler cannot reach the thread's TLS;
- **`exit` on any thread starts exit processing on that thread, and
  the other threads keep running until the terminal event.** 7.22.4.4p3
  runs the `atexit` handlers first, then flushes and closes the
  streams (p4), and only then returns control to the host
  environment (p5); nothing in 7.22.4.4 stops the other threads
  before that, and the pinned glibc does not. So the exiting thread's
  `exit` call stays pending while the environment calls in the
  handlers on it, other threads take steps meanwhile, and the
  terminal `Event.exit s ops` (`State.halted`) stops every thread at
  once. A handler that signals a worker through an atomic and waits
  for its acknowledgement then completes, as it does on the pinned
  runtime. **Returning from `main` is still `exit`** (5.1.2.2.3: "a
  return from the initial call to the main function is equivalent to
  calling the exit function with the value returned"). The closed
  wrappers do that conversion today (`C.MainDef`); the open machines
  see only a `retOut`. The call that is converted is **the hosted
  invocation of `main`**, not the first call into the units: a foreign
  `main` can call an exported function, and startup code can call a
  compiled callback before `main`. So the startup contract
  (`__libc_start_main`'s) makes a call-in to the unit symbol `main` on
  the initial thread, that call-in is marked in the thread's state on
  both sides, and the contract answers its `retOut`, and only its, by
  starting exit processing with the returned status. When `main` is
  foreign there is no such call-in and nothing is converted. **Exit
  processing that a foreign `main`'s return starts still sets the
  machine's `exiting` mode.** The startup contract's step that begins
  exit processing for a foreign return is an environment step. Like
  the converted return, it sets `exiting` to `normal` before it calls
  in any `atexit` handler. So a compiled handler that then calls
  `exit` makes a second call, `wrong` by the repeated-exit check below.
  A regression has a foreign `main` register a compiled handler that
  calls `exit`, return, and expect `wrong`. **A foreign component's own
  call of `exit` sets the mode too**: its contract's step that begins
  exit processing is an environment step of the calling thread, and it
  sets `exiting` to `normal` before it calls in any handler, as for a
  foreign return. A regression has a foreign `main` register a compiled
  handler that calls `exit`, then call `exit` itself, and expects
  `wrong`. Tests:
  `main` returns while a worker is live, and an `atexit` handler
  signals the worker through an atomic and waits for its
  acknowledgement, which must arrive, before the terminal event; no
  `threadEnd` is emitted for the initial thread; and a callback called
  in by the startup code before `main` returns normally, without
  starting exit processing. **Exit processing is tracked at process
  scope**, whichever way it starts: an `exit` call, the return from the
  hosted `main`, or the end of the last thread. **The repeated-exit
  check is new**: `VerifiedCCSpec/C/Env.lean` has no built-in `exit`
  contract (`EnvSpec.contract` defaults to `Contract.any`, and
  `C/Closed.lean` uses whatever contract is supplied), and a trace has
  no `extCall "exit"` for the two implicit entries anyway. So the
  concurrent machine itself, not a contract, enforces it, whatever
  contract `E` supplies for `exit`, and keeps an
  `exiting` mode at process scope, `normal` (set by all three) or
  `quick` (set by `quick_exit`), and 7.22.4.4p2 and 7.22.4.7p2 are
  checked against it: calling `exit` more than once, or `quick_exit`
  more than once, or one of them in addition to the other, is
  undefined behaviour, charged by **who makes the second entry**: a
  call from a compiled unit is the program's (`wrong`), and a call by a
  foreign component on its own account is the environment's (`envBad`,
  so `Safe` is not lost to a foreign contract violation). A test has a
  foreign worker call `exit` while another thread runs exit handlers,
  and expects `envBad`. Tests call `exit` from a
  worker and from an `atexit` handler while an implicit exit's
  handlers run, call `quick_exit` from a worker while normal exit
  handlers run, and call `exit` from an `at_quick_exit` handler, and
  expect `wrong` each time. **A valid `quick_exit(s)`** runs the
  `at_quick_exit` handlers, a live list of its own like `exit`'s
  (7.22.4.7p3: reverse order of registration, except that a handler
  registered during processing runs after those already called), runs no `atexit` handler, and then ends the process as
  `_Exit(s)` does (7.22.4.7p2–4); the other threads keep running until
  that terminal event, as for `exit`. A test registers two
  `at_quick_exit` handlers and one `atexit` handler, calls
  `quick_exit(3)`, and checks the order, that the `atexit` handler did
  not run, and status 3; another has handler B register C while
  `quick_exit` runs, with A then B registered, and checks the order B,
  C, A;
- **a thread the environment runs on its own** (a foreign worker, or any
  thread with nothing pending, between call-ins) can act on shared
  memory without a pending call. The sequential `envStep` needs a
  pending external call (`C/Step.lean`). The concurrent machine adds
  **`envTop`**: on a thread whose environment is in control with
  nothing pending, the environment performs `Event.envStep ops`, as
  `E.topLevel` allows (2.5), with the operations of 2.6, releases and
  acquires included. Threads interleave between such steps. So a
  foreign worker can publish a release, let a compiled worker observe it
  and respond, and read the response, all before its next call-in or
  its `threadEnd`. **The environment may also run such a thread
  silently**: `envTop` has a silent form, a step with no event that
  needs no permission from the contract, as the sequential
  `Step.envIdle` does for a pending call (computing for a while is never
  a contract violation), and `Tso.lts`, which does not take `E`, has
  the same unguarded rule, so a foreign worker that loops
  forever (`for (;;) {}`) with nothing pending is a silent divergence,
  not a trace with invented `envStep` events. The target has the same
  rule (5.2), so the run in which `main` starts such a worker and calls
  `thrd_exit` is a silent divergence on both sides; a regression runs
  it, with no join and no other thread that could take the silent
  steps instead. That keeps the
  separately linked foreign components of PLAN.md's *Separate
  compilation* in scope with their own threads. A validation test (8)
  runs that exchange.

The environment thereby keeps every choice the C library makes: thread
identifiers, the order of thread start-up, scheduling, and when a joined
thread is reported as finished.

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
- `obj g`, for one initialisation of a synchronisation object (a
  mutex, a once-flag, a condition variable). The generation `g` is
  fresh at each initialisation: `mtx_init`, and the first use of a
  statically initialised object. `mtx_destroy` retires it. The
  contract keeps, in its history, the current generation of the object
  at each address, on both sides alike, **tied to the block that holds
  it**: when that block's lifetime ends, the entry is invalidated, so a
  new object at the same address (an automatic `once_flag` initialised
  with `ONCE_FLAG_INIT` in the slot of a completed one from an earlier
  invocation) starts a new generation, runs its own initialiser, and
  inherits no completion or release. **The response check sees the
  generation through the object's bytes**, on both sides: block exits
  and the `ONCE_FLAG_INIT` initialisation can both be silent, so the
  call history and the ABI arguments of a repeat on the same flag and of
  a call on a fresh flag at the same address are the same. What differs
  is the flag's representation, which every call reads by its `objAcc`
  (D14): a fresh flag holds `ONCE_FLAG_INIT`'s bytes, and one whose call
  completed holds the bytes the environment last wrote, which differ
  from them in the pinned glibc's encoding. The contract's
  `Contract.allowed` therefore takes the bytes its `objAcc` read, and a
  call whose **claim** reads a fresh object's initial representation
  runs the initialiser as the effective call, with no completion.
  **The claim is exclusive in the contract's state, not in the bytes**,
  and its `objAcc` stays opaque and has no `drain` (D14). The pinned
  glibc claims the flag with `lock cmpxchg` (`0x90419`) and completes
  it with a plain `movl` (`0x904bf`) that may still be buffered. The
  model gives neither a barrier, so another thread's call can read
  `ONCE_FLAG_INIT`'s bytes from a live flag whose generation an
  earlier call has already claimed. Those bytes are then stale: the
  program write that put them there is earlier in the flag's
  modification order than the environment's last update at that
  address, which the reader does not yet see. Initial bytes mean a
  fresh object only when the write that produced them follows that
  update in the modification order (a new object's initialisation, or
  the reset below). Otherwise the call continues the current
  generation, which its history marks as claimed, and it cannot be
  the effective call. **The response check identifies the write that
  supplied the bytes**, not only their values, and needs no drain for
  it. Bytes alone cannot do this, so the label of a `call_once`'s
  `objAcc` carries a flag, `fresh : Bool`, which each machine's rule
  computes from its own state. **Across lifetimes**, if the
  environment's last update at that address was to a block whose
  lifetime has ended, the flag is `true`. The source keys histories by
  block (3.2), so the new object's writes and the old completion are in
  different modification orders, and only this rule relates them. On
  the target, which orders writes by address, the old updates precede
  the new initialisation in memory, so the same value results.
  **Within one lifetime**, the flag says whether the write that
  supplied the bytes follows, in the flag's modification order, the
  environment's last update at that address in the contract's history.
  On the source, the supplying write is the history entry read. On the
  target, it is the thread's own buffered store or the write in memory.
  Writes in memory are ordered by when they reached it, and an update
  still in some thread's buffer follows every write in memory.
  `Contract.allowed` reads the flag from the operation, and both
  machines compute the same flag for matching executions, so the labels
  agree. A fresh object at a reused slot always gets `fresh = true`:
  the old generation's updates happen before the old block's end and
  before the new `ONCE_FLAG_INIT` write (otherwise the later access is a
  lifetime violation), so by write-write coherence (5.1.2.4p23) they
  precede it. Stale bytes always get `fresh = false`, because their
  write precedes an update that the reader does not see yet. So a call made after the effective call
  returned, while the completion store is still buffered, waits like a
  call made during the effective call. It acquires the completion
  once its view includes the completion and never runs the
  initialiser a second time. **Such a call's race-checked `objAcc` comes
  after that `syncAcq`**, as on the completed path: while the
  generation it continues is claimed or completed in the contract's
  history, its reads of the flag are retries with no race check, as a
  waiter's are. Otherwise a call made after the completion would race with the
  flag's `ONCE_FLAG_INIT` write whenever the completion is its only
  ordering with that write, though 7.26.2.1p2 makes the completion
  synchronise with it. A fixed-schedule test makes the second
  call after the first returns, before the first thread's buffer
  drains, and checks that the initialiser runs once and that the
  second call returns with the completion acquired. Its variant uses an
  automatic flag whose address the first thread publishes with a
  relaxed store **before its call** (after the flag's initialisation),
  and schedules the second thread's call after the first returns but
  before the completion drains: a publication after the call would
  queue behind the completion store on the target, so the second
  thread could not see the pointer while the completion is still
  buffered. The completion is then the second thread's only ordering
  with the flag's initialisation, and the test expects no race. A second variant publishes the automatic flag's address from
  inside the initialiser and makes the second call before the first
  returns, and expects no race either.
  **A reset is the other way
  back to it**: an initialiser that ends its thread makes the
  environment restore the initial bytes in the same live block (the
  unwind rule below), with waiters pending on that generation. The
  contract tells the two apart by the `fresh` flag. With `fresh =
  false` the call continues that generation, whether it is completed,
  claimed, or reset with its waiters, who retry in it. With
  `fresh = true` the initial bytes are a fresh object, a new
  generation. A fresh object after a reset holds the same bytes as the
  reset; the two differ only in the waiters, which cannot outlive the
  old block without using a dead object (undefined), so both readings
  give the same behaviour, and the source's block-tied entry is the
  reference. The waiter-retry test below also checks that both machines
  keep the reset flag in one generation. A fixed-placement test calls a
  function twice whose automatic flag lands in the same slot, and
  checks that the initialiser runs twice; another repeats `call_once`
  on one flag within one lifetime and checks that it runs once.
  **Freshness survives an ordinary write.** A program's ordinary write
  to a `once_flag` clears its atomic history (3.2), so within one
  lifetime the supplying write of the next `call_once` may not be in
  the flag's modification order. The contract then judges freshness
  against its own generation instead: bytes equal to the current
  generation's (a same-value write, or a restore of the completed
  bytes) continue that generation with `fresh = false`, so the
  redundant write leaves no trace in the labels. **A program write of
  `ONCE_FLAG_INIT` bytes is a reinitialisation**, told apart from stale
  initial bytes by its write: the supplying write is the program's
  ordinary write, not the environment's history. Over a completed
  generation with no waiter left, and ordered after its completion, it
  starts a new generation (`fresh = true`), so the next `call_once` runs
  the initialiser again, as the pinned glibc does (departure 1.2.29; observed:
  assigning the value of a separate `ONCE_FLAG_INIT` flag after a
  completed call reruns the initialiser). Over a claimed generation, or
  unordered with the completion, it is a representation mismatch
  (item 3 above) and `wrong`, and so are any other bytes. **A reset
  while a waiter of the completed generation has not yet returned is
  race-checked first**, before the reload rule is used: ordering the
  reset after the completion does not order it with the waiter's flag
  accesses (its `objAcc` reads, item 1 below), since the waiter's
  acquire of the completion gives its read and the reset only a common
  predecessor, and no edge can order the reset after a read of a call
  that has not returned. So such a reset races with the waiter and
  goes to `wrong` (3.3), as an ordinary write concurrent with
  `call_once` on the same flag is a race in C17. The reload rule (the
  pinned `__pthread_once_slow` loops from the futex wake back to the
  flag load at `0x903ea`, so a woken waiter rereads the flag) is then
  never reached by a defined program, and the contract need not follow
  it. Fixed-schedule tests cover both schedules, a reset after the
  waiter's reload and one between its wake and its reload, and each
  expects `wrong`; a control orders the reset after the waiter's
  return (it signals the resetting thread with a release store, which
  the resetter acquires) and expects the rerun of 1.2.29. Tests restore
  a completed flag's bytes with an ordinary write and check that the
  initialiser does not run again, and assign a fresh `ONCE_FLAG_INIT`
  flag's value after a completed call and check that it does, and an
  unordered reinitialisation and one over a claimed generation, which
  are a mismatch. The rerun departs from 7.26.2.1p2 (1.2.29), and
  docs/C-SEMANTICS.md records it as a departure. So a mutex destroyed and
  initialised again in the same storage, without the C object's
  lifetime ending, has a new key, and inherits none of the old
  initialisation's releases. The same holds for a new mutex at the
  address of a dead one. A test destroys and re-initialises a mutex in
  place and checks that a lock after it orders nothing the old mutex
  protected. **Synchronisation objects are opaque and readable** (D14, a
coordinator ruling). For a live `mtx_t`, `cnd_t` or `once_flag`:
  1. **every library call on the object** (`mtx_init`, `mtx_lock`,
     `mtx_trylock`, `mtx_timedlock`, `mtx_unlock`, `mtx_destroy`,
     `cnd_init`, `cnd_wait`, `cnd_timedwait`, `cnd_signal`,
     `cnd_broadcast`, `cnd_destroy`, `call_once`) makes one
     **synchronisation-object access** `EnvOp.objAcc a n k` over the
     object's whole size `n`, on each object it acts on, in each of its
     steps (`cnd_wait` acts on the condition variable and the mutex, in
     two steps, below). Its kind `k` is a read where the call
     changes nothing (`call_once` on a completed flag, and `cnd_signal`
     or `cnd_broadcast` with no waiter, which 7.26.3.4p2 and 7.26.3.1p2
     make do nothing and the pinned glibc leaves after reading the
     waiter count; a regression signals and broadcasts a condition
     variable with no waiter while another thread reads its
     representation unordered, and expects no race, which an update
     would make `wrong`), and otherwise
     an update that writes bytes the environment chooses (the library's
     representation). **Initialisation is the exception**: `mtx_init`
     and `cnd_init` write the whole object with an ordinary, non-atomic
     write (origin `prog`), as an assignment would, so an unordered
     first use races with it. Every other call's access is atomic for race detection, 7.26.4p1 ("For
     purposes of determining the existence of a data race, lock and
     unlock operations behave as atomic operations"), and for
     `call_once`, whose concurrent calls on one flag must not race
     (7.26.2.1p2). Updates make a history like any atomic object's. It
     implies no ordering, which is the channels', and no barrier
     (above). On the target, an update goes through the thread's
     buffer;
  2. **a program read of the object's bytes** (through `unsigned
     char`) is defined and returns whatever the environment last
     wrote, an unspecified value, not undefined behaviour. A plain
     read concurrent with a library call that updates the object
     races, since the call writes the whole object; one concurrent with
     a read-only call (`call_once` on a completed flag) does not, since
     neither writes (5.1.2.4p4). That is 7.1.4's reading: the library
     accesses the object through its argument, and its representation
     is unspecified;
  3. **a program write to the bytes of a live object** is allowed,
     but a later library call on it, before it is initialised again,
     is the program's undefined behaviour (`wrong`): the call's
     precondition is that the bytes are those the environment last
     wrote (contracts see `Mem` through `envView`). **"Last wrote" is
     relative to the calling thread's view**: a whole-object update by
     another thread's call may still be buffered, or not yet visible to
     this thread, when this call reads the object (two `cnd_signal`
     calls on one condition variable with no edge between the
     signallers, say). So the check accepts any representation that
     one of the environment's updates of the current generation wrote
     and that no program write visible to the thread has replaced;
     only bytes no such update wrote are a mismatch. A test runs the
     two-signaller schedule without a drain and expects no `wrong`.
     **Only a representation mismatch is rejected**: a store of the same value,
     or a write followed by restoring the old bytes, leaves an object
     the library cannot tell apart from the one it wrote, and the call
     is defined. That is 7.1.4p1 (an
     argument with an invalid value), since C17 gives a mutex no
     meaning other than the one `mtx_init` gives it, and not a
     departure;
  4. **initialisation by the program**: a `once_flag` set by
     `ONCE_FLAG_INIT` is an ordinary write, and its first `call_once`
     starts its generation.
  So a mutex initialised by `mtx_init` and published with a relaxed
  store races with another thread's first lock, and does not with a
  release/acquire hand-off; an automatic `once_flag` published with a
  relaxed store races with another thread's `call_once` through the
  pointer. Tests: both publications, each relaxed and with a
  release/acquire hand-off; a read of a mutex's bytes after `mtx_lock`
  on one thread, which the source allows to see any bytes; an
  unordered read of the bytes during another thread's lock, which
  races; a read of a completed `once_flag`'s bytes concurrent with a
  `call_once` on it, which does not race; a program write of different
  bytes to a live mutex followed by `mtx_lock`, which goes `wrong`; and
  a write of the same bytes followed by `mtx_lock`, which is defined. `cnd_destroy`'s precondition is
  7.26.3.2p2's (no thread is still blocked on the condition variable),
  not that every wait call has returned: a woken waiter's use of it
  ends at its wake-up (below), so a destroy after a broadcast by a
  thread that still holds the mutex is defined and returns; a test
  checks that. A glibc path's own spans, contended
  writes and bookkeeping are not modelled: the whole-object access
  covers them, and the coordinator's ruling D14 settles findings about
  them;
- `exitFuncs` and `streamList`, one each per process, for the
  exit-handler list (2.1) and the stream list (2.6). They are
  constructors of their own in C2e's `Key`, so they cannot coincide
  with another key; a stream's own state uses `obj g` with the stream's
  generation (2.6), like a mutex's;
- `byte a g`, for the allocator, by address and **deallocation
  generation** (below). Ordering across lifetimes is the allocator's
  purpose (7.22.3p2), so these keys survive the objects. Each
  deallocation of byte `a` releases a fresh generation `g`, and an
  allocation acquires the key of the byte's last deallocation only, so
  every allocator key has exactly one release, and an acquire takes
  only what 7.22.3p2 gives: the last deallocation, not older ones,
  which need not happen before it (a region freed by A, allocated by B,
  passed to C with relaxed atomics only and freed by C, orders C's free
  before D's allocation but not A's).

The contracts use them like this:
- `thrd_create`'s **completion** synchronizes with the start of the new
  thread (7.26.5.1p2). The completion is not the caller-visible return.
  The contract performs it in `envStep`s while the call is still
  pending (C/Step.lean's `envStep`): the write of the thread identifier
  through the `thrd_t *` argument, the thread-count increment (below)
  and `spawn t` are separate steps, in that order, and other threads may
  step between them. **Failures differ by
  when they happen**: the pinned `pthread_create` stores through the
  output pointer (at `0x8b8ea`) before it calls `create_thread` (at
  `0x8b9c2`). So an early failure (no stack, say) writes nothing and,
  on the pinned glibc, returns `thrd_error` (observed: with an 8 MiB
  `RLIMIT_AS`, `thrd_create` returns `thrd_error` and leaves `*thr`'s
  bytes as they were), where 7.26.5.1p4 gives `thrd_nomem` when no
  memory could be allocated for the thread; the contract follows the
  runtime, a status departure recorded in `docs/TRUST.md` with the
  `tss_set` one. **That failure also writes `errno`**: the failed
  stack mapping leaves `ENOMEM` in it (observed: a cleared `errno` is
  `ENOMEM` after the call), so the contract performs that write by
  2.3's rule (`tlsPriv` before `errno` is shared, an ordinary write
  with origin `prog` after). A test checks the status, the unchanged
  handle and `errno` together, and a variant shares `errno` and
  expects the race with a peer's unordered read. A
  late failure (the clone fails) has made the ordinary write to
  `*thr`, with origin `prog`, and spawns nothing. **A creation counts
  in the thread count while it is pending.** The pinned
  `pthread_create` increments `__nptl_nthreads` (`0x8b8ee`) after the
  handle write and before the clone, and a late failure decrements it
  (`0x8bcea`). So the contract's count rises at its own step after the
  handle write, and falls again at the late failure's step. Other
  threads may step in between, and an end in that window sees the
  higher count (2.1's exit-time rule). A success keeps the increment
  for the new thread. An early failure never touches the count. An
  exit-time test has the ended last thread's handler create a worker
  and then make a late-failing `thrd_create`. With the worker's end
  scheduled between the increment and the decrement, the worker ends
  and the handler's join of it returns. With the end after the
  decrement, the worker blocks. A test makes a late
  failure while another thread reads the handle's storage without
  synchronisation, and expects the race. **The model's `TId`
  and the C handle are different things.** `spawn` takes a fresh `TId`
  every time, so no clock record or `thread t` release of an old thread
  is ever inherited. The value written to `*thr` is a handle the
  contract chooses, and the library may reuse a handle once its thread
  has terminated and been joined or detached (7.26.5.1p2). The
  contract's history keeps a map from each live handle to its `TId`,
  **seeded at startup with the initial thread's handle**, so
  `thrd_current()` identifies it before any creation (7.26.5.2p2; a
  contract test checks that the handle `thrd_current()` returns before
  the first `thrd_create` resolves, in the contract's map, to the
  initial thread's `TId`, which reflexivity of `thrd_equal` alone would
  not show);
  `thrd_join`, `thrd_detach`, `thrd_equal` and `thrd_current` resolve
  the handle through it. **A foreign component's spawn registers its
  handle too**: a foreign factory that creates a joinable worker and
  returns its handle makes, in the same response, the `spawn` of the
  new `TId` and an environment operation that installs the handle in
  the map (`EnvOp.threadHandle h t`), so a compiled caller's join
  resolves it and acquires the worker's end release. **Every `spawn`
  counts in the runtime's thread count**: the count rises at the
  `spawn` itself when no named creation contract's pending step has
  already raised it for that thread (a foreign factory's spawn), and
  at that step otherwise, so a named creation is not counted twice.
  **A foreign creation counts while it is pending too**: a foreign
  wrapper's `pthread_create` makes the same pending-count transitions
  as the named contract (the count rises before its clone, and falls
  again at a late failure). **Two environment operations carry them**,
  shared by both machines (C2e): `EnvOp.threadReserve r` raises the
  count and opens reservation `r`; `EnvOp.spawn` of a reserved creation
  names `r` and consumes it, so the count is not raised twice; and
  `EnvOp.threadCancel r` closes `r` and lowers the count at a late
  failure. Each is its own environment step, so other threads,
  including a worker's end, can step between the reservation and the
  spawn or the cancellation. The named contract makes the same
  operations at its count steps, and a foreign wrapper's response makes
  them in the same order,
  so during last-thread exit processing a handler-created worker can
  end while a foreign creation is pending, and be joined, as on the
  pinned glibc. The late-failure regression has a foreign-wrapper
  variant. A
  regression has the initial thread call `thrd_exit` while a
  factory-created worker still runs, and checks that exit processing
  waits for the worker. A mixed-unit test
  has a foreign factory return a worker's `pthread_t`, the worker write
  a payload, and a compiled thread join it and read the payload with no
  race. `thrd_join` and `thrd_detach` on a handle
  whose thread was detached are the program's undefined behaviour
  (7.26.5.6p2, 7.26.5.3p2: the thread "shall not have been previously
  detached or joined"), whether or not it still runs; a test joins a
  live detached worker and expects `wrong`, not a wait. Detachment is tracked apart from retirement:
  `thrd_detach` marks the entry detached, and an entry is retired, so
  its handle may be reused, only when its thread has ended **and** has
  been joined or detached. **A foreign join or detach updates the
  ledger too**: a foreign component's successful `pthread_join` or
  `pthread_detach` of a handle in the map makes an environment
  operation in its response, `EnvOp.threadJoined h` or
  `EnvOp.threadDetached h` (C2e), which marks the entry as the named
  contracts do, so the entry can retire and its handle be reused. A
  mixed-unit test has a unit create a worker, a foreign wrapper join
  it, and the next creation reuse its `pthread_t`, and checks that the
  new handle resolves to the new `TId`. **The last thread's entry outlives its
  `threadEnd` until exit processing finishes**, joined or detached:
  its `atexit` handlers run on that thread (2.1), so `thrd_current()`
  in a handler resolves to it, while it still counts as ended (and, if
  detached, a `thrd_join` or `thrd_detach` of it is still undefined),
  and its handle is not reused before `Event.exit`. **Lookup is kept,
  join readiness is not** (1.2.25): its `threadEnd` release is not
  offered to joins during that exit processing, so a `thrd_join` of
  it, by a worker a handler creates, blocks and never returns before
  `Event.exit`. A regression has a handler create a worker that joins
  the original thread, and checks that the join does not return and
  the process still exits with status 0 once the handler returns. Observed: an initial
  thread that detaches itself and calls `thrd_exit` runs a handler in
  which `thrd_current()` is `thrd_equal` to the handle it saved; a
  regression checks that. Tests: two successive create-and-join
  cycles in which the contract returns the same handle, the second
  join acquiring only the second thread's end; and a detached worker
  that compares `thrd_current()` with its own handle while it is still
  running, which must be equal. **`spawn t` gives
  the new thread the creating thread's snapshot at that point as its
  initial clock and views**, so everything that happens before the
  completion happens before the child's first action, whatever it is:
  a `callIn` to compiled code, or foreign work by `envTop` (2.1) that
  never calls in. On the target, `spawn` drains the creating thread's
  buffer first (5.2), a premise about thread creation (the `clone`
  path), recorded in `docs/TRUST.md` with the thread-end premise. The
  child's first `callIn` can come any time after that, before or after
  the parent's `extRet`. So a trace in which the child
  enters compiled code, and makes `volatile` or I/O events, before
  `thrd_create` returns to its caller is a trace of the semantics, as
  it is of the hardware. The `extRet` itself has no memory operations.
  A validation test (8) checks such an early-start trace on both sides.
  `pthread_create` gets a contract of the same shape. Its
  synchronisation rule comes from POSIX.1-2017, a recorded source since
  decision D10 (`docs/SOURCES.md`): XBD 4.12, *Memory Synchronization*,
  lists `pthread_create()` among the functions that synchronise memory,
  and the `pthread_create` page (XSH) gives the handle write and the
  start of the new thread. **Its `attr` argument seeds the handle's state**:
  attribute objects are opaque contract objects as in D14
  (`pthread_attr_init` makes one with the default, joinable detach
  state, `pthread_attr_setdetachstate` records `PTHREAD_CREATE_JOINABLE`
  or `PTHREAD_CREATE_DETACHED`, `pthread_attr_destroy` ends it), and a
  thread created with `PTHREAD_CREATE_DETACHED` starts detached, as
  after a `pthread_detach`: a join of it is undefined, and its handle
  may be reused once it ends. A null `attr` is the default. The other
  attribute setters (stack size, scheduling, and the rest) are outside
  the profile and refused by `Intake`, as the cancellation calls are.
  **A foreign attribute object with them is outside the contract**: a
  unit's `pthread_create` with a `pthread_attr_t` that a foreign
  component configured beyond the detach state (`pthread_attr_setstack`
  and the rest) is `envBad`, as for mutex attributes, since the target
  model has no `spawn` on a caller-supplied stack; a test passes a
  foreign `pthread_attr_setstack` object and expects `envBad`.
  **The process-wide defaults are glibc's initial ones.** A null
  `attr`, and `thrd_create`, use the defaults that
  `pthread_setattr_default_np` installs, while `pthread_attr_init`
  still returns the joinable default (observed on the pinned glibc:
  after setting a detached default, both `pthread_create(..., NULL,
  ...)` and `thrd_create` start detached workers, and a fresh
  attribute object is joinable). The contracts assume the initial
  defaults, so `Intake` refuses a unit that references
  `pthread_setattr_default_np`, and the separate-link scan (above)
  refuses a foreign object whose undefined symbols include it; a call
  reached through `dlsym` stays a `docs/TRUST.md` premise. Driver tests
  link a foreign wrapper that sets a detached default and expect the
  refusal, and refuse a unit that calls it. A
  test creates a worker detached with no later detach call, checks
  that a join of it goes `wrong`, and that its handle can be reused
  after it ends;
- `threadEnd` performs `syncRel` on `thread t`, and `thrd_join`
  performs `syncAcq` on it, including that release, before a
  successful return. **A failed join** (`thrd_error`, as for a
  self-join) acquires nothing and does not wait for the thread; the
  pinned C wrapper still stores through a non-null `res` before it
  checks the status (`thrd_join` at `0x9408d`), so that path has an
  ordinary write to `*res` with origin `prog` and an unspecified value.
  A test makes a self-join with a non-null `res` and checks the write's
  access, not its value.
  A successful join with a non-null `res` then writes the joined
  thread's result code to `*res` (7.26.5.6p2), an ordinary write with
  origin `prog`, after the acquire; with `res` null it writes nothing.
  The result code is the one passed to `thrd_exit` or returned by the
  start function, distinct from the join's own status. Tests join a
  thread that returns 42 (`*res` is 42, the status `thrd_success`) and
  join with `res` null;
- `mtx_unlock` and `mtx_lock` use the mutex's current `obj` key, the lock
  acquiring every release so far. **A successful lock, and a wait's
  relock, makes its race-checked `objAcc` after its `syncAcq`**, so an
  initialisation that reaches the locker only through an earlier
  unlock (7.26.4.3p2) is ordered before the access; a waiting
  attempt's internal reads are retries with no race check. **A
  `mtx_trylock` that returns `thrd_busy` is a completed call**, and its
  test of the held mutex is a race-checked whole-object read, with no
  acquire and no drain. A test has A initialise and lock a mutex,
  publish its address with a relaxed store, and B `mtx_trylock` it
  while A holds it, and expects the race with the initialisation. A test has A
  initialise, lock and unlock a mutex, then publish its address with a
  relaxed store, and B lock it, and expects no race; the existing
  relaxed-publication test, with no unlock before the publication,
  still races. The generation records the mutex's
  **type** from `mtx_init` (`mtx_plain`, `mtx_timed`, with or without
  `mtx_recursive`). Any other `type` value violates 7.26.4.2p2 ("shall
  have one of the following values"), which is undefined (4p2), and the
  contract makes it `wrong`, although the pinned glibc accepts it
  (observed: `mtx_init(&m, 64)` returns `thrd_success`); a test checks
  that call. With a valid type: `mtx_timedlock` on a mutex without `mtx_timed` is
  undefined (7.26.4.4p2: the mutex "shall support timeout"), even when
  it is free and no deadline is read; a test calls it on an uncontended
  plain mutex. `mtx_destroy` while a thread is blocked waiting for the
  mutex is undefined (7.26.4.1p2: "No threads can be blocked waiting
  for the mutex"); a fixed-schedule test blocks one thread in
  `mtx_lock` and then destroys the mutex from another. **Ownership and
  depth are contract state** of the generation: its owner (a `TId`, or none) and, for an
  `mtx_recursive` mutex, its depth. A lock succeeds only when the mutex
  has no owner, or is recursive and owned by the caller (depth + 1);
  otherwise it blocks, and `mtx_trylock` returns `thrd_busy`. **A
  blocked `mtx_timedlock` has a second way out**, as `cnd_timedwait`
  has: once the environment's `TIME_UTC` time has reached the deadline
  it read from `*ts`, the contract may complete the call with
  `thrd_timedout` (7.26.4.4p2–3), with no `syncAcq` and no change of
  owner or depth, even if the owner never unlocks. A fixed-schedule
  test holds the mutex on one thread, lets the other's timed lock pass
  its deadline, and checks the result, the unchanged owner and the
  absence of an acquire. **A malformed deadline is an error even when
  the mutex is held**: on the pinned glibc, with another thread holding
  a valid `mtx_timed` mutex, `mtx_timedlock` with `tv_nsec` equal to
  1000000000 returns `thrd_error` at once (observed, after 0 ms, with a
  deadline ten seconds ahead), as 7.26.4.4p3 allows ("`thrd_error` if
  the request could not be honored"). The deadline is checked only on
  the path that would wait: a recursive mutex already owned by the
  caller is relocked whatever `*ts` holds (observed: `thrd_success`
  with `tv_nsec` equal to 10⁹, and two unlocks then free it), while a
  non-recursive one owned by the caller gives `thrd_error` at once
  (observed). So when the mutex is owned by another thread, or is
  non-recursive and owned by the caller, and `*ts` has `tv_nsec` outside
  [0, 10⁹), the contract completes the call with `thrd_error`, with no
  `syncAcq`, no change of owner or depth, and no wait; a recursive
  owner's call succeeds with depth + 1, **except at the recursion
  limit**, where the pinned glibc's timed-lock path returns `EAGAIN`,
  which `mtx_timedlock` maps to `thrd_error`, with no change of depth,
  as for `mtx_lock` and `mtx_trylock` (below); the limit's contract test
  covers `mtx_timedlock` too. A fixed-schedule regression
  holds the mutex on one thread and makes that call on another, and a
  second relocks an owned `mtx_timed | mtx_recursive` mutex with that
  deadline and checks the success and that two unlocks are needed
  before another thread's `mtx_trylock` succeeds.
  `mtx_trylock` may also return `thrd_busy` **spuriously** on a free
  mutex (7.26.4.5p3), with no channel acquire and no change of owner;
  the contract allows it, and a test checks that a busy result on a
  free mutex is permitted and acquires nothing. An unlock
  by a thread that is not the owner is the program's undefined
  behaviour (7.26.4.6p2: the mutex "shall be locked by the calling
  thread"); an unlock decrements the depth, and only the one that
  reaches zero clears the owner. A non-recursive mutex locked again by
  its owner with `mtx_lock` is undefined too (7.26.4.3p2: "If the mutex
  is non-recursive, it shall not be locked by the calling thread");
  `mtx_trylock` by its owner is not, and returns `thrd_busy` without
  acquiring (7.26.4.5p2–3), which a test checks. On a **recursive**
  mutex the owner's `mtx_trylock` succeeds and adds a level (depth + 1),
  by the ownership rule above, **unless the depth is at its limit**:
  at `UINT_MAX` levels the pinned glibc's recursive lock and trylock
  return `EAGAIN` (`0x8f5eb`, `0x8f900`), which the C wrappers map to
  `thrd_error`, with no change of owner or depth (a contract test starts
  at the limit and checks `thrd_error` for `mtx_lock` and `mtx_trylock`);
  otherwise it behaves as the pinned glibc does (observed: two
  `mtx_trylock` calls after `mtx_lock` on an `mtx_plain | mtx_recursive`
  mutex both return `thrd_success`); a test checks that, and that three
  unlocks are then needed before another thread's `mtx_trylock`
  succeeds. The unlock and
  relock of a condition wait are such transitions, so a wait on a mutex
  the caller does not own is undefined as well (7.26.3.6p2). **A wait
  entered at depth greater than one does not hand off the mutex**
  (1.2.28). The pinned glibc's wait unlocks through
  `__pthread_mutex_unlock_usercnt`, which on a recursive mutex only
  drops one level while the depth stays above zero, and its relock adds
  the level back for the same owner. So at depth `d > 1` the wait's
  first step makes its `objAcc` updates of the condition variable and
  the mutex and sets the depth to `d − 1`, keeping the owner, with no
  `syncRel`. Its relock step restores depth `d` with no `syncAcq`.
  Every other thread's lock attempt fails or waits for the whole wait.
  A fixed-schedule test enters `cnd_timedwait` at depth 2 and lets it
  time out. It checks that a peer's `mtx_trylock` during the wait
  returns `thrd_busy`, and that two unlocks after the return both
  succeed. Its depth-one control checks that the peer's `mtx_trylock`
  succeeds (observed on the pinned runtime: `thrd_busy` at depth 2 and
  `thrd_success` at depth 1). A
  fixed-schedule test locks a recursive mutex twice, unlocks once, and
  checks that another thread's `mtx_trylock` returns `thrd_busy`. Once-initialisation (`call_once`,
  7.26.2.1p2: "completion of an effective call … synchronizes with all
  subsequent calls" with the same flag) uses the flag's `obj` key. A
  call that finds the flag set acquires the completion. **On that
  path the acquire comes first**: the list is `syncAcq` on the flag's
  key, then the `objAcc` read, so the read is race-checked with the
  joined clock. The contract knows from its history that the
  generation is completed, and adds no drain. So if A initialises an
  automatic flag, completes `call_once` on it, and publishes its
  address with a relaxed store, a call by B through that pointer does
  not race with A's `ONCE_FLAG_INIT` write, which happens before A's
  completion. A test checks that case. It is separate from the
  unsynchronised first use, whose `objAcc` comes first and races with
  the initialisation (above). **Timed calls
  read the caller's deadline**: `cnd_timedwait` and `mtx_timedlock` read
  `*ts`, an ordinary read with origin `prog`, on the paths that use
  it (7.26.3.5p2, 7.26.4.4p2), so another thread changing
  `ts->tv_nsec` without synchronisation races with the call
  (5.1.2.4p35); a test checks that for each. A call that
  arrives **while the effective call is still running** waits, and
  acquires the completion before it returns: its contract is an
  unchecked read that finds the generation claimed, a wait, then
  `syncAcq` on the flag's key, including the completion's release, and
  then its race-checked `objAcc` (above). **An initialiser that ends its thread** (by
  `thrd_exit`) does not complete the flag, and the flag's initialiser
  can then be called a second time, which is a **runtime departure**,
  the second case of 1.2.29:
  7.26.2.1p2 says `func` is called exactly once, and the completion
  clause governs only the synchronisation. The contract follows the
  pinned glibc, and `docs/TRUST.md` records the departure: glibc resets it and wakes
  the waiters **during `thrd_exit`'s unwind, before the TSS destructors
  run** (phase 1 of 2.1), so `thrd_exit` makes an `objAcc` update of the
  flag, and no `syncRel` on its key, before it calls in the
  destructors. **The reset also comes before the frame that holds the
  flag is retired.** The unwind reaches `call_once`'s cleanup handler
  before it leaves the frames outside it, and an automatic flag of an
  outer frame is still live then. So in phase 1, the reset precedes the
  retirement of every automatic block of frames that enclose the
  `call_once`, and a waiter retries from the
  start, possibly as the effective caller, with no completion acquire.
  A test has the first thread exit inside its initialiser, joins it,
  and checks that a second `call_once` runs the initialiser; another
  has a TSS destructor of the exiting thread wait for an atomic
  acknowledgement that a second thread sends after its own `call_once`
  on the flag returns, which must complete. An automatic-flag variant
  has a worker pass its local `once_flag` to `call_once` and its
  initialiser call `thrd_exit`. It checks that the reset makes no
  dead-object access, and that the joiner receives the worker's
  result. A
  scheduled test has the second
  caller enter before the initialiser finishes, and read the
  initialiser's non-atomic payload after it returns, without a race;
- **`cnd_broadcast` wakes every waiter registered before it**
  (7.26.3.1p2: it "unblocks all of the threads that are blocked on the
  condition variable"): the contract's history marks every registered
  waiter woken. A fixed-schedule test registers two waiters, allows no
  spurious wake-ups, broadcasts, and checks that both return, so a
  broadcast implemented as one signal fails it;
- **condition variables do not synchronise by themselves.** C17 gives
  `cnd_signal` and `cnd_broadcast` no synchronizes-with edge, and
  `cnd_wait` unlocks the mutex, blocks until it is woken, and locks the
  mutex again before it returns, and it may also be "unblocked due to
  an unspecified reason" (7.26.3.6p2, and 7.26.3.5p2 for
  `cnd_timedwait`). `cnd_timedwait` has a third way out: the wait
  expires at its `TIME_UTC` deadline with no signal, and the call
  still locks the mutex again before it returns `thrd_timedout`
  (7.26.3.5p2–3), so that branch performs the same `syncAcq` on the
  mutex. **A malformed deadline fails before the wait**: on the pinned
  glibc, `cnd_timedwait` with `tv_nsec` outside `[0, 1000000000)`
  returns `thrd_error` with the mutex still held (observed: the caller
  can then unlock it), registering no waiter and releasing nothing; the
  contract has that path (its `*ts` read, then the error, with no
  `syncRel`, no wait and no `syncAcq`), and a regression checks the
  status and that the caller still owns the mutex. A test lets an unsignalled timed wait expire after another
  thread has locked and unlocked the mutex, and checks that the waiter
  acquires that unlock. The unlock and the entry into the wait are one
  atomic action (7.26.3.6p2: "atomically unlocks the mutex … and
  blocks"). So the contract of `cnd_wait` has two steps. The first is
  one `envStep` that performs the waiter's initial whole-object
  `objAcc` of the condition variable, **then**, when the wait is
  entered at depth one, the mutex's `syncRel` (the unlock; at a
  greater depth there is no `syncRel`, above), and registers the thread as a waiter in the contract's
  history, with no step of another thread between them. The access
  comes before the release so that a broadcaster that later locks the
  mutex has it ordered before its destroy and `free`; recorded after
  the release, it would make the broadcast, destroy and free regression
  below a lifetime violation. **A woken waiter's use of the condition variable ends at its
  wake-up**: the waking call (`cnd_signal`, `cnd_broadcast`, or the
  environment for a spurious or timed-out wake-up) removes the
  waiter's registration within its own `objAcc` update of the
  condition variable, and the waiter's later steps access only the
  mutex. So once a broadcast has returned, **no waiter that the
  broadcast woke** accesses the condition variable again. A waiter
  that woke independently (a timeout or a spurious wake-up) made its
  own `objAcc` at that wake-up, on its own thread. C17 lets a thread
  that holds the mutex destroy the condition variable then, because
  that waiter is no longer blocked on it (7.26.3.2p2), so the waiter's
  access must not make the destruction undefined (decision 72). The same holds for a woken
  waiter's initial access when the broadcaster did not take the mutex
  after it: nothing else orders it before the destroy. **So
  `cnd_destroy` acquires every waiter's accesses of the condition
  variable** through its `obj g` channel: a waiter's initial `objAcc`
  and an independent wake-up's `objAcc` each end with a `syncRel` on
  that key, and the destroy waits for the wake-up accesses still due
  and makes its `objAcc` after the matching `syncAcq`. The pinned
  glibc's destroy waits in the same way for the waiters' references to
  the object to drop before it returns. That edge is not a C17 witness
  (6.2). So every waiter's use of the condition variable is ordered
  before a destroy that returns, and a thread that still holds the
  mutex can destroy and free it (7.26.3.2p2: no thread is blocked on it)
  without a race or a dead-object access. A test broadcasts, destroys and frees
  the condition variable, then unlocks the mutex, and checks that the
  waiter returns from `cnd_wait`; another lets a timed waiter time out
  after the broadcaster has locked the mutex and before it broadcasts,
  destroys and frees, and expects the destroy to return, no `wrong` and
  no race, and the waiter to return `thrd_timedout` once the mutex is
  unlocked. A third broadcasts without taking the mutex after the
  waiter entered its wait, then destroys and frees, and expects no
  `wrong` and no race. The second, after a wake-up, is
  the relock before the return: the `syncAcq` on the mutex for a wait
  entered at depth one, and only the restored depth, with no
  `syncAcq`, for one entered deeper (above). Both steps access the mutex too
  (the unlock's and the relock's `objAcc` updates), and the timed
  wait's timeout branch has the relock. A regression has a waiter lock the
  mutex, publish a release flag, and enter `cnd_wait`; a second thread
  acquires the flag and reads the mutex's bytes, which races with the
  wait's unlock (it is ordered after the original lock only). A
  `cnd_signal` made after the waiter was registered wakes it (or
  another waiter), so a signaler that takes the mutex just released and
  signals at once cannot lose the wake-up. A contract test checks this
  case. The wake-up is a scheduling fact with no channel. A thread that
  writes a plain predicate without holding the mutex and then signals
  gives the waiter no ordering, and the waiter's read of the predicate
  races, as in C17;
- **every deallocation releases, every allocation acquires, byte by
  byte.** An allocator can split a freed region and return part of it
  at another base address, so a channel keyed by the region's base
  would miss 7.22.3p2's edge. The allocator's channels are therefore
  keyed by byte address. `free`, and `realloc` when it deallocates the
  old object (7.22.3.5p2: the old object is deallocated, whether or not
  the new one is at the same address), perform `syncRel` on the channel
  of every byte of the old region. `malloc`, `calloc`, `realloc` and
  `aligned_alloc`, when they return a region, perform `syncAcq` on the
  channel of every byte of it. **The acquire is, for each byte, the
  release of that byte's last deallocation** (its generation's key,
  above): a reuse without it is the environment's violation, and one
  that acquires an older generation as well is not allowed either. A
  regression has A write a payload, a separate live object, and free a
  region, B allocate it and pass the pointer to C with relaxed atomics,
  C free it, and D allocate it and read A's payload, which must race.
  **The payloads of these allocator regressions are separate live
  objects**, here and in the `realloc` examples below: a read through
  the new allocation is of a fresh block (2.2), which cannot race with
  the old block's writes, so it would not tell a missing allocator edge
  from an indeterminate value or a lifetime verdict. A negative contract test
  reuses a subrange and leaves that release out. A `realloc` both
  releases the old region and acquires the new one, in place or not. A
  litmus test reuses a subrange of a freed region at a different base
  address (3.7). **The allocation contracts also check alignment**:
  `EnvOps.alloc` creates blocks with alignment 1, while 7.22.3p1
  makes a successful result suitably aligned for any object with a
  fundamental alignment, so the contracts of `malloc`, `calloc` and
  `realloc` (whether it moves or not) require a returned base that is
  a multiple of `_Alignof(max_align_t)` (16 on the profile), and that of
  `aligned_alloc` one that is also a multiple of its `alignment`
  argument when that is a power of two; a misaligned result is the
  environment's violation, which a negative contract test checks.
  **The size need not be a multiple of the alignment**: C17's
  7.22.3.1p2 (after DR 460) requires a null result only for an
  unsupported alignment, and the pinned glibc returns a non-null,
  suitably aligned pointer for `aligned_alloc(64, 65)` (observed), which
  the contract allows; a regression checks it. **An unsupported
  `aligned_alloc` alignment is a runtime departure.**
  Every valid alignment is a power of two (6.2.8p4), and 7.22.3.1p2
  makes `aligned_alloc` with an alignment the implementation does not
  support fail with a null pointer. The pinned glibc (2.34) does not:
  it rounds a non-power-of-two alignment up to the next power of two
  (observed: `aligned_alloc(24, 96)` and `aligned_alloc(3, 96)` return
  non-null, the first at an address divisible by 32 but not 24). The
  contract follows glibc, requiring for such an argument a base that
  is a multiple of the next power of two and of 16, and the departure
  is recorded in `docs/TRUST.md` with the others (6.2). It changes the call's
  ordering as well as its result. A success can reuse storage that
  another thread freed, and its allocator acquire then orders that
  thread's earlier writes. C17 gives no such edge, because the call
  must fail and there is no allocation to witness 7.22.3p2. So an
  execution that relies on the edge is outside the C17 corollary (6.2).
  The same holds at the other end: storage such a call returned, once
  freed, gives a release that C17 has no allocation for, so a later
  allocation's acquire of it is not a witness either.
  **Accesses through such a result are outside it too**: the
  pinned runtime can return fresh storage from `aligned_alloc(24, 96)`
  and the caller can write through it with no allocator edge, but C17
  requires null (7.22.3.1p2), so the C17 execution has no allocated
  object for that write. An execution that accesses storage returned
  by such a call is outside the C17 corollary (6.2). One that makes
  such a call is covered, as a memory-model execution, only when it
  **both** never accesses the returned storage **and** relies on no
  allocator edge the call enabled, and its result is not
  certified (3.1). Tests: `aligned_alloc(24, 96)` succeeds with a 32-aligned
  base under the contract, and `aligned_alloc(32, 96)` with a base not
  divisible by 32 is the environment's violation. **The deallocation arguments are
  the program's obligation**: 7.22.3.3p2 and 7.22.3.5p3 make `free` and
  `realloc` of a pointer that is not null and was not returned by a
  memory management function, or whose space was already deallocated,
  undefined. The contracts check the argument before their operation
  list, against the **ledger of live `malloc`-compatible allocations**:
  the ones the named contracts returned, and the ones a foreign
  allocator call registers there (`EnvOp.mallocBlock b`, made by a
  foreign component whose response returns a block it obtained from
  `malloc`, so a compiled caller may free it, as 7.22.3.3p2 allows
  across any boundary). A block made by a generic `EnvOp.alloc` is not
  in the ledger unless so registered. A mixed-unit test has a foreign
  factory return a live `malloc` block and a compiled caller free it,
  defined; the same with an unregistered `EnvOp.alloc` block is
  `wrong`. `free(NULL)` is a
  no-op with no release, an argument that is neither null nor the base
  of a live allocated block is `wrong` (the program's UB, not
  `Mem.EnvBadOps.freeBad`, which charges a bad operation of the
  environment's own), and only a valid argument reaches the lifetime
  end and the release. Tests: `free(p + 1)`, a double `free`, and a
  `realloc` of a freed pointer go `wrong`, and `free(NULL)` performs no
  `syncRel`. **A successful `free` reads and restores `errno`**: the
  pinned `__libc_free`, for a non-null argument, saves `errno` (at
  `0x9b882`) and writes it back (at `0x9b8d3` or `0x9b91a`). Keeping its
  value is still an access, so the contract performs that read and
  write by 2.3's rule (`tlsPriv` before `errno` is shared, ordinary
  accesses with origin `prog` after), and an unordered peer read of a
  shared `errno` races with it; `free(NULL)` makes no such access. A
  regression shares `errno` and checks the race for `free(p)` and its
  absence for `free(NULL)`.

  **`realloc` keeps the old contents** (7.22.3.5p2: "the contents of the
  new object shall be the same as that of the old object prior to
  deallocation, up to the lesser of the new and old sizes"). The new
  object is a new block, even at the same address, and an in-place
  result (7.22.3.5p4: the new object may have the same address) cannot
  be allocated while the old block lives, since `EnvOps.alloc` checks
  `Mem.ValidAddr`. The channel operations and the block bookkeeping are
  separate, so that the call acquires before it releases, as one call
  that 7.22.3p2 orders after the previous deallocation of the new
  region and before the next allocation of the old one. The contract
  performs, in one list:
  1. `syncAcq` on every byte of the new region **that comes from free
     storage**, on its last deallocation's key: each deallocation's
     release is acquired by the next allocation of the byte only, once.
     In place, the bytes the new region shares with the old block were
     allocated to the old block, whose allocation already acquired
     their last deallocation, so they acquire nothing again; only the
     bytes by which the region grows do. A regression has A write a
     payload and free a region, B allocate it and pass the pointer to C
     with relaxed atomics, and C `realloc` it in place and read the
     payload, which must still race;
  2. `EnvOp.readRep old n`: a **representation-preserving read** of
     the `n` = least of the two sizes bytes of the old block, with
     origin `prog`, into the acting thread's **copy register** (registers are numbered; one is used here);
  3. the end of the old block's lifetime (1.2.10), as bookkeeping;
  4. the allocation of the new block, at the old address or elsewhere,
     as bookkeeping;
  5. `EnvOp.writeRep new n`: a **representation-preserving write** of
     the copy register into the new block, with origin `prog`;
  6. `syncRel` on every byte of the old region.
  So in the three-thread chain where A writes a payload and frees X, B
  moves Y into X with `realloc`, and C obtains Y from `malloc` and reads
  the payload, C's acquire of Y's release includes what B acquired from
  A's free, and the read does not race. A test runs that chain.
  **The bytes are not in the trace.** The labels carry only the address
  and the length, so the source's and the target's labels are equal and
  `Refines` applies unchanged. The copy register is state of each side:
  in the source it holds abstract bytes (`List AByte`, pointer
  fragments with their source block identities and indeterminate bytes
  included, as `Red.memcpy` reads them); on the target it holds the
  concrete bytes, and steps 2 and 5 are a byte copy. A label with the
  abstract bytes in it could not be matched, since the target cannot
  name a source block. Tests read the preserved prefix, a pointer stored in it
  included, after a moved and after an in-place `realloc`. Race records are
  kept per block (3.2), and a new allocation is a new block. So two
  objects at one address never race with each other, and the channel
  supplies the edges that 7.22.3p2 gives to *other* memory.

  **`realloc(p, 0)`** is implementation-defined (7.22.3p1 for a zero
  size; 7.22.3.5p3: "If size is zero and memory for the new object is
  not allocated, it is implementation-defined whether the old object is
  deallocated"). glibc returns a null pointer and frees `p`. The
  contract does exactly that: the end of the old block's lifetime and
  `syncRel` on every byte of the old region, with no `syncAcq`, no
  `readRep` and no `writeRep`, and the result is null. It also makes
  `free`'s `errno` read and write: the pinned `__libc_realloc` frees
  the block by calling `__libc_free` (`0x9bcdb`), which saves and
  restores `errno` as above, so the contract performs them by 2.3's
  rule. This is for a
  non-null `p`. `realloc(NULL, 0)` is `malloc(0)` (7.22.3.5p3), which
  on glibc returns a unique non-null pointer: the allocation path,
  with its `syncAcq`, and a block that may not be used to access an
  object (7.22.3p1) but may be freed. `EnvOps.alloc` requires a
  positive size, and a block of size 0 would let two live results
  share an address under `Mem.ValidAddr`, make `free` by address
  ambiguous, and leave the per-byte acquire empty. So **a successful
  zero-size request reserves a block of one byte**, for identity and for the
  allocator's channels, as for `malloc(0)` itself. An access through
  the result is then defined in the semantics, where 7.22.3p1 forbids
  it ("the returned pointer shall not be used to access an object"):
  a strengthening (1.2 item 19) that restricts only the environment,
  which must back the byte with memory it does not hand out elsewhere
  while the block lives (glibc's smallest chunk has usable space).
  The C17 corollary (3.1) excludes executions with such an access.
  **A zero-size request may also fail**: if glibc cannot allocate its
  minimum chunk, `malloc(0)`, and `realloc(NULL, 0)` through the same
  path, return null (7.22.3p1, 7.22.3.5p3), with no block created and
  no region acquired. **A failed allocation writes `errno`**: the pinned
  glibc sets it to `ENOMEM` for a failed allocation, and to `EINVAL` when
  `aligned_alloc` rejects an alignment above `SIZE_MAX / 2 + 1`, which no
  power of two it could round to fits (observed: `aligned_alloc(SIZE_MAX,
  96)` returns null with `EINVAL`, while `aligned_alloc(2^63, 96)` returns
  null with `ENOMEM`); the contract distinguishes the two, and a
  regression checks both (`ENOMEM` observed for `malloc(SIZE_MAX)` and
  `realloc(p, SIZE_MAX)`, which return null and change a cleared
  `errno` to `ENOMEM`), so every allocation failure path, `calloc` and
  `aligned_alloc` included, performs the `errno` write as 2.3 requires:
  a `tlsPriv` write before `errno` is shared, and an ordinary write of
  the shared block with origin `prog` after. The contract allows that
  outcome; a test makes the allocation fail and checks the null result
  and `ENOMEM` in `errno` with no acquire, apart
  from `realloc(p, 0)` with a non-null `p`, which frees the old block
  on this runtime (above). Tests: two
  simultaneously live `malloc(0)` results are distinct and both
  freeable, `aligned_alloc(64, 0)` returns a non-null pointer that is
  64-byte aligned and can be freed, and a `malloc(0)` that reuses a freed region acquires its
  last deallocation. A test has thread A
  write a separate plain payload and then call `realloc(p, 0)`, checks
  the null result, and has thread C obtain the region from `malloc` and
  then read the payload: that read is race-free only through the
  release of the zero-size branch, so a contract that omits it fails
  the test. A variant shares `errno` and has a peer read it without
  ordering, and expects the race with `realloc(p, 0)`'s `errno` access.
  A second test checks that a later access through `p` is a
  use after its lifetime (`wrong`), and a third frees the result of
  `realloc(NULL, 0)` without dereferencing it. This goes into `docs/PROFILE.md` with the other
  implementation-defined choices (PR C1).

The `pthread_*` contracts are written from **POSIX.1-2017** (decision
D10, resolved (a)): its *Memory Synchronization* section (XBD 4.12) and
the function pages of the calls the profile supports
(`pthread_create`, `pthread_join`, `pthread_detach`, `pthread_exit`,
`pthread_mutex_*`, `pthread_cond_*` (process-private only: `Intake`
refuses `pthread_condattr_setpshared` and taking its address, a POSIX
completeness gap, and a unit's use of a condition variable or
attribute object that a foreign component made process-shared is
`envBad`, since another process's signal is outside the waiter
registry; tests cover both; **and with the default clock only**:
`Intake` refuses `pthread_condattr_setclock` and taking its address,
and a unit's wait on a condition variable that a foreign component
configured with another clock, or initialised from such an attribute
object, is `envBad`, since the timed-wait rule measures the deadline in
the default clock, `CLOCK_REALTIME`, the epoch of `TIME_UTC`; a test
gives a foreign `CLOCK_MONOTONIC` condition variable to a unit's
`pthread_cond_timedwait` and expects `envBad`), `pthread_once`,
`pthread_key_create` and the rest of the TSD calls, and
`pthread_attr_init`, `pthread_attr_setdetachstate` and
`pthread_attr_destroy`), recorded in `docs/SOURCES.md`; C4c adds them
with the contracts. **The supported mutex attributes are bounded**: the
`pthread_mutex_*` contracts cover a mutex with default attributes or
with a type set by `pthread_mutexattr_settype` (normal, error-checking,
recursive or default), not robust, with protocol `PTHREAD_PRIO_NONE`,
process-private. `Intake` refuses calls to
`pthread_mutexattr_setrobust`, `pthread_mutexattr_setprotocol`,
`pthread_mutexattr_setprioceiling` and `pthread_mutexattr_setpshared`,
and taking their addresses, so a unit cannot make another kind. A
mutex that a foreign component supplies with other attributes is
outside the contracts: a unit's call on it is `envBad` (2.5), never the
program's `wrong`. **So is a unit's `pthread_mutex_init` with an
attribute object from a foreign component** whose attributes are
unsupported (a `pthread_mutexattr_t` the foreign code initialised with
`PTHREAD_MUTEX_ROBUST`): the contract checks the attributes at the
initialisation, and the call is `envBad`, so owner-death recovery (`EOWNERDEAD`) is not
modelled. Tests: intake refuses a unit that calls
`pthread_mutexattr_setrobust`, a unit's `pthread_mutex_init` with a
foreign robust attribute object (`envBad`), and a foreign robust mutex locked after
its owner ended makes the run `envBad`. This is the shared contract format's business (PLAN.md,
*External functions*), and section 9 puts the contracts in their own PR.

### 2.3 Per-thread TLS instances

6.2.4p4: "There is a distinct object per thread, and use of the declared
name in an expression refers to the object associated with the thread
evaluating the expression", and its value "is initialized when the
thread is started". So:

- each thread has a **TLS instance map** from each thread-local symbol
  of the linked units (and each thread-local symbol of the environment
  that a unit declares) to a block. The startup memory has the instances
  for the initial thread. `EnvOp.spawn t base` allocates fresh blocks for `t`,
  **sharing those of exported symbols** at once, as the initial thread's
  are (a separately compiled component can name an exported
  `_Thread_local` symbol and reach the new thread's instance with no
  pointer from compiled code; the sequential `ThreadStart` helper leaves
  new instances unshared, `VerifiedCCSpec/C/Tls.lean`, and `Mem.EnvOps`
  reaches only shared blocks, so without this a valid foreign access
  would be an environment violation; a mixed-link regression has a
  foreign worker read and write an exported thread-local by name with
  no prior hand-off), initialised from the symbol's initialiser, the units' or the
  environment's bytes, as static objects are (`InitMem`). **The
  initialisation is recorded as non-atomic writes of the new thread**,
  with **the spawn's origin**: `prog` for a thread the units create
  (`thrd_create`, `pthread_create` from a unit), `env` for a thread a
  foreign component starts on its own account, at the start of its clock (just after the
  creator's snapshot, 2.2): unlike the initial process memory, a new
  thread's TLS is initialised while other threads run. If the new
  thread publishes a pointer to one of its thread-local objects with a
  relaxed store, another thread that reads the object without an
  acquire races with that initialisation. A test checks relaxed
  publication (a race) against release/acquire (none); a foreign-spawn
  variant, whose worker passes a foreign-defined thread-local's
  address to a compiled callback that publishes it relaxed, expects
  `envWrong` for a compiled peer's unordered read;
- **the environment's own thread-local objects** that a call hands to
  the program, which no unit declares: `__errno_location` returns a
  pointer into the acting thread's static TLS (glibc's `errno` is
  `(*__errno_location ())`). A new operation `EnvOp.tlsShare a n`
  registers, on the acting thread, a block of `n` bytes at `a` inside
  that thread's own TLS area, shared with the program. It is the one
  allocation allowed inside a reserved TLS area, and only the owning
  thread's (2.4). The block is created with the bytes the slot holds
  at that point, so a value the library wrote there before (an
  `ERANGE` from an earlier `strtol`) is what the program reads first.
  It lives until the thread ends, and a later call returns the same
  block. A test overflows `strtol` before the first `errno` access and
  checks that the first read sees `ERANGE`. A test has two threads each set and
  read `errno` through `__errno_location`, and checks they see their own
  values. **Once the slot is shared, the library's writes to it have
  origin `prog`**: `errno` is the program's object (7.5p2: a modifiable
  lvalue with thread storage duration, "set to a positive error number
  by several library functions"), and a call that sets it acts on the
  program's object on the program's behalf, as with an argument
  buffer (2.6). So if thread A publishes `&errno` and thread B reads it
  without synchronisation while A's `strtol` overflows, the race is the
  program's (`wrong`), not the environment's. A test runs that program
  and expects `wrong`; with a release/acquire hand-off after the call it
  expects `ERANGE` and no race. **Writes made before the slot is
  shared keep their race records**: sharing the address supplies no
  happens-before edge. **The library's accesses to a private slot are
  recorded where they happen**, by an operation of their own,
  `EnvOp.tlsPriv a n rw` (C2e): a read or write of a private slot of the
  acting thread, **with its bytes** (for a write, the bytes written, so
  `rw` is `.read` or `.write bs`), which the contract checks like any
  operation's payload. So after an overflowing `strtol` a target write
  of the wrong value has a different label from the source's write of
  `ERANGE`, and a test checks that such a write is rejected, not only
  that silent scribbles are. The operation is placed in the contract's operation list at the point
  the library makes it, which takes no part in race detection while
  the slot is private but leaves a record with the acting thread's
  clock at that point (contracts cannot read clocks, so the record
  cannot be made afterwards). The position matters: a read before a
  stream release is ordered before a peer that acquires the stream,
  and the same read after the release is not. The slot also has a
  record **seeded at thread start**, its initialisation as a write of
  the new thread at the start of its clock (as for the units' TLS,
  above). **The initial thread's slot starts at zero** (7.5p3): the
  source seeds it with zero bytes, and `Tso.MainTls` checks that the
  target's slot holds zero at startup. Another thread's slot starts
  indeterminate in C17 (7.5p3); the pinned glibc gives a new thread's
  slot zero, in its freshly zeroed TLS block, so the source seeds it
  with zero too (fixing a choice C17 leaves open), with the same seeded
  record, and the `spawn` check (2.4) requires the child's slot to hold
  zero. A test sets the parent's `errno` to 19 and has a new worker
  return `errno == 0`, and checks 1. A test reads `errno` first thing in `main`
  and checks zero. `tlsShare` creates the block with the slot's bytes and with
  those records, **each with the origin it was made with**: each
  `tlsPriv` access records its origin (`prog` for a library call made
  on the program's behalf, `env` for a foreign worker's call on its own
  account), and sharing keeps it. So a foreign worker that overflows
  `strtol` in `envTop` and then publishes `&errno` through a compiled
  callback with a relaxed store gives a compiled peer's unordered read
  `envWrong`, and a test runs that schedule. So if A overflows `strtol` before it
  first takes `&errno`, and then publishes the pointer with a relaxed
  store, B's read races with the library's write; with a
  release/acquire hand-off it does not. The read records matter in
  the other direction: if A's earlier `errno` write is ordered before
  B by a release flag, A's `perror` then reads the still-private slot,
  and A finally publishes `&errno` with a relaxed store, B's write
  through the pointer races with `perror`'s read. And a new worker that
  publishes `&errno` at once with a relaxed store, before any library
  call, races with another thread's write through it (the seeded
  record). Tests check all four;
- a use of a thread-local name resolves through the current thread's
  map (`Linked.resolveIn`, from the TLS PR; section 4.3 says how
  milestone 10 completes it);
- a TLS block's address is not a link-time constant, and it is not
  among the image's pinned symbol addresses (`Main.pins`). On the
  target it lies at a fixed offset from the thread pointer (`%fs`
  base). **The source pins it to the same place.** Each thread's TLS
  base is part of its `spawn` label (`EnvOp.spawn t base`, below), or of
  `Tso.MainTls` for the initial thread. A TLS block of thread `t` is
  revealed only at `base + off`, where `off` is its symbol's offset in
  the TLS template. So an event that carries an address identifies
  which thread's instance of which object was accessed. A trace in
  which the compiled code reads an equally sized, identically
  initialised TLS object `b` in place of `a` cannot be matched by
  revealing `a` at `b`'s address. A wrong-offset regression checks that;
- **access from another thread** is implementation-defined (6.2.4p4:
  "the result of attempting to indirectly access an object with thread
  storage duration from a thread other than the one with which the
  object is associated is implementation-defined"). GCC and glibc give
  it the meaning of an ordinary access to that memory while the owning
  thread lives. The proposal is to adopt that meaning: such an access is
  an ordinary access to a live block, subject to the race rules. This
  needs a new `docs/PROFILE.md` entry (PR C1).

### 2.4 Per-thread stacks and TLS areas on the target

In the source, a thread's activations are its own `Cont` and `Frame`
lists, and its automatic objects are blocks in the one shared `Mem`. Any
thread may access them through a pointer while they live (6.2.4p5 makes
access from another thread implementation-defined; ordinary access, as
for TLS), subject to the race rules. On the target, each thread has its
own stack region with a guard page, and its own static TLS area.
**Milestone 10 covers static TLS only**: the local-exec and initial-exec
models that `docs/PROFILE.md` gives executables. Under them every
thread-local symbol of the units is at a fixed offset from the thread
pointer, which the checks below rely on. The general- and local-dynamic
models for shared libraries allocate a module's block for a thread on
first use, through `__tls_get_addr`. Modelling them needs a TLS map that
the environment extends lazily, through that call's contract. That is
decision D11. The
environment provides the stack and the TLS area at spawn:
`pthread_create` maps them. **Both sides emit the same label,
`EnvOp.spawn t base`**, since 2.5 and 6.2 compare traces exactly. Its
`base` is the new thread's thread pointer (`fsBase`): the source
chooses it, and the target's layout must use the same value, which
pins the source's TLS addresses (2.3). The rest of the layout is a
**target-only witness** of the `spawn` transition: the stack region,
the initial `rsp`, and the TLS area, laid out as the psABI's TLS
supplement specifies (variant II: the TLS blocks below the thread
pointer). That witness is chosen by the environment and checked by the spawn rule,
not part of the event. A test checks that a target spawn with a valid
layout and the source spawn of the same `t` give equal traces. The loader assumption (`Open.LinkLoaded`) still describes only
the initial thread. For later threads, these facts are **premises of
the target's `spawn` step**: the target has a `spawn` transition only
for a layout that satisfies them. They cannot be the source's
`envBad`, since the source event `EnvOp.spawn t base` does not carry
the target's stack and the TLS area's mapping, so a source contract could not tell
a good layout from a bad one. An environment that lays a thread out
otherwise is outside the theorem, as a loader that breaks
`Open.LinkLoaded` is, and `docs/TRUST.md` lists them with the loader
assumption:
- the stack region and the TLS area are mapped and writable, are
  disjoint from each other, and are disjoint from the image's
  footprint, from every live allocation of the environment, and from
  every other live thread's stack and TLS area. A validation test
  rejects a `spawn` whose stack overlaps its own TLS area;
- the TLS area holds, at each thread-local symbol's offset from
  `fsBase`, that symbol's initial image (its `.tdata` bytes, or zeros
  for `.tbss`), and **each such address `fsBase + offset` satisfies the
  symbol's alignment**: the source reveals a TLS block's address only
  at an aligned position (`C/Mem.lean`, the placement rules), so a
  misaligned instance would give the target an address the source
  cannot have;
- **the stack region and the TLS area lie inside the source's address
  space**: every byte of each is below `Mem.addrBound` (and above the
  null page), which `Mem.ValidAddr` requires of every source block
  (`VerifiedCCSpec/C/Mem.lean`, the placement rules), so every address
  of a thread's automatic or thread-local object that the target can
  reveal is one the source can have. A regression rejects a `spawn`
  with a mapped, aligned TLS instance at or above `2^47`;
- the guard page is unmapped **and lies directly below the stack
  region**, and the initial `rsp` lies inside the stack region, as
  `Open.LinkLoaded` requires of the initial stack (the same predicate
  is reused for spawned threads), so a compiled stack probe past the
  stack's end hits the guard. A regression rejects a layout whose
  guard is detached from the stack while its `rsp` is aligned, and
  another whose aligned `rsp` lies outside the stack;
- `rsp` is aligned as the psABI requires at a call;
- **no thread's buffer holds a store to the new stack, guard or TLS
  area.** A thread can free a still-mapped region while its stores to
  it are buffered (5.2), and another thread's `spawn` could otherwise
  place a new thread's TLS there, where the old store would later drain
  over the initialiser. The source sees two fresh blocks with no
  conflict, so nothing would excuse it. On real systems thread areas
  are new mappings or come from the thread library's cache of ended
  threads' areas, reused under a lock after the end has drained (5.2),
  so the premise holds. A fixed-schedule test frees a region with a
  store pending, and checks that a `spawn` whose TLS area meets it has
  no transition.

While the thread lives, its stack, its guard page and its TLS area are
**reserved**: the target's allocation and `spawn` steps exist only for
regions that miss them, a premise of the same kind. **The last
thread's regions stay reserved through exit processing** (2.1), until
`Event.exit`, although that thread no longer counts as live: on the
target its `atexit` handlers run on its stack region (the source's
fresh empty stack, 2.1, is a new frame there), and the runtime's own use of its
TLS area continues, so a worker a handler spawns (1.2.24) must miss
them too. A fixed-schedule test has a handler spawn a worker whose
stack meets the ended last thread's stack, and checks that the `spawn`
has no transition. **The same regions stay private** to the
environment's scribbling (`Tso.Private`, below) until `Event.exit`:
a fixed-schedule test has a worker created by a handler make a foreign
call that writes into the handler's frame, and checks that the target
has no such transition. The exception is
`EnvOp.tlsShare` (2.3), which registers a block inside the acting
thread's own TLS area.

**The environment may not touch another thread's regions silently.**
`Open.Step` lets the environment scribble on the bytes that `Private`
allows (`Target/X64/Open.lean`): outside the image's one stack, its
visible ranges and the heap. Taken per thread, that would let a
foreign call on one thread overwrite or unmap another thread's live
stack or TLS area, with no `EnvOp` for the source to match. The
concurrent target's privacy predicate, `Tso.Private`, therefore also
excludes every live thread's stack (all of it, except the free part
below the acting thread's own bound, as now), **and, until
`Event.exit`, the stack of the last thread whose end began exit
processing** (its `atexit` handlers' frames live there, though it no
longer counts as live, above), its guard page, which the
environment may not map, and the program-visible part of its TLS area (the
units' thread-local instances and the blocks registered with
`tlsShare`), as `Open.Private` already excludes the initial stack's
guard. The rest of a thread's TLS area belongs to the library: glibc
writes `errno` there (when `strtol` overflows, say) before the program
ever asks for it. That part is private to the environment **acting on
that thread**, which may write it silently, as `Scribble` allows for
private bytes; no other thread's environment step may touch it.
**Tracked slots are the exception from the start**: the bytes of a slot
the contracts model, `errno`'s among them, are never `Scribble`-able,
even before any `tlsShare`; every write to them is a checked `tlsPriv`
operation of a contract that says so. Otherwise, after an overflowing
`strtol` records its private write of `ERANGE`, a later foreign call on
the thread could overwrite the slot silently, and the first
`__errno_location` would expose a value the source has no write for. A
test makes an overflowing `strtol`, then a foreign call with no
`errno` effect, then reads `errno`, and expects `ERANGE`. **On
the target, the environment's silent writes go through the acting
thread's buffer**, never directly to `mem`: after a `free`, glibc
writes its free-list metadata into the chunk on the same thread, and
a user store to the same bytes still buffered must drain before it,
or it would overwrite the newer metadata. A regression frees a chunk
with a store to its first word still buffered, and checks that the
metadata wins. **Those writes come before the release.** A `free`'s
metadata writes are part of its operation list, ordered before its
`syncRel` markers, so they drain before any thread that acquires the
markers can reuse the chunk. **Unallocated heap bytes are the
allocator's**, not any one thread's: an environment step on any thread
may write them silently, including after the user-level `free`, as
glibc's housekeeping does (a worker that exits with chunks in its
cache passes them back to `__libc_free` from
`__malloc_arena_thread_freeres`, which updates their metadata with no
allocation in between). What must not happen is such a write
draining into the chunk after another thread has reused it, and that
is checked **at the reuse**, the one place it matters. A cross-thread
test frees a chunk on A, reuses it on B through the allocator's
channel, writes and reads it there, and checks that B reads its own
bytes; a worker-exit regression leaves a freed chunk in the worker's
cache, ends the worker, lets another thread `malloc` the chunk, and
checks that the exit's housekeeping is allowed and that the new owner
reads its own bytes. **The reuse check is target bookkeeping, not a
source acquire**: an allocation of the byte by any
thread requires, on the target, that **no other thread's** buffer
holds a store to it **at the hand-off**, the allocation's first
environment step that takes the byte, before any of its own writes to
it (`calloc`'s zeroing among them), and that no other thread's step
writes it between the hand-off and the return; otherwise it is the
environment's violation. Checking only at the return would be too
late: a foreign buffered write could drain after the zeros and before
the return, and pass. The allocating thread's own buffer is not
constrained: its stores drain in order, so writes left from the old
lifetime drain before the new initialisation (the same-thread reuse
of 5.2), and the allocation's own stores, such as `calloc`'s zeroing,
may still be buffered at the return (5.2) and drain before any later
store of the thread. On the
source the allocation acquires only what 7.22.3p2 gives, the release
of the byte's last deallocation, if there was one; a first allocation
acquires nothing, so a thread's preparation of fresh heap orders no
program data (an acquire of a preparing thread's whole clock would
have no C17 witness, 3.1). So no buffered write of another thread can drain into
a new allocation after its initialisation. A fixed-schedule
regression has an unrelated thread buffer a silent write to an
unallocated byte that `calloc` on another thread then returns, and
checks that the model rejects that environment unless the write has
drained; another lets such a write drain after `calloc`'s zeroing
step and before its return, and checks that the hand-off check
already rejected the environment; another returns from `calloc` with its zeroing stores still
buffered and checks that the return is allowed and the bytes read 0;
another has one thread prepare fresh heap after a payload
write and a relaxed flag store, and a reader that sees the flag
allocate that heap for the first time and read the payload, which
must still race. So a stack probe on any thread still
hits an unmapped guard and gives the exhaustion fault. A test runs an unrelated foreign call on one thread and
checks that another thread's live locals and TLS are unchanged.

**The thread pointer is a boundary invariant.** `Open.Step.extRet` and
`callIn` choose the new `MachineData` freely apart from the registers
they constrain, and `fsBase` is not among them. The concurrent rules add
`d'.fsBase = th.fsBase`: the environment returns to, and calls in on, a
thread with the thread pointer that `spawn` registered for it. A
foreign call that changed it would redirect `%fs`-relative accesses to
another thread's TLS while the source keeps the old map. A test makes a
TLS access after a foreign call and after a call-in. When the
thread ends, they are released. The source's TLS blocks for the thread
correspond to these addresses: the simulation reveals them there, as
`Main.pins` does for static objects.

Stack exhaustion is witnessed per thread, at that thread's guard page,
and it is the same permitted fault (`Beh.fault`) for the whole process.

### 2.5 Trace events carry the thread, and contracts see it

The concurrent semantics' events are `TEvent := TId × Event`. The
`Event` constructors are unchanged, with one addition, `Event.threadEnd
ops`. `EnvOp` gains `spawn`, `syncRel`, `syncAcq` and the atomic
operations of 2.6. Calls between our units remain internal and have no
event. Atomic accesses are not events: they are internal steps, just as
ordinary memory accesses are (5.1.2.3p6 lists `volatile` accesses, file
output and interactive devices as the observable behaviour; atomic
accesses are not on that list).

Tagging the trace is not enough for contracts that depend on the thread:
`pthread_self`, `errno`, the owner of a mutex. Today's `Contract.allowed`
and `EnvSpec.topLevel` take untagged `Event`s. The concurrent semantics
therefore takes a **thread-aware environment specification**,
`C.Conc.EnvSpec`. **A blocked call waits silently**: a call that
cannot proceed (a lock on a held mutex, a join of a running thread, a
condition wait not yet woken, a `call_once` waiting for completion)
takes silent waiting steps on both machines. These are the unguarded
idle rules of 2.1 (`Step.envIdle` for a pending call, and its `Tso.lts`
counterpart, which does not take `E`), and they consult neither
`contract` nor `diverge`. `diverge` stays an obligation on the
environment, as now: it says which silent runs the documented
environment may take, and it does not gate the machines' steps. So an
execution in which every thread is blocked (two threads each holding
one mutex and locking the other's, while the main thread waits in
`thrd_join`) diverges silently instead of being `.stuck`, and
`ConcNoStuckStatement` matches it with the source's divergence. A
regression runs that deadlock. Its `contract`, `allowed`, `diverge`, `pre` and
`topLevel` take the trace so far as `List TEvent` and the acting thread
`t`, and its `imageArea` is as now. A sequential `C.EnvSpec` lifts to it
(`C.EnvSpec.toConc`): the contract sees the events of the acting thread
only, and the lifted specification forbids `spawn`. That lets the
sequential contracts be reused. It does not make the sequential
theorems instances of the concurrent ones: the concurrent machine has
undefined behaviour the sequential one lacks, even with one thread
(6.1).

### 2.6 Environment memory operations with orders

`EnvOp.read a v` and `EnvOp.write a v` are byte operations today. They
become **non-atomic** byte accesses of the thread on whose behalf the
environment acts, and they take part in race detection. Atomic
operations of the environment are new operations, each indivisible on
its whole location:
- `EnvOp.aload a n bs o` and `EnvOp.astore a n bs o`;
- `EnvOp.armw a n old new o`, for exchange, fetch-and-op and a
  successful compare-exchange;
- `EnvOp.afence o`;
- `EnvOp.objAcc a n k`, the synchronisation-object access of 2.2, over
  the whole object, a read or an update;
- **copy-register forms for the `libatomic` helpers**:
  `EnvOp.aloadR a n r o`, `EnvOp.astoreR a n r o` and
  `EnvOp.armwR a n rOld rNew o (ret : Option Addr)`, whose labels carry
  the address, the length, the register numbers, the order and the
  result buffer, and no bytes. With `ret = some r` the RMW writes the old
  value to `*r` (an ordinary write, origin `prog`) **inside the
  operation, before its release snapshot is taken**, and on the lock
  path **as its own pending step while the locks are held**: the
  acquiring read of the object fixes the entry the RMW follows, the
  `*ret` copy and then the `*val` read are separate steps, and the
  install with its publication comes last. No other store to the
  object can come between, since every access to an object over 16
  bytes takes its hashed locks (5.2), but a plain access to the result
  buffer can: a peer can read a shared `*ret` and call `_Exit` before
  the first unlock, and the target prefix has the copy and no install.
  A fixed-schedule regression runs that schedule on a 24-byte exchange
  and checks that the source prefix has the acquiring read and the
  `*ret` write, with its race verdict, and no install; and the lock-path
  form also takes the desired buffer, `val = some v`, and **fills
  `rNew` by reading `*v` inside the operation, after the acquire and
  the `*ret` write**. The order is the pinned 24-byte lock-path
  `__atomic_exchange`'s: read the old object (the acquire), copy it to
  `*ret`, read `*val`, install the replacement (the release). So a peer
  that acquires the replacement reads `*ret` without a race, and a
  producer that initialises `*val` and release-stores the old value is
  ordered before the helper's `*val` read by an acquire exchange that
  reads that store. Tests make a release exchange on the lock path with
  a caller's result buffer and have a peer acquire the new value and
  read `*ret`, and make an acquire exchange that reads a producer's
  release with the producer's write of `*val`, which must not race. The atomic
  part of a helper reads into or writes from a copy register, as its
  buffer accesses do (`readRep`, `writeRep`), so the label exposes
  nothing and a pointer stored through the helper keeps its fragments.
  The byte-valued `aload`, `astore` and `armw` remain for foreign code,
  which observes the representation. **Every foreign operation that
  returns old bytes shares the pointees of the entry it read**: `aload`,
  and also `armw` (an exchange or a fetch-and-op) and a foreign
  compare-exchange, whose old entry may no longer be the latest. So a
  foreign worker that exchanges a released pointer to an unexposed
  object for null, with acquire ordering, can dereference it without
  `envBad`; a test checks that. The helper forms expose nothing. `acas` is already register-based.

Here `o` is one of the C orders, and `n` is the size of the object. For
an object that is lock-free, `n` is 1, 2, 4 or 8, as for the units'
atomics. For one that is not, `n` is the object's size, whatever it is:
16 for `__int128` or `_Atomic double _Complex`, or the size of a
structure. The location is the whole object, with one modification
order (3.2), so a `libatomic` operation never tears. **The generic compare-exchange is one operation**, `EnvOp.acas a n
pe pd s f ok`, which keeps both inputs and **carries its outcome `ok`**.
It reads `*pe` (an ordinary access with origin `prog`) into a copy
register, chooses a history entry of `a` by the rules of 3.4, and
compares its bytes with that register **by the bits they represent**
(NOTE 1 of 7.17.7.4 describes the comparison as `memcmp`), not as
abstract bytes: a null pointer stored as pointer fragments and an
`expected` buffer zeroed by `memset` compare equal. A pointer
fragment's bits are its pointer's address bits, revealed for the
comparison as any read of a pointer's representation reveals it. The
write-back on failure copies the abstract bytes, so provenance is
kept. A regression compares a stored null pointer with a zeroed
buffer. **Bytes with no bits.** A padding byte that was never written
is `AByte.undef`, and its value is unspecified (6.2.6.1p6), while the
pinned helper compares whatever bits the target holds there. The
comparison **resolves** each such byte it meets, on either side: the
source chooses concrete bits for it, and the chosen bits replace the
`AByte.undef` in the history entry and in `*pe` from then on. **For
`*pe` the replacement covers both of its representations**: the byte
in `m`, and, when the buffer is ordinary storage with an atomic
history (an earlier helper store to it, 3.2), the same byte of that
location's latest history entry, which `m` agrees with. The
replacement adds no history entry and no modification-order position,
so it is not a write; older entries keep their `AByte.undef`, read by
the rules of 3.4. A regression stores into a buffer with a helper,
uses it as `expected` in a successful comparison that resolves one of
its padding bytes, and then reads the buffer by an ordinary load and
by a helper load, both of which see the resolved bits.
**Only the comparison resolves.** `AByte.undef` also stands for
uninitialised value bytes (`VerifiedCCSpec/C/Mem.lean`), so a load
or an RMW's read copies such bytes as they are, as
`Red.memcpy` does, and an uninitialised `_Atomic int` read by a
generic load keeps the sequential indeterminate-value rule. The
comparison reads both sides as arrays of `unsigned char` (NOTE 1 of
7.17.7.4: `memcmp`), which have no trap representations, so choosing
bits there is the choice of an unspecified value; for value bytes it
also makes later uses of the entry defined, a strengthening of the
same kind as 1.2.12 that binds only the compiler, whose target bits
are fixed. A consequence: after a generic load copies an entry with
undefined bytes into `expected`, the next strong compare-exchange
resolves the two copies independently and **may fail once**, which
the pinned helper never does. That is an over-approximation: the
target's behaviour is among the source's, so refinement holds, and it
only weakens what a program may rely on about one strong
compare-exchange over never-written bytes. After that failure the
bits are resolved and written back, and the next attempt compares
equal bits. That is
the choice of an unspecified value, which 6.2.6.1p6 allows and which
the target's concrete padding has already made, not a modification:
it adds no entry to the modification order and is not an access for
race detection beyond the read of `*pe` the call already makes. So
`ok` is true exactly when the resolved bits are equal. A failure then
writes the entry's resolved bytes to `*pe`, and a second strong
compare-exchange on the unchanged object compares equal bits and
succeeds, as the pinned helper does. It needs no change to `AByte`.
Tests, each on a schedule in which the object's history has a single
eligible entry (one thread, or a thread that has seen the latest
entry), so that no older entry can explain a mismatch: a heap
structure whose members are all assigned and whose padding was never
written allows both outcomes of a first comparison; two strong
compare-exchanges in a row on the unchanged object, the second with
the `expected` the first wrote back, must not both fail; a generic
load into `expected` followed by strong compare-exchanges on the
unchanged object succeeds by the second attempt; and a generic load
of an uninitialised `_Atomic int` copies its undefined bytes, so a
later arithmetic use of the copy is what the sequential rule makes
it. `ok` must be the result: true exactly when the bits are equal.
**The generic helper is strong**: its ABI has no `weak` argument, the
frontend sends weak and strong fallbacks to the same entry point, and
the pinned helper does not fail spuriously, so the contract rejects a
failure on equal bits. Spurious failure (7.17.7.4p5) stays with the
inline weak operation. **The frontend also normalises the GNU `weak`
argument** (`weakOf`, at the pinned frontend revision): a non-constant
`weak` is taken as strong, and when it has no side effects its reads
are dropped, so an unordered write by another thread to a `weak`
variable is invisible to the race check, as the dropped read of a
runtime order is (1.2.14); and the generic `__atomic_compare_exchange`
evaluates a side-effecting `weak` argument only for sizes 1, 2, 4, 8
and 16, as GCC does (observed by the frontend's black-box tests), so for
a 24-byte object its side effects never happen. The second is a
frontend miscompile, since C evaluates every argument (6.5.2.2p4),
filed as kim-em/lean-c-frontend#160. The driver's `Intake` cannot
refuse it, because it sees the elaborated AST, in which the side effect
is already gone, so the refusal has to come before elaboration
(below), until the frontend fixes it by evaluating the argument or
rejecting it. Both are frontend departures recorded in
`docs/TRUST.md`, the second citing #160. **Both are refused, not only documented** (decision 72): main's
driver refuses every atomic builtin before elaboration
(`frontendProfile`, `__STDC_NO_ATOMICS__`), and under this design the
generic compare-exchange stays refused at intake until
kim-em/lean-c-frontend#228 (1.2.13). The inline path loses it too: the pinned frontend's `weakOf` also
serves `__atomic_compare_exchange_n` and generic calls that lower
inline, so a naturally aligned `int` compare-exchange with constant
orders and a plain runtime `weak` variable loses the read with no
helper reference for #228 to gate. So **the refusal is made before
lowering for both builtin spellings**, whatever path they lower to: a
non-constant or side-effecting `weak` argument of
`__atomic_compare_exchange` or `__atomic_compare_exchange_n` is refused
where it is still visible (before elaboration, as main's refusal is),
until the frontend preserves or rejects the read; fixing #160's
large-object side effects alone does not lift it (1.4). Driver tests pin main's refusal of a runtime `weak` variable
and of `weak = (n++, 1)` on a 24-byte compare-exchange, and the
targeted refusal of a runtime `weak` on an inline `int`
`__atomic_compare_exchange_n`. The call's `extRet` must return `ok` (7.17.7.4p8: the
result of the comparison), which `Contract.allowed` checks against the
operation in the trace. A test makes the comparison fail and checks
that no response reporting success is allowed. **Which buffers are
read depends on the path**, which is the helper's dispatch (5.2).
Accepted programs reach only two paths (1.2.13). The **exact-width
path** is for an object of 1, 2, 4, 8 or 16 bytes at a multiple of its
size, and the **lock path** is for one over 16 bytes. On the
exact-width path the helper loads `*pd` before the locked instruction,
whatever the outcome. On the lock path it compares first and reads
`*pd` only on success. The contract allows exactly the taken path's
access sequences. The exact-width path reads `*pe` first for 1, 2, 4
and 8 bytes. **For a naturally aligned 16-byte object `*pd` comes
first**: the generic helper loads both halves of `*pd` (at `0x2852` and
`0x2855`) and then tail-calls `__atomic_compare_exchange_16`, which
reads `*pe`. The access-order tests cover each order. Neither path
retries. The exact-width `lock cmpxchg` succeeds or fails on the
object's own bytes, and the lock path compares and copies under its
lock. The partial-word paths are not reached by accepted programs.
Their two-step contract, with the snapshot and the retry rule, is left
to the open item of section 12, and `EnvOp.aobserve` (C2e) is reserved
for it. A regression covers the lock path's mismatch. **On the lock path the
atomic read comes first and is the acquiring read**: the helper enters
its critical section before `memcmp` reads either input, so the order
is the object's read (with the success or failure order's acquire),
then `*pe`, then, on a match, `*pd`, both checked with the joined
clock (3.2), as for the lock-path exchange; the general rule's `*pe`
read before the entry is chosen applies to the other paths. Tests make
an acquiring match and an acquiring mismatch against a producer that
filled `*pe` and then release-stored the object. So a producer that fills `*pd` and then
release-stores the value an acquire compare-exchange compares equal
to is ordered before the helper's `*pd` read; a successful-CAS
regression checks that beside the mismatch test. On success it writes the `*pd` register as
an RMW with order `s`. On failure it reads with order `f` and writes
the entry's bytes to `*pe` with `writeRep`. **The write-back is its
own pending-call step**, on both paths, as for the inline operation's
pending phase (4.1) and the exchange's result copy (C4c): the pinned
8-byte exact-width path executes `lock cmpxchg` at `0x2829` and stores
to `*pe` on failure at `0x2838`, and the lock path's `memcpy` to `*pe`
follows its `memcmp`, so a peer can read `*pe` and call `_Exit` in
between, and the target trace has the comparison and no write-back.
So `acas` is one operation in the label, but the machine performs its
accesses as `envStep`s of the calling thread while the call is
pending, each read and the comparison its own step in the path's
order above, and on failure the `writeRep` of the saved entry bytes a
last one. A fixed-schedule regression lets a peer read `*pe` and call
`_Exit` after the failed 8-byte comparison and before the write-back,
and checks that the source execution has the failure read, no write
of `*pe` and no race. Copy registers are
numbered, so reading `*pd` does not overwrite the saved `*pe`. A test
runs a guaranteed mismatch on the lock path while another thread writes
`*pd` unsynchronised, and checks that there is no race. A lock-free failed
compare-exchange is `EnvOp.acasFail a n old o`: in the source it is a
read with the failure order `o`, as an `aload` is; on the target it is a
locked instruction, which needs the buffer empty (5.2), as `lock
cmpxchg` does even when it fails (7.1). An `aload` would let both
threads of a store-buffering test read zero through failed
compare-exchanges, which the locked instructions forbid; a negative
litmus test checks that (8). The contracts of
`libatomic`'s entry points say that the call performs exactly the
corresponding operation on the object it was given. **Their
preconditions check the orders** that the frontend could not check
because they were not constants: a load's order is not `release` or
`acq_rel` (7.17.7.2p2), a store's not `consume`, `acquire` or
`acq_rel` (7.17.7.1p2), and a compare-exchange's failure order is
neither `release` nor `acq_rel` and no stronger than its success order
(7.17.7.4p2). An argument that is no memory order at all is the same. A
failed precondition is the program's undefined behaviour (`wrong`), as
for any external call (`Contract.pre`), not the environment's. Tests:
a runtime `memory_order_release` load, and a runtime failure order
stronger than the success order. **A compare-exchange through the
helper needs a writable object too**, as restriction 1.2.7 requires
of the inline one: a runtime-order compare-exchange can reach
`libatomic` after a cast removes `const`, and the helper's
`lock cmpxchg` can fault on a read-only word even when the comparison
fails. The contract requires write permission on the object whatever the
outcome, **checked at the comparison phase**, not as a call
precondition: on the pinned four-byte path the helper reads
`*expected` and `*desired` before its `lock cmpxchg`, so those reads
come first, in path order, each race-checked with its own verdict, and
the writability `wrong` comes at the comparison, as for the inline
operation (4.1). A regression makes a helper compare-exchange fail on a
`const` object and expects `wrong` at the comparison; a control with
readable buffers lets a peer call `_Exit` after the buffer reads and
before the comparison, and expects the reads and no `wrong`; another
has a foreign write race with the `*expected` read on a `const` object,
and expects `envWrong` at the read, not the writability `wrong`. **The
caller's buffers are checked on the path that accesses them**, with
the program charged: a `writeRep` to `*pe` after a mismatch, into an
object that is not writable (a `const` `expected` reached through a
cast), is the program's undefined behaviour (`wrong`, 6.7.3p7), not
the environment's bad write (`EnvBadOps.writeBad`); a read of `*pe`,
`*pd` or `*val` through an invalid pointer is `wrong` too. A match
writes nothing to `*pe` and needs no write permission there. Tests: a
mismatch with a `const` `expected` goes `wrong`; a match with the same
buffer does not. **For the public C17 functions this is a
strengthening** (1.2 item 23): 7.1.4p1 makes passing a pointer to
non-modifiable storage for a parameter that is not const-qualified
undefined whatever the comparison gives, but GCC 11's `<stdatomic.h>`
expands `atomic_compare_exchange_*` to the GNU builtin, so the AST
cannot tell the public form from the GNU one, and the semantics gives
both the GNU helper's path-sensitive reading. The regressions record
the match on `const` storage as defined by that strengthening, not by
C17. On the target, such
an operation is indivisible too. Whether it drains the buffer depends
on the path the helper takes, by size and alignment (5.2: the word
path is inline instructions on a containing word, the lock path takes
a lock with a locked instruction). That is a premise about the pinned
`libatomic` (5.2). For an object that is not lock-free, the premise holds as long as
every **atomic** access to the object goes through `libatomic` **by
the path its placement selects**, which the frontend guarantees for
the units; an atomic access by other means is then a mixed-size access
(1.2.6). For the types that 1.2.13 accepts, that check covers every
other path too. An exact-width object's generic and sized operations
take the same path. An object over 16 bytes has no other path of its
size, so any access that bypasses the lock is of a different width.
The **path family is still a property of the location** (exact-width
or lock), for every party. The sized entry points' contracts require
natural alignment at their size, and a misaligned sized call by the
units is `wrong`; it is a GNU entry point outside C17. An environment
atomic access to a lock-path location that does not take its locks is
the environment's violation (`envBad`). A negative test has a foreign
component make a `lock cmpxchg16b` on the first 16 bytes of a
16-byte-aligned 24-byte object, between a generic call's comparison
and its copy, and checks that the environment is rejected. Non-atomic accesses are not
constrained beyond 3.2's rules: one ordered after every atomic access
(a `memcpy` of the representation after joining all users, say) is
defined, and an unordered one is a race. A lock-free object may be reached
both inline and through the helper at the same width (1.2.9), and those
accesses share one modification order and synchronize.

**What a foreign atomic load shares.** The environment may follow a
pointer only into shared memory (`SharedAt`, the sharing closure of
`docs/C-SEMANTICS.md`). A foreign `aload` can read an older history
entry, holding a pointer other than the one in `m`'s current bytes.
So the sharing closure is extended from **the bytes the load read**,
the selected entry's, not from `m`: a release store of a pointer and a
foreign acquire load of it let the foreign code follow the pointer,
even if a later store changed `m`. The helper-copy case (`writeRep`
into a caller's buffer) is different: there the environment copies the
representation for the program and follows nothing, so it shares and
exposes nothing (1.2.9). A test publishes a pointer with a release
store, overwrites it, and has a foreign acquire load of the old entry
read through it.

**Which races are the environment's.** 7.1.4p5 requires a library
function not to access objects that other threads can reach "unless the
objects are accessed directly or indirectly via the function's
arguments", and to protect its internal objects against data races. So
each environment operation carries an origin (3.2), which the contract
gives:
- an access **through the call's arguments** (`memcpy`'s copy, `free`'s
  deallocation, a `thrd_t` result written through its pointer argument),
  **or through a pointer the program gave an earlier call that the
  function's specification lets it keep** (7.1.4p5's "directly or
  indirectly": `strtok(NULL, …)` writing into the buffer of an earlier
  call, 7.24.5.8; a stream's buffer given to `setvbuf`, 7.21.5.6), has
  origin `prog`. **A write needs write authority**: 7.1.4p5 lets a
  function modify an object reachable by another thread only through a
  non-`const` argument, so a write through an argument the
  specification only reads through (`memcpy`'s source, `strlen`'s
  string, any pointer to `const`) has origin `env`, and a race with it
  is the environment's violation (`envBad`), not the program's; reads
  through such an argument are `prog` as above. A contract test has a
  library write through a `const` argument racing with another
  thread's read and expects `envBad`. The contract marks each
  operation's origin, and a contract that keeps a caller's pointer
  marks the later accesses through it `prog`. It is the calling thread's access, made for the
  program, and a race with it is the program's data race: `wrong`, as
  in C17, where `memset(p, …)` on one thread and an unsynchronised read
  of `*p` on another race;
- **stream locks.** Each stream has a reentrant lock that every
  function that reads, writes, positions or queries the position of the
  stream takes while it accesses it (7.21.2p7–8). The pinned glibc's
  lock is a lock word taken with `lock cmpxchg` and released with
  `xchg`, so a release and the next acquisition order the threads'
  other memory too, which C17 does not promise (strengthening 1.2.22,
  outside the C17 corollary, 6.2). So the contract
  of each such function performs `syncAcq` on the stream's `obj` key
  (all its releases so far) before **the accesses it makes under the
  lock** and `syncRel` after them, **on the paths that take the lock**.
  Accesses made before the lock is taken are not ordered by it (on the
  pinned glibc `fputs` scans its string with `strlen` before taking
  the lock; section 12, round 102). **The stream lock has an
  owner and a depth** in the stream generation's contract state, as a
  recursive mutex has (the pinned lock records the owning thread and a
  count, and a thread that already owns it only adds to the count, at
  `0x84157` in `_IO_file_underflow` and likewise in the other paths):
  the step that takes it is enabled only when there is no owner, or
  the caller owns it (depth + 1, with no `syncAcq`); the release
  lowers the depth and performs `syncRel` and clears the owner only at
  zero. **The depth is the pinned lock's count, an integer that a free
  lock keeps**: taking a free lock by `flockfile` or a stream
  function sets the owner and adds one to the count, which it does not
  reset, so a count left below zero (by the reopen below) stays off by
  one; but **`ftrylockfile` sets the count to 1** when it takes a free
  lock (the store at `0x55142`), which repairs it. A regression makes
  the unheld caller-managed reopen of 2.6 and then, on one run, a
  `ftrylockfile`/`funlockfile` pair, after which a peer's
  `ftrylockfile` succeeds (observed), and on another a
  `flockfile`/`funlockfile` pair, after which it returns `EBUSY`. `flockfile`, `ftrylockfile` and `funlockfile` (POSIX.1-2017,
  XSH `flockfile`) take and release the same lock on their own: a
  thread that holds it through `flockfile` can still call the stream's
  functions, which only nest, while another thread's call on that
  stream, and a null flush reaching it, **on the paths that take the
  lock**, block until the last `funlockfile`; `ftrylockfile` returns
  nonzero instead of blocking. **`funlockfile` by a thread that does not own the lock is the
  program's undefined behaviour** (XSH `flockfile`: "the behavior is
  undefined if a thread other than the current owner calls the
  `funlockfile()` function"), so that call goes `wrong`, with no change
  of depth and no `syncRel`; a test has a peer unlock a stream that
  another thread holds and expects `wrong`. The pinned `_IO_flockfile` takes the lock
  whatever the stream's locking mode (`lock cmpxchg` at `0x54f5f`), but
  a caller-managed stream's functions skip it (below), so on such a
  stream another thread's nonempty `fwrite` and `fflush(NULL)` complete
  while the explicit lock is held, with no `syncAcq`, and their
  accesses race with the holder's unless the program orders them. A
  test has a worker make both calls on a caller-managed stream while
  its creator holds it through `flockfile`, and checks that they
  complete. A
  regression holds a stream through `flockfile` on one thread, makes a
  nested `fwrite` on it, and checks that another thread's `fwrite`
  completes only after the `funlockfile`. The pinned `fwrite`
  returns before locking when `size` or `nmemb` is zero, so that path
  has no channel operation and orders nothing. **An input call can
  flush `stdout`**, a stream it does not take as an argument. C17
  7.21.3p3 says characters of a line-buffered stream are intended to be
  transmitted when input is requested on an unbuffered stream, or on a
  line-buffered one that needs characters from the host. The pinned
  `_IO_file_underflow` (at `0x840e0`) does this: when the stream it
  fills is unbuffered or line-buffered, it takes `stdout`'s lock
  (`lock cmpxchg` at `0x84166`, skipped for `_IO_USER_LOCK`) **before**
  it looks at `stdout`'s mode; then, only if `stdout` is linked,
  line-buffered and writable (the test at `0x84192`), it writes
  `stdout`'s pending output (the call at `0x84382`); and it releases the
  lock (`xchg` at `0x841da`) in either case, before it reads. So the
  contract of an input call that refills an unbuffered or line-buffered
  stream always performs, in default mode, the `syncAcq` and `syncRel`
  on `stdout`'s `obj` key (the lock hand-off), and, only when `stdout`
  is line-buffered and writable, `stdout`'s flush steps between them:
  its accesses to `stdout`'s state and buffer and the output event of
  its pending bytes, before the input event. **The mode test is a read
  in every case**: the refill reads `stdout`'s flags (first for
  `_IO_USER_LOCK`, then for the mode) whether or not it flushes, so the
  contract records that read of `stdout`'s state separately from the
  conditional flush, with origin `prog` for a caller-managed `stdout`,
  whose lock it skips. A regression has another thread change
  `stdout`'s flags with no ordering (a `setvbuf` on the caller-managed
  `stdout`) while a refill that does not flush runs, and expects the
  race. A buffered `fputc` that has room in the write buffer is the
  no-race control: the pinned fast path writes only the write pointer
  and a buffer byte (`0x7f3b9`–`0x7f3bd`), not the flags, so it does not
  race with the refill's read. Observed: with `stdout` line-buffered, `stdin`
  unbuffered, and both output streams appending to one file, `printf("x")`,
  then `fgetc(stdin)`, then a write of `y` to `stderr` leave `xy`. A
  regression checks that the pending bytes appear before the input
  call returns, and another, with `stdout` fully buffered, that they do
  not, and that the lock hand-off still happens: a plain write before
  one thread's `fwrite` to the fully buffered `stdout` and a read after
  another thread's later `fgetc` on unbuffered `stdin` do not race. **`fflush(NULL)` acts on
  every stream** (7.21.5.2p3: all streams for which the behaviour is
  defined), **and returns `EOF` if any of them failed** (7.21.5.2p4):
  the pinned `_IO_flush_all` keeps an `EOF` from a stream's write
  (`0x85d25` to `0x85d2d`) and a nonzero result of an input sync
  (`0x85c32` to `0x85c39`) as its result while it goes on to the later
  streams, so the contract's result is `EOF` when any stream's flush
  fails or any input sync returns nonzero, and 0 otherwise, with every
  later stream still flushed; a regression has a failing stream (a
  foreign cookie stream whose write fails) before a buffered one, and
  checks the `EOF` result and the later stream's output. Its traversal: its contract is, for each open output or update stream
  whose last operation was not input, in an order the environment
  chooses, that stream's steps as for a one-stream call (its `syncAcq`,
  its accesses to the stream's state and to a `setvbuf` buffer, its
  `syncRel`, in default mode; in caller-managed mode the same accesses,
  with origin `prog`, and only the lock and the channel operations
  left out, since the pinned `_IO_flush_all` skips just the lock for
  `_IO_USER_LOCK`, at `0x85c92`, and still flushes; a test checks that
  a caller-managed stream's buffered output is written by
  `fflush(NULL)`). **Lock
  traversal is separate from the flush**: the pinned `_IO_flush_all`
  takes the lock of every default-mode stream (at `0x85caa`) before it
  looks at the stream's state, input-only streams included, so the
  contract performs the `syncAcq` and `syncRel` on every open
  default-mode stream, and the flush accesses only on the eligible ones.
  **The eligibility test reads every stream's state**: to decide
  whether to flush or sync, the pinned `_IO_flush_all` reads the
  stream's orientation and buffer pointers (`0x85cc4` to `0x85cf2`) on
  every stream it visits, a caller-managed one included, whose lock it
  skips. **The reads follow the branch taken**: for a stream with a
  negative descriptor and no pending output, the pinned `_IO_flush_all`
  branches at `0x85ce4` before it reads either input buffer pointer, so
  the contract records only the reads of the path the stream's state
  selects (section 12, round 110). A caller-managed, byte-oriented
  input cookie stream with a negative descriptor and no pending output
  is the no-race control: a fast-path `fgetc` writes only the input
  read pointer (`0x7f904`), which that path does not read. So the
  contract records those reads on every visited stream,
  with the same origin as the stream's other accesses (`prog` for a
  caller-managed stream), apart from the conditional flush and sync
  effects; a concurrent `fgetc` on a caller-managed input stream then
  races with a null flush that finds nothing to sync, and a regression
  checks that race.
  **The whole traversal holds the stream-list lock.** The pinned
  `_IO_flush_all` takes glibc's `list_all_lock` (the `lock cmpxchg` at
  `0x85b9d`) before it walks the list of open streams and releases it
  after the walk (`0x85b9d` to `0x85d6e`), whatever the streams'
  locking modes. The same lock is taken when a stream is linked into the
  list and unlinked from it (`_IO_link_in`, `_IO_un_link`). The design
  gives the list lock its own contract-state key, `streamList`, separate
  from every stream's `obj` key: the `fflush(NULL)` contract performs
  `syncAcq` on `streamList` before the first stream's steps and
  `syncRel` on it after the last, and the contracts that open or close a
  stream (`fopen`, `fdopen`, `freopen`, `tmpfile`, `fclose`) perform the
  same pair around their list update. **The unlink nests the stream
  lock inside the list lock**: `fclose` calls `_IO_un_link`, which takes
  `list_all_lock` (at `0x846fc`) and then, for a default-mode stream,
  the stream's own lock (at `0x84755`), so the close contract's unlink
  step takes `streamList` first and then the stream's lock with the
  owner rule (blocking while another thread holds it, nesting for the
  caller), and keeps `streamList` while it waits; a three-thread
  schedule has a peer hold the stream through `flockfile`, the closer
  block in the unlink, and a third thread's `fflush(NULL)` block before
  its traversal until the peer's `funlockfile` lets the close finish.
  **The list lock has an owner and
  a depth in contract state**, as a recursive mutex has (the pinned
  `_IO_flush_all` compares the owner with the caller and only adds to
  the count when they match, `0x85b8d` to `0x85bc5`): the step that
  takes it is enabled only when there is no owner, recording the caller
  and performing the `syncAcq`, or when the caller owns it, adding one
  to the depth with no channel operation; a release lowers the depth,
  and only the outermost one clears the owner and performs the
  `syncRel`. So a stream callback that opens a stream during the
  caller's own null flush (a foreign component's `fopencookie` stream
  whose write function calls `tmpfile()`) nests instead of blocking; a
  regression flushes such a stream with `fflush(NULL)` and checks that
  the call completes. **A callback that ends its thread releases the
  flush's locks**: if a stream callback (a foreign `fopencookie` write
  function) calls `thrd_exit` during `fflush(NULL)`, the pinned glibc
  runs `flush_cleanup` (at `0x84610`) in the unwind, which releases
  `list_all_lock` **once**, by the ordinary counted release, and the
  stream lock once **only if** the flush's current stream is recorded
  (`run_fp` non-null) and that stream is default-mode (no
  `_IO_USER_LOCK`). A caller-managed stream's explicit `flockfile` hold
  is therefore kept, and so is a default-mode stream's lock when a
  nested `fflush(NULL)` inside the callback has cleared `run_fp` before
  the outer callback exits (observed for both: a peer's `ftrylockfile`
  returns `EBUSY` after the join). So the contract keeps the flush's
  current stream as contract state, cleared at the end of each stream's
  step, nested flushes included, and its unwind (phase 1 of `thrd_exit`,
  2.1) performs one counted release of `streamList`, and of the current
  stream's lock under those two conditions, before the thread ends
  (the depth lowered by one, with the `syncRel` and the owner's
  clearing only when it reaches zero), and later flushes and stream
  operations proceed (observed: the worker is joined with status 42,
  the stream's lock can be taken again, and a second `fflush(NULL)`
  completes); a hold the thread had before the flush survives (observed:
  with the worker already holding the stream through `flockfile`, a
  peer's `ftrylockfile` still returns `EBUSY` after the join).
  Regressions run those sequences and the caller-managed and nested
  cases. **The second pass of the exit-time cleanup has the same
  unwind.** `_IO_cleanup` registers `flush_cleanup` again for its
  second pass (`0x85e77`). It records each visited stream in `run_fp`
  (`0x85f56`) and clears it after the stream (`0x85f3b`). So a
  second-pass callback (a foreign seek function called by the
  unbuffering sync) that calls `thrd_exit` gets the same counted
  releases: one release of `streamList`, and one of the visited
  stream's lock if that stream is default-mode. The contract keeps the
  second pass's current stream as the same contract state. A
  regression gives a default-mode `fopencookie` stream a seek callback
  that calls `thrd_exit` during an explicit `exit`. A surviving worker
  joins that thread, checks that its `ftrylockfile` of the stream
  succeeds, and ends the process with `_Exit` (it was observed to
  succeed on the pinned runtime). A null flush spans several environment steps (one per
  stream lock it takes, and it may block on a stream lock another
  thread holds), and while its caller owns the list lock, another
  thread's null flush, and its open or close, block before their
  `syncAcq`. Two null flushes are then ordered
  one after the other even when every stream is caller-managed, so their
  accesses (with origin `prog`) to a caller-managed stream's state and
  buffer do not race, as they do not on the hardware (strengthening
  1.2.22, which covers this lock too). A regression has two threads each
  call `fflush(NULL)` with only caller-managed output streams open, one
  with buffered output, and checks that no race is reported and that the
  output is written once. Its fixed schedule starts the second flush
  while the first owns the list lock (the first is held inside its
  traversal by a default-mode stream whose lock a third thread holds
  through `flockfile`), and checks that the second does not enter its
  traversal until the first has released the list lock.
  A payload write before one thread's `fgetc` on an input stream is
  then ordered before a read after another thread's later
  `fflush(NULL)` (strengthening 1.2.22, as for the other stream
  locks), which a test checks with an input-only stream. **It also
  syncs input streams**, a runtime departure recorded in
  `docs/TRUST.md`: C17's null flush covers output and update streams
  only, but the pinned `_IO_flush_all` calls the stream's sync
  operation (at `0x85c2f`) on input streams too, **only when unread
  input remains** in the stream's buffer, pushed-back characters
  included (the read pointer is below the read end), **and the stream
  has a file descriptor** (a negative `_fileno`, as for an `fmemopen`
  stream a foreign component supplies, skips the sync: after reading
  `a` and pushing back `X`, `fflush(NULL)` leaves `X` as the next
  character); a stream whose
  buffered input is exhausted is still locked and released by the
  traversal, but not synced (observed with a pipe: after reading its
  only byte, `fflush(NULL)` leaves a cleared `errno` at 0; with one byte
  unread, or with a byte pushed back by `ungetc` after reading the only
  one, it sets `ESPIPE`). A regression flushes an exhausted pipe stream
  with `errno` shared and cleared, and checks that `errno` stays 0 and
  that no race is reported against a concurrent read of `errno` after
  a release, and that the lock hand-off still orders a payload. When
  input remains, the sync drops pushed-back
  characters and buffered input and repositions the file at the
  logical position (observed: after reading `a` from a seekable file
  holding `abcdef` and `ungetc('X')`, `fflush(NULL)` makes the next
  `fgetc` return `a`, not `X`). **A non-seekable input stream behaves
  differently** (observed with a pipe holding `abcdef`: after reading
  `a` and `ungetc('X')`, `fflush(NULL)` returns 0, sets `errno` to
  `ESPIPE`, and the next reads return `b` and `c`): the pushed-back
  character is dropped, the buffered input is kept, and `errno` is
  written: a `tlsPriv` write before `errno` is shared, and, once the
  thread has evaluated `errno` (2.3), an ordinary write of the shared
  block with origin `prog`, so a caller that cleared `errno` before the
  flush sees `ESPIPE`, and an unordered read through a published
  `&errno` races. A regression shares `errno` before the pipe flush and
  checks both. **Wide-oriented input streams differ** (the sync of a
  wide stream works on its wide buffer): after `fgetwc` reads `a` and
  `ungetwc(L'X')`, `fflush(NULL)` on a seekable file makes the next
  `fgetwc` return `b` (the pushback dropped, the position after `a`),
  and on a pipe it sets `errno` to `ESPIPE` but keeps the pushback, so
  the next two wide reads return `X`, then `b` (observed, GCC 11.5.0 and
  the pinned glibc). The contract has a wide-stream branch with those
  results, and wide variants of the seekable and pipe regressions check
  them. The contract updates each stream by
  its kind, and regressions check the `fgetc` results for a seekable
  file and for a pipe, and `errno` after the pipe case. A test has two
  threads with one buffered output stream each and a caller-provided
  buffer, and a third that calls `fflush(NULL)`; the flush orders after
  each stream's earlier writes. **Stream state has generations**, like a mutex's: a stream's state (its `obj` key, its
  locking mode, its buffer) is created when it opens (`fopen`,
  `fdopen`, `freopen`, `tmpfile`, and `stdin`, `stdout` and `stderr` at
  startup) and retired by `fclose`, **and by `freopen`'s close of the
  old file even when the reopen then fails** (7.21.5.4p4–5 separate
  the steps; the pinned glibc closes the old descriptor when reopening
  on a nonexistent path fails, returning null, observed); a test makes
  that failed `freopen` and checks that a later `fflush(NULL)` neither
  visits the old stream nor acquires its channel. **A failure before
  the close retires nothing**: the pinned `freopen` can return null
  without closing or unlinking the stream, as for a foreign component's
  `open_memstream` stream (observed: after the failed reopen, `fputs`
  and `fflush` on it still append to its buffer). So the contract
  retires the stream at the close step, not at the null result: a
  failure that comes before the close leaves the stream open, with its
  generation, lock, locking mode and buffer. **Membership of the null
  flush's list is tracked apart from being open**: a stream can be open
  and not on the list that `fflush(NULL)` traverses, as a foreign
  `open_memstream` stream is on the pinned glibc (section 12, round 103).
  A regression makes that failed reopen of an `open_memstream` stream
  and checks that a later write and flush on it reach its buffer, and
  that `fflush(NULL)` skips it. **A successful
  `freopen` keeps the lock.** It reuses the same `FILE` object
  (observed: it returns its argument), so the lock is a property of the
  `FILE` object, not of the file association: its key, its releases so
  far, and its owner and depth survive the reopen, which starts a new
  file association (state and buffer) and resets the locking mode to
  default (observed: `__fsetlocking(f, FSETLOCKING_QUERY)` gives
  `FSETLOCKING_INTERNAL` after reopening a caller-managed stream).
  **Reopening a caller-managed stream releases the lock once**: the
  pinned `freopen` skips taking the lock on entry, since the stream is
  caller-managed, and releases it on return, since it no longer is. So
  the contract lowers the depth by one at the return, **whether or not
  the caller holds the lock**, with the `syncRel` and the owner's
  clearing when it reaches zero. When the caller holds it (through
  `flockfile`), that ends one level of the caller's hold. When nobody
  holds it, the count goes to −1 with the lock free (1.2.26), so the
  next thread to take it by `flockfile` or a stream function (count 0)
  keeps it through its matching release, and every other thread's
  acquisition then blocks for good, **in a non-nested sequence**: a
  `ftrylockfile` instead sets the count to 1, so its `funlockfile`
  releases the lock, and two nested `flockfile` calls raise the count
  from −1 to 1, so the first `funlockfile` brings it to zero and
  releases it (observed: a peer's `ftrylockfile` then succeeds)
  (observed: held at depth one, a peer's `ftrylockfile` fails before the
  reopen and succeeds after it, with no `funlockfile`; held at depth
  two, it still fails after the reopen and succeeds after one
  `funlockfile`; not held, after the reopen and one balanced
  `flockfile`/`funlockfile` pair on the main thread a peer's
  `ftrylockfile` returns `EBUSY`, and still does after two more pairs,
  while the same sequence on a default-mode stream returns 0).
  **The relink takes the lock in either mode.** After closing the old
  file and resetting the locking mode, the pinned `freopen` links the
  stream into the list again (`_IO_link_in`), which takes the
  stream-list lock and then the stream's own lock, now in default mode.
  So the contract's relink step performs the `syncAcq` and `syncRel` on
  `streamList` and, between them, on the stream's `obj` key with the
  owner rule above: it blocks while another thread owns the lock,
  nests when the caller owns it, and then hands off as any stream
  operation does (observed: `freopen` on a caller-managed `tmpfile`
  that a peer holds through `flockfile` returns only after the peer's
  `funlockfile`). Regressions: a caller-managed stream that a peer holds
  through `flockfile`, whose `freopen` does not return before the
  peer's `funlockfile` and then orders after the peer's earlier plain
  write; a default-mode stream held through `flockfile` and
  reopened, whose peer's `ftrylockfile` returns nonzero until the
  original owner's `funlockfile`; a caller-managed stream held at
  depth one and reopened, whose peer's `ftrylockfile` then succeeds;
  the same at depth two, which needs one `funlockfile`; an
  unheld caller-managed stream reopened, whose next `fwrite` takes the
  lock; and the same unheld reopen followed by a balanced
  `flockfile`/`funlockfile` pair, after which a peer's `ftrylockfile`
  returns nonzero, with a default-mode control that returns 0. The lock ends with the `FILE` object, at `fclose` or at
  the close step of a failed `freopen`; a later stream at the same `FILE *`
  address starts a new generation, with a fresh key and the default
  locking mode, and inherits neither the old releases nor a
  caller-managed mode. A test closes a caller-managed stream and opens
  a new one that the runtime places at the same address, and checks
  that the new one takes the lock and orders nothing from the old
  stream's last release. **The locking mode is stream state**: a stream switched to caller-managed locking
  (`__fsetlocking(stream, FSETLOCKING_BYCALLER)`, a glibc extension that
  a foreign component may call before passing the stream on) sets
  `_IO_USER_LOCK`, and the pinned `_IO_fwrite` then branches around the
  lock (at `0x781a5`) even for a nonempty call. The contract keeps the
  mode per stream and, in caller-managed mode, performs no lock, no
  drain and no channel operation; its accesses to the stream's state
  are then made on the callers' behalf, who are responsible for the
  locking in this mode: they have origin `prog`, as accesses through a
  call argument do (2.6), so two threads that use the stream without a
  lock of their own race, and the race is the program's (`wrong`), not
  the environment's. Tests: a nonempty `fwrite` on such a stream
  between a payload write and a flag store leaves the payload read
  racing, and two unprotected writers on one such stream go `wrong`
  (checked as `wrong`, not `envWrong`). On a
  stream in the default mode, the ordinary nonempty,
  non-recursive path takes the lock with `lock cmpxchg` and releases it
  with `xchg`, so its list has a `drain` at both ends as well. Tests: an
  empty `fwrite` by the writer between a payload write and a relaxed
  flag store, with a reader that sees the flag, then makes a nonempty
  operation on the same stream and reads the payload, which must still
  race (an invented release on the empty path would order it); and a
  nonempty `fwrite` drains the caller's pending stores. Concurrent `fwrite` calls on one stream are then ordered, and
  their writes into a buffer given to `setvbuf` (origin `prog`) do not
  race. A test runs two threads writing to one stream that has a
  caller-provided buffer;
- **the exceptions of the function descriptions** (7.1.4p5 defers to
  them): `strtok` "is not required to avoid data races with other calls
  to the `strtok` function" (7.24.5.8p6), and likewise `rand` and
  `srand` (7.22.2.1p3, 7.22.2.2p3), `strerror` (7.24.6.2p3),
  `tmpnam` with a null argument (7.21.4.4p4: such calls "may introduce
  a data race with each other"; the pinned glibc writes the result into
  one static buffer, so those writes have origin `prog`, while `tmpnam`
  with a caller's buffer writes only that buffer), and
  `getenv` with respect to threads that modify the environment list
  (7.22.4.6p2). **The list is not exhaustive**: the rule is that every
  C17 clause permitting a library race gives the accesses it covers
  origin `prog`, and that includes `setlocale` with the
  locale-sensitive functions (7.11.1.1p5), the time conversion
  functions that share static results (7.27.3p1), and conversions
  using the same implicit `mbstate_t` (7.28.1p1); each contract that
  models such shared state names the clause. A test races `localtime`
  with `gmtime` on another thread, two different functions sharing one
  static result, and expects `wrong`. These clauses waive the library's duty to avoid the
  races; they do not make every concurrent pair of calls race. An
  implementation may still serialise its state or keep it per thread.
  So the contract of such a function says what internal state it
  accesses, and those accesses have origin `prog`. Then `wrong` comes
  only from actual unordered conflicting accesses: two concurrent
  calls race exactly when the contract's accesses conflict and are not
  ordered. Marking them `env` would make `envBad` of a race that C17
  leaves to the program, a stronger library contract than C17, and
  `Safe` would not cover it. The `strtok` test uses a contract with one
  shared mutable position, as glibc's `strtok` has;
- any other access (memory the environment reaches on its own, such as
  a foreign unit's globals, or anything outside 7.1.4p5's allowance) has
  origin `env`. A race with it is the environment's contract violation,
  `envBad`. Foreign code that races with the units in this way is a
  foreign component breaking its contract, which the refinement theorem
  already excuses.

The rule applies in both orders (3.3). Safety (`Sem.Safe`) then covers
the units' races and the races of calls they make with their own
arguments. This is decision D3.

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

### 6.1 The existing statements stay, with their scope stated

`RefinesStatement`, `NoStuckStatement` and `SafeStatement` relate
`Open.lts`, a single machine state, to `C.openLTS`, a single thread.
They remain true and useful for executions in which the process has one
thread. With a `pthread_create` among the external calls, the sequential
semantics treats it as an opaque call under its sequential contract,
and the sequential target model has no second processor. So the
statements say nothing about real executions once a second thread
exists. `docs/TRUST.md` and the module documentation of
`Correctness.lean` say so in PR C6. **The proposal is not to change
their statements in this milestone, and to keep them** (decision D4).
They are not corollaries of the concurrent ones. Forbidding `spawn` does
not make the two source semantics equal: the concurrent machine has
undefined behaviour the sequential one lacks (mixed-size atomic access,
1.2.6), and a `wrong` state excuses the target. The `atexit` handlers
that reach the last thread's TLS (2.1) are a different case: the TLS
PR's sequential semantics already ends the initial thread before
process exit with `EnvOp.threadExit`, which is `envBad`, and
`Beh.Improves` excuses the target after `envBad` as after `wrong`.
`EnvBadOps.threadExit` rejects that operation before any handler runs,
while the concurrent machine runs the handlers and goes `wrong` only
at a handler's access to the retired TLS. So in that case the
sequential verdict comes at an earlier prefix and excuses more, and
the concurrent theorem constrains the longer prefix. The mixed-size
case goes the other way. So for single-threaded programs neither
theorem implies the other.
A corollary would need hypotheses that exclude exactly those cases, and
it would be weaker than what is already proved. The two families state
different things about different semantics, so keeping both is not a
compatibility shim. What can be shared is the proof: the sequential
simulation proofs are the per-thread part of 7.2.

### 6.2 The concurrency statements

New file `VerifiedCCSpec/ConcCorrectness.lean`, with the same premises
as the existing statements and the concurrent semantics on both sides:

```lean
namespace VerifiedCC.Main

/-- The initial states of the concurrent source for the loaded image:
one thread (thread 0) in the state `ImageStart` gives, with the
initial thread's TLS instances (`Linked.mainTls`), **the checked TLS
template's symbol-to-offset map** (`L.tlsTemplate`, kept in the state
for every later `spawn`, 2.3), no histories (every
location starts with its implicit initial entry, 3.2), empty race
records and channels, and the empty trace. -/
def ConcImageStart (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) (s₀ : MachineState)
    (c : C.Conc.CState × List C.Conc.TEvent) : Prop := …

/-- **The concurrency theorem (refinement), its statement.** Every
behaviour of the loaded image under x86-TSO, with any number of threads
the environment creates, is permitted by a behaviour of the concurrent
C semantics of the source units. A data race of the units is undefined
behaviour of the source (5.1.2.4p35), so it is covered by the
version with undefined behaviour: after a prefix at which some source
execution races, the target is unconstrained. -/
def ConcRefinesAt (T : Target) (compile : Compiler) : Prop :=
  ∀ (E : C.Conc.EnvSpec) (units : List (Opts × Ast.Program)) (sites : HelperSites) (bases : List (List Nat))
    (foreign : List Link.Component) (envRet : Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState) (tls : Tso.TlsArea),
    LinkedFromSites compile units sites bases foreign envRet L → (srcOf T units).WF →
    Open.LinkLoaded L st (ifaceOf T units) s₀ → Tso.MainTls L st s₀ tls → Tso.PageMapped L st tls s₀ → E.LibatomicOK →
    HelperRefsOK sites units L →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    ∃ c₀, ConcImageStart T units L s₀ c₀ ∧
      Refines (Tso.lts (Tso.image L.tlsTemplate (Open.image L st (ifaceOf T units)) (Tso.sitePCs L sites))) (Tso.init s₀ st tls)
        (C.Conc.lts (srcOf T units) sites E) c₀

/-- **No unexpected stuck states, concurrent.** As `NoStuckStatement`. -/
def ConcNoStuckAt (T : Target) (compile : Compiler) : Prop :=
  ∀ E units sites bases foreign envRet L st s₀ tls,
    LinkedFromSites compile units sites bases foreign envRet L → (srcOf T units).WF →
    Open.LinkLoaded L st (ifaceOf T units) s₀ → Tso.MainTls L st s₀ tls → Tso.PageMapped L st tls s₀ → E.LibatomicOK →
    HelperRefsOK sites units L →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, ConcImageStart T units L s₀ c₀ ∧
      ∀ bt, Behaves (Tso.lts (Tso.image L.tlsTemplate (Open.image L st (ifaceOf T units)) (Tso.sitePCs L sites))) (Tso.init s₀ st tls) bt →
        ∃ bs, Behaves (C.Conc.lts (srcOf T units) sites E) c₀ bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr

/-- **The theorem for data-race-free programs** (PLAN.md, *Concurrency*).
If no source execution from an initial state matching the image reaches
undefined behaviour (`Sem.Safe`: in particular, no execution has a data
race of the program, `C.Conc.RaceFree`), every machine behaviour is a
source behaviour, or extends a prefix after which the environment broke
its contract (a race of the environment's among them), or is a
stack-exhaustion fault after a source trace prefix. -/
def ConcSafeAt (T : Target) (compile : Compiler) : Prop :=
  ∀ E units sites bases foreign envRet L st s₀ tls,
    LinkedFromSites compile units sites bases foreign envRet L → (srcOf T units).WF →
    Open.LinkLoaded L st (ifaceOf T units) s₀ → Tso.MainTls L st s₀ tls → Tso.PageMapped L st tls s₀ → E.LibatomicOK →
    HelperRefsOK sites units L →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    (∀ c₀, ConcImageStart T units L s₀ c₀ → Safe (C.Conc.lts (srcOf T units) sites E) c₀) →
    ∃ c₀, ConcImageStart T units L s₀ c₀ ∧
      ∀ bt, Behaves (Tso.lts (Tso.image L.tlsTemplate (Open.image L st (ifaceOf T units)) (Tso.sitePCs L sites))) (Tso.init s₀ st tls) bt →
        ∃ bs, Behaves (C.Conc.lts (srcOf T units) sites E) c₀ bs ∧
          (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨
            ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

/-- The statements for x86-64 Linux, at the C-level target of the
x86-64 instance, as `RefinesStatement` is `RefinesAt Target.x86_64_linux`. -/
def ConcRefinesStatement (compile : Compiler) : Prop := ConcRefinesAt Target.x86_64_linux compile
def ConcNoStuckStatement (compile : Compiler) : Prop := ConcNoStuckAt Target.x86_64_linux compile
def ConcSafeStatement (compile : Compiler) : Prop := ConcSafeAt Target.x86_64_linux compile
```

The sketches bind the C-level target `T` once, for `srcOf`, `ifaceOf`
and `ConcImageStart` alike, as the current `RefinesAt` does (`srcOf T`,
`ifaceOf T` and `ImageStart T` on `origin/main`).

`C.Conc.lts L E : LTS (CState × List TEvent) TEvent` is the machine of
section 3. Its `ub` states are `wrong`, which includes the units' races;
`envBad` is `envWrong`, which includes the environment's races.
`C.Conc.RaceFree` is defined separately, so that the documentation can
state the DRF reading: no execution reaches a step at which **a race
between two accesses of origin `prog`** is found (3.2, 3.3), that is,
a race of the units' accesses and of the accesses that calls make
through the units' own arguments (2.6). Such a step goes to `wrong`.
A race in which either access has origin `env` goes to `envWrong`,
whichever access comes second, so it is not counted, **unless the
same step also finds a `prog`-with-`prog` violation**: `envWrong`
applies only when every violating pair of the step involves `env`
(3.3), so `ConcSafeAt` never excuses the program's own race. `Safe` implies
`RaceFree` so defined: `Safe` excludes every execution that reaches
`wrong`. So `ConcSafeStatement` is the theorem for programs whose units
are data-race-free and otherwise free of undefined behaviour, in every
environment that keeps its contracts, including race-freedom on its own
side.

The statements also take `C.Conc.EnvSpec.LibatomicOK E`: `E`'s
contracts for the `libatomic` entry points are those of PR C4c, with
their order and alignment preconditions (2.6). **They include
the out-of-line fences.** 7.1.4p1 lets a program call
`(atomic_thread_fence)(order)` or take the function's address; GCC 11's
header declares the function apart from its macro, the frontend
special-cases only the builtin spelling, and the pinned `libatomic`
exports `atomic_thread_fence` (at `0x3180`: `lock orq $0x0, (%rsp)`,
a drain for every order, even `relaxed`) and `atomic_signal_fence`
(at `0x3190`: a bare `ret`). Their contracts are `drain` then
`afence o` for the first, and nothing for the second, so the call
keeps the C17 fence edge rather than falling to `Contract.any`. A
driver regression suppresses the macro, does message passing with
`(atomic_thread_fence)(memory_order_release)` and
`(atomic_thread_fence)(memory_order_acquire)` around relaxed
accesses, and expects no race. **The out-of-line `atomic_flag`
functions too**: 7.1.4p1 allows suppressing the macros of 7.17.8 as
well, and the pinned `libatomic` exports `atomic_flag_test_and_set`,
`atomic_flag_test_and_set_explicit`, `atomic_flag_clear` and
`atomic_flag_clear_explicit` (at `0x31a0`, `0x31b0`, `0x31c0` and
`0x31d0`: each an `xchg` of the byte, with `1` or `0`, for every order).
Their contracts follow C17's operation, not the instruction: the
test-and-set functions are an `armw` of the flag byte with the given
order (`seq_cst` for the non-explicit ones), and **the clear functions
are an `astore` of `0`** with the given order (7.17.8.2: a clear is a
store), **marked locked** (`astore … (locked := true)`, C2e): on the
source it is a store in the modification order, with the given order's
release if any; on the target it is the pinned `xchg`, which needs an
empty buffer and writes `mem` directly, as a locked instruction does
(5.2), so the clear is not left buffered. A `drain` followed by an
ordinary buffered store would allow, with the flag set and `x` zero,
A clearing the flag and then reading `x == 0` while B stores `x = 1`
and then test-and-sets the flag and finds it still set, which the
pinned runtime forbids; a target litmus checks that outcome is
forbidden. **The clears check their own order rule**: 7.17.8.2p2
forbids `memory_order_acquire` and `memory_order_acq_rel` for a clear
and allows `consume`, unlike the generic store check of 2.6 that
rejects `consume`, so the contract rejects the two forbidden orders
(`wrong`) and takes `consume` as `relaxed` (a store has no acquire
part); driver tests call `(atomic_flag_clear_explicit)(&f, o)` with
`consume` (defined) and with `acquire` (`wrong`). As
an RMW the clear would continue another thread's release sequence,
which a store does not (5.1.2.4p10). So a release clear keeps its edge
rather than falling to `Contract.any`, and invents none: a negative
test has A write a payload and release-test-and-set the flag, B clear
it with a relaxed out-of-line call, and C acquire-test-and-set it,
reading B's clear, and expects C's payload read to race; a driver regression does
message passing with `(atomic_flag_clear_explicit)(&f,
memory_order_release)` and `(atomic_flag_test_and_set_explicit)(&f,
memory_order_acquire)` with the macros suppressed. **The volatile
policy of R11 applies to them too**: suppressing the macro bypasses the
builtin lowering, and every one of these functions takes a `volatile
atomic_flag *`, so the callee cannot tell; `Intake` refuses a call to
one of them whose argument, before its conversion to the parameter
type, points to a `volatile`-qualified `atomic_flag`, as R11 refuses
the builtin forms that would lose the volatile event. **Their address
may not be taken**: `Intake` refuses any use of these functions' names
other than as the callee of a direct call, so an indirect call cannot
reach them with a visibly `volatile` argument that the check never
saw. A regression stores `atomic_flag_clear` in a `void (*)(volatile
atomic_flag *)` and expects the refusal. **A pointer that the environment supplies** to one of these functions,
or to any other `libatomic` entry point (a foreign factory's return
value, or `dlsym`'s), is outside these checks and outside `libatomic`'s
contracts: a call through it is an **ordinary foreign call** at an
environment-supplied address, under the generic foreign-call contract,
with no further promise. The pointer has the environment's provenance,
so the source's call through it is an external call at that address
(the generic rule for a call through an environment-supplied function
pointer, which C4c states if the open semantics lacks it), never
`wrong`. **The boundary matches by address on both sides.** A
resolver can return an address that no linked unit names, and
`Open.Step.extCall` intercepts only the addresses in `I.ext`, while
`AbiMatch` relates a named source call to the target by
`X.addr f = some pc`. So C4c gives the ordinary foreign-call boundary
an address form: the target's call to an address outside the units'
code is a call-out at that address, and the match compares the source
call's address with the target's PC, in place of the name. **This path
needs decision 50:b's switch**: today's `Open.Step.extCall` takes the
argument slots and the result slot from `I.ext`, which has no entry for
an address no unit names, so the target could not build the typed call
and return labels. After the switch, `callOut` and `extRet` carry raw
registers, and the address form uses them. C4c's address-matched
foreign call therefore lands after ABI-MATCH's PR C (section 9). Nothing in it is specific to `libatomic`: no
registration of the address and no contract beyond the generic one.
The environment's operations are under its memory contract,
each shared access its own step (5.2). **The object accesses of such a
call have origin `env`**, since the environment performs the operation;
only its copies to and from the unit's buffers (`*out`, `*val`, `*ret`,
`*expected`) have origin `prog`, as any call's buffer accesses do. So
nothing the environment does there makes the program `wrong`: a race
between two such calls' object accesses, whichever threads make them,
is the environment's (`envWrong`), which excuses the guarantee from
that point and is never undefined behaviour of the program (6.2).
1.2.13's checks and the volatile policy do not apply, since the unit
performs no atomic; a `volatile` flag passed to such a call gets no
`Event.vol` (1.4). These are the coordinator's rulings. A test calls
`__atomic_load` through a pointer from a foreign resolver and checks
that the source takes it as an external call under the generic
contract, and that the target makes the matching call-out at the
resolver's address and returns to the matching point; a second has two compiled threads make such calls on one
object, a load between the copy stores of a compare-exchange, and
expects `envWrong`, not `wrong`.

**Dispatch for generated calls sees the site on both sides**: the call
event carries `site : Option SiteId`, the recorded site (`none` for a
call at no recorded site), and the pending-call state keeps it on both
sides until the return. The source sets it from the elaborated unit,
where the call is at a site in `sites` (6.2), and the target from the
image, where the calling instruction's PC is that recorded site (the
relocation `compile` checked against `sites`). **The call event also
records whether the call is direct**, by **the predicate lowering
uses**: the callee is the decay of a named global function
(`.conv .functionDecay (.var (.global f))`, `Lower.lean`'s `.call`
case), which it emits as a direct `call` to the symbol; any other
callee, `(*p)` included although `*p` is a function designator
(6.5.3.2p4), it emits as an indirect `call`. The source applies that
predicate to the callee expression and the target reads the
instruction form, and `AbiMatch` compares them. The resolver regression
also calls through `(*p)` and expects the generic foreign-call
contract. Only a direct call to a
named entry point gets that entry point's contract. **A unit cannot
take the address of any of them**: `Intake` extends the flag
functions' rule below to the fences (`atomic_thread_fence`,
`atomic_signal_fence`), the sized helpers, the lock-free queries and
the generic helpers, refusing any use of their names other than as the
callee of a direct call. **The check is on the resolved assembler
symbol**, as 1.2.13's is for the generic helpers, so a declaration
such as `extern void fence_alias(memory_order)
__asm__("atomic_thread_fence");` is covered: taking `&fence_alias` is
refused, and a fixture checks it. Otherwise a unit's own indirect call to
`atomic_thread_fence`, which C17 defines, would lose its fence. It is
a completeness gap, listed in `docs/COMPLETENESS.md`. So an indirect call that reaches one of them goes through an
environment-supplied pointer and is an ordinary foreign call, even when
the resolver returns the same address that the image binds for the
named form. A test calls through a resolver-returned pointer equal to
`atomic_thread_fence`'s bound address and checks that the call gets
the generic foreign-call contract on both sides. **The site requirement
is for the four generic symbols only** (`__atomic_load`,
`__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange`):
only a call to one of them with a site gets the helper contract and its
`LibatomicOK` constraint. The sized helpers, the lock-free query, the
flag functions and the fences select their contracts by symbol, as
before, whether or not the call is at a recorded site, so a direct
`(atomic_thread_fence)(memory_order_release)` keeps its release edge;
a regression runs the message-passing test with that call. The site
does not choose a history: the key is the span (block, offset, width;
1.2.6), which the arguments give. `AbiMatch` compares the site like any
other argument.
**What
the static check cannot see is treated as non-`volatile`.**
`(atomic_flag_clear)((void *)&f)` reaches the `volatile atomic_flag *`
parameter through `void *`, which C17 allows, with no non-volatile
lvalue ever accessing `f`. The callee and the source cannot tell, so
the call is an ordinary atomic access with no `Event.vol` (1.4). The
same holds for a cast-hidden `volatile` object at any `libatomic`
helper. Regressions:
- `(atomic_flag_clear)(&f)` and `(atomic_flag_test_and_set)(&f)` on a
  visible `volatile atomic_flag f` are refused by `Intake`;
- the same calls through a `void *` round trip are defined, with no
  `Event.vol`;
- `union { volatile _Atomic int v; _Atomic int x; }` is refused by
  `Intake`, as every union with overlapping `_Atomic` members is (1.2.6);
- a generic helper load of a `volatile _Atomic int` member of a
  non-volatile structure through `void *` is defined, with no
  `Event.vol`. Since x86-TSO
orders the fence pattern anyway, a target store-buffering test also puts
`(atomic_thread_fence)(memory_order_relaxed)` between each thread's
store and load and checks that `r1 == r2 == 0` is forbidden, which an
inline relaxed fence (nothing) would allow. That includes
the **lock-free query**, `__atomic_is_lock_free(size, ptr)`, which the
frontend emits when it cannot fold the question. Its contract makes no
memory operation and returns the pinned runtime's answer, a function of
the size and of the address's alignment, so repeated queries agree.
C17's guarantee is about types (7.17.5.1p3: "the result of the lock-free
query shall be consistent for all pointers of the same type"). The GNU
query is address-sensitive, and alignment does not settle it: a type's
alignment is only a minimum, so a 3-byte `_Atomic` structure can sit at
offset 0 of an aligned word (word path, lock-free) or at offset 15
(lock path, not lock-free), and the pinned runtime answers true and
false for two separately placed objects of that type at offsets 0 and
15 of a 16-byte-aligned buffer (not an array of them, whose stride 3
puts element 2 at offset 6, across an 8-byte boundary inside the
aligned 16-byte word). The query makes no access, so it is not refused, though intake refuses every atomic operation on such a type (1.2.13). **For
sizes up to 8 other than 1, 2, 4 and 8 the runtime does not meet
7.17.5.1p3** (for sizes above 8 the pinned query returns false
unconditionally, the branch at `0x2f18`, so a 9-, 16- or 24-byte type
is consistent, though for 16 bytes see below), and the semantics follows the runtime: the contract
returns its address-sensitive answer. That is a documented departure
of the environment, recorded in `docs/TRUST.md`. **A second departure
is the 16-byte answer**: on the resolved AVX/CX16 path (5.2) the
operations on an aligned 16-byte object are machine atomics, with no
library lock, but the pinned query returns false. The answer is
consistent for the type, since every pointer to it gets false. The
departure is that the answer does not describe the lock-free
implementation actually selected, which 7.17.5.1p3 asks it to do. It is
recorded in `docs/TRUST.md` beside the first, and a program that relies
on the answer to tell whether those operations take a lock is outside
what the runtime gives. **For the sizes 1, 2, 4, 8 and 16 the answer is
consistent for C17's objects, not for every address**: GCC raises the
alignment of an `_Atomic` type of those sizes to its size, so every
object of such a type is naturally aligned and every query on it gets
the same answer, as 7.17.5.1p3 requires. **Except for an `_Atomic`
aggregate formed before its base type was complete**: GCC 11 keeps the
base type's alignment then, and the pinned frontend models the same
variant, so a four-byte atomic structure of alignment 1 is
address-sensitive too: the pinned runtime answers true at offset 1 and
false at offset 15 for two pointers of the same type. That is a third
departure from 7.17.5.1p3, recorded with the others in
`docs/TRUST.md`, and a test queries such a type through the public
`atomic_is_lock_free` at both offsets. The raw GNU builtin on a
pointer that is not naturally aligned is still address-sensitive: for
width 4, the pinned runtime answers true at offset 1 of an aligned
8-byte word (inside one aligned word, the word path) and false at
offset 15 of a 16-byte-aligned buffer (across the 16-byte boundary,
the lock path). At offset 7 it answers false too, but that placement
is inside an aligned 16-byte word and in no aligned 8-byte word, the
mixed placement, whose operations intake refuses for the types that reach it (1.2.13). Such a pointer cannot point
to an `_Atomic int` (6.3.2.3p7), so this is a GNU contract outside
C17, and the contract returns the runtime's answer there too. Tests
query two separately placed objects of that type at offsets 0 and 15
of a 16-byte-aligned buffer and expect the runtime's two answers, query an `_Atomic int` twice,
query an aligned 16-byte `_Atomic` aggregate (R13; until then the
builtin on ordinary storage) on the dispatch path the operation tests
use, expecting false, and call
`__atomic_is_lock_free(4, p)` with `p` at offsets 1, 7 and 15 of a
16-byte-aligned buffer, expecting true, false and false. These
under-aligned objects are used only with the query, which makes no
access, since intake refuses atomic operations on their type (1.2.13).
The lock-path operations are exercised on a 24-byte object instead.
The tests also query 9- and 24-byte
objects at several offsets, expecting false each time. Without it,
`E` could give those entry points `Contract.any`.

**`Tso.MainTls L st s₀ tls`** is the initial thread's counterpart of the
`spawn` checks (2.4). `Open.LinkLoaded` checks the image and the stack
but not `fsBase` or the TLS area, so without it even a single-threaded
program could read through `%fs` a value other than the source's
`Linked.mainTls` initialiser. It states that the initial thread's TLS
area is mapped and writable, disjoint from the image, the stack and the
guard, lies below `Mem.addrBound` and above the null page as a spawned
thread's does (2.4, the same address-range check, so no thread-local
object can be at address zero, which `Mem.ValidAddr` excludes for
every source block and which neither `Open.LinkLoaded` nor
`Tso.PageMapped` rules out),
holds each thread-local symbol's initial image at its offset
from `s₀`'s `fsBase`, at an address that satisfies the symbol's
alignment, and is reserved for the thread's lifetime. **The TLS area
is a concrete layout, `tls : Tso.TlsArea`**, passed both to the check
and to `Tso.init s₀ st tls`, which also receives the checked stack
`st`, so that the initial thread's `stack` field (5.2) is the region
`Open.LinkLoaded` checked, and reserves both for the later operations
(2.4), and the check takes the stack `st` as well, since neither `L`
nor `s₀` holds the stack's and the guard's bounds. It is a
loader assumption, listed in `docs/TRUST.md` with `Open.LinkLoaded`. A
test checks that a TLS area with valid bytes and alignment that
overlaps the supplied initial stack does not satisfy it, another that
one above `Mem.addrBound` does not either, and another that a layout
with an aligned thread-local symbol at address zero, in a mapped page
zero, does not. A
test checks that an initial state with a wrong thread pointer does not
satisfy it, and another that a layout with the right bytes at a
misaligned address does not either.

**`Tso.PageMapped L st tls s₀`** (written `Tso.PageMapped s₀` below) takes
the **linked layout** `L`, the **stack layout** `st` and the initial
thread's **TLS area** `tls` (the one passed to `Tso.init`) as well as `s₀`, since the same mapped bytes
can belong to either layout, and not only `Open.image`: the image omits
opaque foreign pieces that no unit declares, and `Linked.layoutFrom`
can encode such a piece as the same blank directive as a gap, so the
image alone cannot tell padding after `.rodata` from a foreign `.data`
piece on the same page. `L` keeps every piece's extent and section
permissions, foreign ones included. The check reads those permissions
**before rounding**: rounding a page that mixes a writable
`.data` object with `.rodata` would mark both read-only and erase the
difference the mixed-page check needs, so the check reads the original
byte permissions of the image, and the three statements run the TSO
model on the rounded image of that same checked image
(`Tso.image (Open.image L st (ifaceOf T units))`).
**The stack counts as writable bytes of the image.** `Open.LinkLoaded`
checks only that the stack's range is disjoint from the linked pieces,
so it admits a 16-byte-aligned stack top just below `.rodata` on the
same page; rounding would then make that page read-only, and an
ordinary push below the stack top, outside the guard page, would fault.
So the mixed-page check reads the stack's range from `st`, and the
range of the given `tls` area, as writable, and a page that holds a
stack or TLS byte and a read-only byte fails it. Loader regressions
build two such layouts, the stack top directly below `.rodata` in one
page, and a TLS area in the mapped tail of a `.rodata` page without
overlapping its bytes, and check that each fails `Tso.PageMapped`.
It establishes 5.2's page-granularity invariant
at the start: every 4096-byte page of the address space is either
wholly unmapped in `s₀` or wholly mapped with one set of permissions.
**The concurrent target checks permissions per page.** `Open.image`
supplies write permission byte-exactly, from the hull of the linked
image's `.rodata` (`Linked.toImage`), so a `.rodata` that ends mid-page
leaves the rest of its page writable to the sequential interpreter,
while the kernel maps the whole page read-only. The TSO model
(`Tso.image`) therefore rounds the image's permissions to pages: a
page is writable only if every mapped byte of it is writable in
`Open.image`, so the padding after `.rodata` is read-only, as on the
kernel. `Tso.PageMapped s₀` is stated over `s₀`'s mapping and the
image's unrounded permissions: every page is wholly mapped or wholly
unmapped, and **no page holds both a writable byte of the image and a
read-only one** (checked before rounding), which ordinary
linker output, with page-aligned segments, never produces. So an
ordinary image satisfies it, rounding removes write permission only
from padding the units do not own, and a writable object never shares
a containing word with a read-only byte (an aligned word never
crosses a page). Tests: the existing three-byte `.rodata` fixture,
ending mid-page, satisfies the premise and its page's padding is
read-only under `Tso.image`; a layout that puts a writable object and
a `.rodata` byte in one page fails it, and so does one that puts an
undeclared foreign component's writable `.data` piece in the page
after a unit's `.rodata`.
`Open.LinkLoaded` does not imply it, since `Link.InitMem.mapped` checks
only the bytes of each linked piece, so a mapped three-byte object can
sit in a page that is only partly mapped. The environment's
whole-page mapping changes (`Open.Scribble`, 5.2) preserve it;
allocation and deallocation are bookkeeping that leave mappings alone,
and a reprotection of bytes that stay mapped (`mprotect`) is outside
the model, since permissions come from the fixed image (5.2). It is a
loader assumption (the kernel maps whole pages), listed in
`docs/TRUST.md` with `Open.LinkLoaded`.

**The TLS template is passed to the TSO machine.** `Open.image` keeps
no TLS initialiser and no per-symbol TLS offsets or alignments. So the
statements give `Tso.image` the linker's checked template,
`L.tlsTemplate`: each TLS symbol's offset, size, alignment,
initialiser bytes (`.tdata` or zeros for `.tbss`) and volatile ranges.
`Tso.MainTls` checks the initial thread against the same template, the
`spawn` rule checks each child's area against it (2.4), and the
post-switch matcher derives a child's volatile ranges from its base and
that template (`live`, below). A test spawns a child whose `.tdata`
bytes differ from the template and expects no `spawn` transition.
**The source machine uses the same template**: `ConcImageStart`
keeps `L.tlsTemplate`'s symbol-to-offset map in the initial source
state, and the source `spawn` rule pins each of the new thread's TLS
blocks at `base + off` from that map (2.3), so both machines bind a
child's TLS objects to one link-specific layout, and 2.3's
wrong-offset regression tests that shared binding.

`E` is the thread-aware environment specification of 2.5. The
sequential statements' `C.EnvSpec` lifts to it (`C.EnvSpec.toConc`), so
a contract written for one thread is used unchanged when no thread is
spawned.
The `Behaviour.lean` notions (`Refines`, `Improves`, `Safe`) are reused
unchanged, since both sides are `LTS`s over the same event type.
**That holds only until decision 50:b's switch**
(`docs/design/ABI-MATCH.md`, its PR C). After it, `Open.lts` is
labelled by machine events (`X64Event`), and traces are compared
through the trusted `Abi.EvMatch` with `RefinesBy`, `ImprovesBy`,
`SameBy` and `Chop`. A target memory-access event is then not a C
event with the same payload. So after the switch the concurrent
statements are stated the same way, over thread-tagged events:
- `Tso.lts` is labelled by `TId × X64Event`;
- C2e's `threadEnd` and the other thread-level `Event` additions get
  their `X64Event` counterparts, which `AbiMatch` relates by identity;
- the relation is the **thread-aware lift** `Abi.TEvMatch X live (t, x)
  cs`. It holds when every event of `cs` is tagged `t` and
  `Abi.EvMatch (X.withVols live) x (cs.map Prod.snd)` holds. That is,
  one machine event of thread `t` matches the C events of the same
  thread, as in the sequential relation;
- **`live` is the set of volatile ranges of every TLS instance live at
  that point of the machine trace**, not only the acting thread's.
  The new thread's base is part of the `spawn t base` operation on
  both sides (2.4), so `AbiMatch`'s equality of operation lists
  already matches it. `spawn` may occur in the operation list of any
  event that applies one (`envStep`, `extRet`, `callIn` or
  `threadEnd`, 3.3), and `live` reads it from whichever event it is
  in. `threadEnd` ends the instance. `live` is computed from the
  trace prefix, from those operations and `threadEnd` events, the initial thread's area
  (`Tso.MainTls`) and the TLS template's volatile offsets. So an access
  by one thread to another thread's volatile TLS through a pointer is
  matched against that instance's ranges, and it cannot be erased as an
  ordinary access. That is the post-switch form of the live-TLS check
  that `Open.NoVolTouch` gives today, with the same exception for the
  recorded inline atomic instructions (5.2). **After the switch the
  exception is a checked case of `Abi.AccsMatch.skip`**: the image's
  table of inline atomic instructions goes into `X` with the volatile
  ranges, and the machine's `mem` event carries the instruction's PC,
  so `skip` may erase an access to a volatile range only when its PC is
  in that table, with no source event, as any internal access. The
  proof's correspondence with the source's atomic step is internal to
  the simulation, as for any erased access; `TEvMatch` sees neither.
  **The table is checked, not trusted to be harmless**: a genuine
  volatile load mis-recorded in it could be erased, and the erased
  trace could then match another source execution, such as one in
  which a relaxed flag skips the branch holding the load. So each entry
  is tied to checked lowering evidence: `compile`'s check, as for
  `Tso.sitePCs`, admits a PC only if it is an instruction the lowering
  emitted for an inline atomic node whose lvalue type is not
  `volatile` (the cast-hidden forms of 1.4, whose source access makes
  no `Event.vol`), and the statements take the table through that
  check. Unrecorded PCs keep the live-range rejection. A regression
  mis-tags a genuine volatile load inside a branch guarded by a relaxed
  flag and checks that the image is refused by the check, not
  matched. A post-switch regression runs the relaxed
  inline clear of a cast-hidden `volatile atomic_flag`, and a negative
  one an unrecorded store to the same flag, which is rejected. Because `live` depends on the
  prefix, C6 adds prefix-indexed forms of `Chop`, `SameBy` and
  `HasPrefixBy`, which are trusted text for Kim's review. A post-switch
  regression spawns a thread from a foreign `extRet` and from an
  `envStep`, and in each case uses the base that operation carries to
  match a peer's access to the new thread's volatile TLS;
- **C2's `xchg` case carries over, keyed by the instruction**:
  `X64Event.mem` alone carries only addresses, access kinds and bytes,
  and a `lock xadd` or `lock cmpxchg` can have the same footprint as an
  `xchg`. So the machine's `mem` event also carries a checked
  instruction-kind tag, a machine fact set from the decoded
  instruction, and only an access list tagged `xchg` that reads and
  then writes the same volatile span matches one C volatile write
  event and no read (5.2). This is a requirement on ABI-MATCH's
  `X64Event` and `AccsMatch` (its PRs B and C). C2's positive `xchg`
  regression and its negative tests for the other opcodes run against
  the post-switch matcher too.

`ConcRefinesAt` becomes `RefinesBy (Abi.TEvMatch …)`. `ConcNoStuckAt`
uses `ImprovesBy`. In `ConcSafeAt`, `bt = bs` becomes
`SameBy (Abi.TEvMatch …) bt bs`. The environment-failure case becomes
`bs = .envBad tr ∧ bt.HasPrefixBy (Abi.TEvMatch …) tr`, which also
covers a contract failure that falls inside a block matched by one
machine event. The fault case becomes
`Chop (Abi.TEvMatch …) tt tr ∧ bs.HasPrefix tr`. All three follow
ABI-MATCH's sequential statements. The lift adds no ABI rule of its own, since
each thread's events cross the boundary as in the sequential machine.
It is trusted text, so it goes into C6's Correctness diff for Kim's
review. The sketches above are written in the pre-switch form, and C6
writes whichever form main has when it lands. If the switch has
landed, C6 depends on ABI-MATCH's PR C (section 9).

The statements add to the trusted base `C.Conc.*`, `Tso.*`, the new
`EnvOp` and `Event` constructors, and `ConcImageStart`.
`scripts/main-statements.txt` gains the three statements, and
`scripts/statement-deps.sh` tracks them like the others.

**The generic helpers' provenance is a premise.** `E.LibatomicOK`
constrains the `libatomic` contracts, not their call sites, and
`LinkedFrom` runs `Link.link`, not the driver's checks. So the three
statements take `HelperRefsOK sites units L`, over **evidence the
driver passes in**, because the lowered units cannot tell a generated
call from a handwritten one (1.2.13) and `Link.Linked` keeps no dynamic
relocations. `sites` is the list of call sites that lowering generated
for builtins on types 1.2.13 accepts. The elaborated AST cannot show
which route produced a call, so the record has to come from the
lowering itself: the frontend reports, with each elaborated unit, the
call sites its builtin lowering generated (kim-em/lean-c-frontend#228,
item 3 of section 11), and the statements take the frontend's function
applied to each unit's source, `ElabWithSites src = (unit, sites)`, as
a premise, so the record is bound to that exact unit. `compile` then
checks the emitted call relocations against it, and `LinkedFromSites`,
which is `LinkedFrom` that also returns those records, ties them to
`units`. Until the frontend reports sites, every call to the four
generic symbols stays refused at intake, whatever its size. C4c adds the image's `R_X86_64_JUMP_SLOT` bindings to
`Link.Linked`, filled by `Link.link` and checked by `Open.LinkLoaded`
against the loaded memory. `HelperRefsOK` says that every reference
**from the verified units' code** in `L` to `__atomic_load`,
`__atomic_store`, `__atomic_exchange` or `__atomic_compare_exchange` is
at a site in `sites`, and that the binding those references use is the
symbol's recorded binding into the pinned `libatomic`. References from
foreign components are not checked: a separately compiled worker may
call `__atomic_load` itself (GCC lowers a load of a 24-byte atomic
object so), and that call is the worker's, under its environment
contract. A test links such a worker with a unit and checks that the
premise holds. **The checked table reaches both machines**, since
neither can recover it: lowering erases which route produced a call.
The source machine takes `sites` as an input (`C.Conc.lts (srcOf T
units) sites E`) and reads a call's `site` from it by the call's
position in the elaborated unit. The target image takes
`Tso.sitePCs L sites`, the map from a calling instruction's PC to its
site that `compile`'s relocation check establishes, and reads the
`site` of a call-out at that PC from it. All three statements use
these two inputs, so the dispatch that the site selects is the
checked one. The pre-lowering check that produces `sites` is
trusted, with its specification in the statement file. Its
definition is trusted text for Kim's review.

**The C17 corollary, with its scope.** Besides the three statements,
the validation theorem (3.1) has a C17 corollary: every **finite**
execution of the source machine (every finite prefix of a run, as 3.1
states it) is a consistent C17 execution (`C17Exec.Consistent`
of 3.1's transcription), and its race verdicts are C17's. It covers an
execution only under these hypotheses, each stated in 3.1:
- the program is the **normalised** one of 1.2 (items 1, 8, 12, 14
  and 18), and 7.17.3p13 is read for acyclicity (1.2.2, D15);
- **memory locations are bytes** and runs of bit-fields (1.2.11), so
  no two accesses of different threads touch different bytes of one
  scalar object, or of one bit-field run through representation
  accesses;
- every synchronisation it relies on has a **C17 witness** (3.1;
  "relies on" compares the violating pairs and their classifications
  with the unwitnessed edges removed, not only each step's verdict): a
  release and acquire performed by C4c's contracts for **C17** library
  functions, forming an edge C17 gives: `thrd_create`'s completion
  before the new thread starts (7.26.5.1p2), a thread's end before
  `thrd_join`'s return (7.26.5.6p2), a `mtx_unlock` before the next lock
  of that mutex (7.26.4), `call_once`'s completion before the other
  calls return (7.26.2.1p2), and a deallocation before a reallocation
  of its storage (7.22.3p2), when both the allocation that returned the
  freed storage and the reallocation are calls that C17 lets succeed. The
  allocation edge of an `aligned_alloc` with an unsupported alignment,
  which C17 makes fail, is not a witness (2.2). A condition wait contributes only its
  mutex edges, not a signal-to-waiter edge. Not witnesses: the POSIX
  functions' edges (`pthread_create`, `pthread_join`,
  `pthread_mutex_*`, `pthread_once`), stream channels, the stream-list
  and exit-handler channels (1.2.22, 1.2.27), `cnd_destroy`'s edges
  from every waiter, from its initial access and from an independent
  wake-up (2.2), foreign components'
  channels, and the split edges of a lock-path helper RMW;
- it makes no access to a zero-size allocation's result (1.2.19), and
  no compare-exchange in it compares padding or other undefined bytes,
  whether it succeeds or fails and whatever bits the padding holds
  (the settled exclusion of 3.1, with `AByte.undef` unchanged; among
  them a strong compare-exchange that fails only through resolved
  undefined bytes, 2.6);
- no folded lock-free query in it has an argument whose evaluation,
  as C17 requires it, would race or be undefined (1.2.15: the driver
  refuses side effects and atomic operations in the argument, and the
  rest cannot be seen statically);
- lifetime-end verdicts are lifetime violations, not races (1.2.10);
- it has no overlap verdict (1.2.6: an atomic access overlapping a
  history at another offset or width without being ordered after it,
  undefined by omission for C17's atomics and a restriction for the GNU
  builtins);
- every library call's **memory accesses are the ones C17 gives it**.
  An execution that takes a documented runtime departure that changes
  a call's accesses is outside the corollary, because a race that C17
  has there may be missing from the model, or the other way round.
  Examples are `tss_create`'s failure leaving `*key` untouched where
  C17 writes an indeterminate value (2.1), and the pinned allocator's
  and stream functions' extra `errno` and lock accesses beyond C17's
  (2.2, 2.6). Matching synchronisation edges is not enough;
- no `cnd_wait` or `cnd_timedwait` in it is entered with its recursive
  mutex held at depth above 1 (1.2.28): the pinned wait keeps the
  mutex, so a peer's lock can wait in the model where C17 may let it
  proceed;
- no `thrd_exit` in it, called from inside a TSS destructor,
  restarts the destructor passes (departure 1.2.30, 2.1), which can
  invoke a re-arming destructor more than `TSS_DTOR_ITERATIONS` times in
  one thread's termination, against 7.26.1p3 and 7.26.5.5p3;
- it takes **neither reset path of 1.2.29**, whether or not a later
  `call_once` reruns the function, since a finite prefix can take a
  reset and stop before the next call: (a) a program write of
  `ONCE_FLAG_INIT`'s bytes that resets a completed flag in the same
  lifetime, and (b) the runtime's reset of a flag during the unwind of
  a `thrd_exit` (or `pthread_exit`) called by an effective call's
  function (2.2), which needs no program write and can run the
  initialiser's writes twice. C17 7.26.2.1p2 forbids the rerun either
  way. A fresh flag at a reused address is not a reset and stays in.
  The retry regressions of both cases also check that their
  executions, cut just after the reset, fail this hypothesis;
- it makes **no access to storage returned by an `aligned_alloc` with
  an unsupported alignment** (2.2): C17 requires such a call to return
  null (7.22.3.1p2), so it has no object for the access, whether or not
  any allocator edge is used; and, as above, it relies on no allocator
  edge such a call enabled. Tests check fresh storage and reused
  storage separately: a write through a fresh `aligned_alloc(24, 96)`
  result, with no allocator edge, is outside the corollary, and so is
  an execution whose reuse of a freed block relies on such a call's
  acquire;
- **no atomic access in it is to foreign union storage** with
  overlapping `_Atomic` members (1.2.6): two distinct `_Atomic`
  members of one union defined only in a foreign component, both
  accessed, whose histories the span key merges. A union with one
  `_Atomic` member and an overlapping ordinary member stays in (the
  1.2.11 reading). A scope regression has a foreign component hand the
  units pointers to an `_Atomic unsigned` and an `_Atomic float` member
  of one union, accesses both, and checks that the execution fails
  this hypothesis;
- the corollary is about **memory-model consistency**, not about the
  library's results: an execution that uses a documented runtime
  departure's answer (the `aligned_alloc` success for an unsupported
  alignment, 2.2, within the two exclusions above, or the
  address-sensitive, under-aligned-aggregate and 16-byte lock-free query
  answers, 6.2) is covered by it only as a memory-model execution, as
  3.1 says, not as evidence that those answers conform.

Executions outside those hypotheses are covered only by the
refinement statements against the pinned runtime and the documented
environment (`ConcRefinesStatement`, `ConcSafeStatement`,
`ConcNoStuckStatement`), not by the C17
claim.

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

PLAN.md: "Composing per-thread proofs alone is not enough." The plan is
to put the cross-thread reasoning into one generic theorem, proved
once, which the per-thread proofs plug into:

1. **Thread-local semantics with sync events.** On both sides, define the
   semantics of one thread, in which every atomic operation, fence,
   `spawn` and `threadEnd`, **every external call boundary** (`extCall`,
   `extRet`, `callIn`, `retOut`), **every inline assembly boundary**
   (`Event.asm`, `asmStep` and `asmRet`, on `origin/main` since
   `58b175cd`: each block is an external event whose `AsmContract`
   operations are environment operations, so a block that touches
   shared memory or fences states it with the `EnvOp`s of 2.2, `armw`
   or `afence` for a locked instruction or `mfence`, and those
   operations are matched like an external call's; **this needs target
   transitions for those events**, which `Open.Step` on `origin/main`
   does not have yet: they are milestone 9's target support for inline
   assembly, a prerequisite of C7a for units with inline assembly; until
   it lands C7a covers units without it, and a two-thread test then
   checks the matching events around an assembly block that does a
   locked RMW on a shared object) and every channel operation
   (`syncRel`, `syncAcq`) is a *sync event* carrying its location,
   values and order. So the footprint obligation below is checked
   between consecutive such events, and moving a shared read from after
   a successful `mtx_lock` to before it changes the interval it falls
   in, which the obligation rejects, as 7.3 requires of calls. At each sync event, shared memory may have changed
   arbitrarily (rely), within what the thread has not got private. This
   is how the open semantics already treats an external call (the
   environment's `EnvOps`). So the sequential simulation proofs, with
   the memory bridge, extend to it. The other threads are the "rely" at
   sync events.
2. **Per-pass obligation: footprint preservation, and published
   values.** Footprints alone do not
   give step 3(c): a pass could drop `local = 1` before a release store
   of `&local`, keep the event and shrink its footprint, and a peer that
   acquires the pointer would read the old value with no source race to
   excuse it. So each pass's per-thread simulation also relates
   **values at sync boundaries**: at every event through which another
   thread can acquire this one's writes (an atomic store, RMW or fence,
   a `syncRel`, `spawn`, `threadEnd`, and every external call or
   return), the obligation relates **what the event can publish**, not
   every shared byte. For each location outside the thread's unexposed
   private storage **as it is after that event**, the source entries in
   the acting thread's view (the writes that happen before the event,
   which an acquirer becomes obliged to see) **bound** what the target
   shows, through the memory bridge, as the acting thread sees it (its
   buffer over memory). For an atomic location the view is a lower
   bound in modification order: the target's bytes are those of the
   view's entry or of a later one, so an acquirer reads nothing older.
   For a non-atomic location the bound is happens-before: the target's
   bytes are those of the latest write in the view, or of a source write
   that it happens before (a write unordered with it races with it, and
   the source is already `wrong`). So the obligation preserves the
   published write without equating it to the current overlay. A
   plain-memory counterpart of the schedule below has A write `x = 1`
   and release a flag, B acquire it, write `x = 2` and drain, and A then
   release-store an unrelated flag: A's view has `1`, its overlay shows
   `2`, and the obligation holds. A schedule
   has A relaxed-store `x = 1`, B read it and relaxed-store `x = 2`,
   B's store drain, and A then release-store to an unrelated `y`: A's
   view names `1`, its target overlay shows `2`, and the obligation
   holds, since `2` follows `1`. A write that does not happen before the event,
   such as another thread's still-buffered relaxed store, is not
   constrained: in the example of a thread A that buffers a relaxed
   store of `1` to `x` and a thread B that then release-stores to an
   unrelated `y`, B's boundary says nothing about `x`, whose latest
   source entry is A's and is not in B's view. An event that exposes an
   object checks it, whenever it was written. A location stays covered
   from then on, and the obligation is not limited to the writes since
   the last event. A regression has that A and B schedule and checks
   that the obligation holds. A regression pass drops
   a store just before a release store that publishes its address, and
   the obligation's check must reject it. A variant puts a release
   store of an unrelated flag between the write and the publication.
   **Footprints.** Each pass's
   per-thread simulation must also show that, in every interval
   between two consecutive sync events, **and in the open-ended
   interval after the last one** (every finite prefix of it, so a
   synchronisation-free loop that never reaches another sync event is
   covered too), the target's accesses to shared memory are covered by
   the source's: target writes ⊆ source writes, target reads ⊆ source
   reads ∪ source writes. **A pending RMW loop is covered by the
   source RMW it is about to perform.** An inline RMW loop (7.1) can
   sample and fail for ever when a peer changes the object before every
   `cmpxchg`, so the source RMW's read never happens. Until the
   successful attempt, the loop's samples and failed attempts are
   covered by the atomic RMW on the same location that the thread's
   source state has enabled as its next step, with its write
   permission checked. That coverage commits no modification, and if
   the loop never succeeds, the source thread takes no further step. A
   fixed-schedule regression has a peer change the object before every
   attempt, with no successful attempt, and checks that the simulation
   holds with the source thread waiting before its RMW. **One narrow
   exception: a failed locked
   compare-exchange's write-back.** A failed `lock cmpxchg` writes its
   destination with the value it read, in the same indivisible locked
   operation (the SDM's write cycle on failure), and the access checker
   reports it as a write, while the source has only an atomic read of
   the object (`casFail`, or for a loop's failed attempt, 7.1, the
   RMW's covering read). The obligation counts that write as covered by
   the source's read of the same location when the value written is the
   value read, and **only if the source checked write permission** of
   the object there (`casFail`'s `Mem.WritableAt`, or the RMW's own
   write), so a target that does it on an object defined `const` is
   still rejected (6.7.3p7). A failed `casFail` write-back to
   `*expected` is a separate, ordinary source write and is not part of
   the exception. The simulation tests of a failed compare-exchange and
   of an RMW loop with a failed attempt exercise it, and a negative
   test checks that a write of a different value is not covered, and
   another that a pass that invents a transient write to a shared
   object inside a synchronisation-free spin loop after a `callIn` is
   rejected. Accesses to memory **no other thread can reach**
   are not counted: spills, and stack slots whose address no other
   thread can obtain. Reachability here is cross-thread, not exposure
   to foreign code: a thread that release-stores `&local` into an atomic
   pointer makes `local` reachable by any compiled thread that can read
   that history entry, though `local` is not exposed. So the private
   part of a thread's memory is what is unreachable from every other
   thread's roots (registers, stack, TLS, and **every object a unit can
   name directly**: its file-scope and block-scope `static` objects,
   which a worker can access by name with no address ever taken), from
   shared memory, and from
   the pointers in every readable history entry, as the sharing closure
   computes it, **and from every live exposed block**: a thread can
   release-store `(uintptr_t)&local` and another acquire-load the
   integer and cast it back, and the history then holds an integer, not
   a pointer fragment, while `Mem.Expose` does not set the block's
   `shared` bit; so the closure is seeded with all live exposed blocks,
   as the existing sharing rule is (`docs/C-SEMANTICS.md`, exposure).
   The footprint obligation counts every access to the rest. Tests
   publish a local through an atomic pointer, and through an atomic
   `uintptr_t` cast back on the worker, have the worker write it, join,
   and read the worker's value. Another has one worker write a
   file-scope `static int` by name and release-store a separate flag,
   and another worker acquire the flag and read the `static` by name. Sync events must
   match exactly (same order, location, width, value and memory order,
   or a stronger order where the pass strengthens an **internal**
   operation; an order carried by an observable label, such as the
   order argument of an `__atomic_load` call in `Event.extCall`, must
   be preserved exactly, since 6.2 compares traces). This is a
   strengthening of the simulation relation each pass already proves,
   and it is what "preservation by every optimisation" means here
   (7.3).
3. **The DRF composition theorem** (generic, proved once): if every
   thread's target refines its source in the sense of steps 1–2, then
   the composition under x86-TSO refines the composition under the C
   machine. Roughly:
   - (a) From a target execution, take each thread's projection, and
     from each, by the per-thread refinement, a source thread execution
     with the same sync events.
   - (b) Interleave the source threads in the target's order of
     instruction execution, with each store's modification-order
     position given by its drain order. **S is built from the
     linearisation points of the source's `seq_cst` operations**, not
     from locked instructions as such: a `seq_cst` store or RMW at its
     `xchg` or locked instruction (and the 16-byte helper store at its
     `vmovdqa`'s commit to memory, 5.2; a lock-path helper at its
     **publication**, the locked release of its **first** hashed lock
     after the copy, which drains the copy's buffered stores while the
     helper still holds all its locks (the pinned unlock loop releases
     them one at a time, so after the first unlock a helper on a disjoint
     object that hashes only to that lock can complete while this one
     still holds the others), not at the lock
     acquisition, since a peer's `seq_cst` fence can run between the
     acquisition and the copy; C5c's grouped list for the lock path puts
     the object write's environment step there, **for an operation that
     writes the object**: a store, an exchange, or a successful
     compare-exchange, whose caller-buffer accesses under the locks
     (an exchange's `*ret` copy and `*val` read, 2.6) are earlier
     steps of their own, before the publication; **a failed lock-path compare-exchange is not
     grouped there**: it writes no object byte and publishes nothing,
     and its failure read (with its `seq_cst` point when the failure
     order is `seq_cst`) is its own step at the `memcmp`, under the
     locks, followed by the write-back of `*pe` as a separate pending
     step (2.6), so a peer can read `*pe` and call `_Exit` between the
     comparison and the write-back; the 8-byte prefix regression of 2.6
     has a 24-byte lock-path variant), a `seq_cst` load at the `mov` that
     reads (from `mem` or from its own buffer), **a compare-exchange
     that fails with `seq_cst` failure order at its locked instruction**
     (the failed `lock cmpxchg`, inline or exact-width: a read in S,
     not an RMW), and a `seq_cst` fence at its `mfence` or `lock or`. An
     S-order regression has a failed `seq_cst` compare-exchange and a
     peer's `seq_cst` store and load, and checks the failure read's
     place in S, not only the drain. A lock-path schedule has a 24-byte
     `seq_cst` helper store take its locks, a peer run a `seq_cst` fence
     before the copy and then a `seq_cst` load of the object, and checks that S puts the fence before the store and that
     the load waits for the hashed lock and returns the new value after
     publication. Locked instructions that implement
     relaxed, acquire or release RMWs are not in S. S is then the
     source machine's order of these steps, as 3.6 requires. Every
     `seq_cst` modification earlier in S has reached `mem` (its
     instruction ran with an empty buffer and wrote `mem`), and so has
     everything before an earlier `seq_cst` fence of any thread. So a
     `seq_cst` load's read is at or after `scF` in the drain order, and
     a read after a `seq_cst` fence is at or after what the fence
     published. That checks 7.17.3p6 and p9–11 against this S. Show
     each other sync event's read is allowed by 3.4–3.5 in the same
     way: this is the mapping argument of 7.1.
   - (c) Show that every non-atomic read of the source reads what the
     target read, unless the source execution has a race before it. If
     another thread's write to a location intervened between the source
     read and the last sync event, footprint preservation puts a
     conflicting source access there, and the clocks show that it does
     not happen before. That is a race, so the source reaches `wrong`
     after the prefix so far when both accesses have origin `prog`, or
     `envWrong` when the environment's access takes part (a foreign
     worker's write on its own account, 3.3, 6.2). Either way
     `Improves` lets the target go on, and the proof keeps the two apart,
     since `ConcSafeAt` excludes only the program's `wrong`.
   - For an infinite target execution, the drain order of each store is
     fixed by a finite prefix, or the store never drains. A store that
     never drains stays in its thread's buffer for ever, and so does
     every later store of that thread, since buffers are FIFO. Such
     stores are never seen by another thread (they are unpublished, 3.4).
     They are placed after every store that drains, and in their own
     thread's FIFO order, which is their execution order, so
     write-write coherence (5.1.2.4p25) holds among them. Stores of
     different threads that never drain are placed in any fixed order
     between threads, for instance by thread identifier. That choice is
     consistent with every finite prefix, since no thread reads another
     thread's undrained store. So the positions are consistent across
     prefixes.
4. **Building blocks**: the atomic building blocks' sequential contracts
   are proved in `lean-verified-asm`. What 3(b) needs in addition is
   each block's sequence of memory accesses, plain or locked, with the
   instruction that makes it (section 11, item 3). The TSO argument over
   that sequence is made here.
5. **Helpers**: calls to `libatomic`, and to the thread and mutex
   functions, are external calls on both sides, matched as any external
   call. Their contracts' atomic operations (2.6) are interpreted on
   both sides as in 5.2, so the composition theorem treats them like the
   units' own sync events.

The weakest point is step 3(c) at the boundary with the memory bridge:
lazily revealed addresses and exposure are global, and a thread's
private memory in the per-thread semantics must agree with what other
threads can reach (the sharing closure). PR C7a starts with that lemma.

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
- **Whole-object atomics through `libatomic`** (needs R13, 4.2, and
  kim-em/lean-c-frontend#228: until #228 reports sites every generic
  helper call is refused at intake, on ordinary storage and at exact
  width too, so the test runs only after it; between #228 and R13 it
  runs on ordinary storage through the GNU builtins): a structure of 16 or
  more bytes, `_Atomic` and not lock-free, with a writer that stores two
  distinct byte patterns alternately and a reader that loads it with the
  generic helper, on the source machine (by enumeration) and on the
  hardware. **The object starts as one of the two patterns**, before
  either thread starts, so a read that runs before the writer's first
  store is legitimate. Every load must return one complete pattern. The scalar
  litmus shapes cannot catch a helper contract that splits one object
  into independently visible parts. It is run twice: with a naturally
  aligned 16-byte object, which takes the AVX and `cmpxchg16b` path,
  and with a 24-byte object, which forces the lock path and its locked
  copy. A bounded **16-byte store-buffering** case uses naturally
  aligned 16-byte `seq_cst` helper stores and loads (independent
  objects) in each thread and requires that both loads cannot read
  zero, which fails if the model buffers `__atomic_store_16`'s
  `vmovdqa` and omits its trailing `mfence`; the tearing test cannot
  see that.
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
- **Helpers and library**: an atomic pointer to an unexposed object
  loaded through the generic helper and dereferenced (2.6); invalid
  runtime orders (2.6); concurrent `strtok` calls, which reach `wrong`;
  in-place and moved `realloc` with a pointer in the preserved prefix
  (2.2); a `realloc` of nonzero size that fails, after which the old
  pointer still works with its contents and no deallocation or
  allocator release has happened (7.22.3.5p3); store buffering with runtime-relaxed helper stores (5.2).
- **Exit processing**: a race-free program that registers an `atexit`
  handler and ends its last thread with `thrd_exit`, on both sides
  (5.2); and the converse, a program that sets a non-null TSS value
  with a destructor on the initial thread and returns from hosted
  `main`, which runs the `atexit` handler and not the destructor
  (7.26.6.1p4: process termination does not invoke it); and, on both
  machines, a handler that writes to a fully buffered stream without
  calling `fflush` after the last thread's `thrd_exit`, whose output
  must appear before termination (7.26.5.5p5 gives this path `exit`'s
  semantics, and 7.22.4.4p4 flushes after the handlers).
- **Threads and the environment**: a child that makes a `volatile`
  event before its parent's `thrd_create` returns (2.2); a foreign
  worker with nothing pending that releases, lets a compiled worker
  respond, and reads the response (2.1, `envTop`); a foreign call on
  one thread that leaves another thread's locals and TLS unchanged, and
  a TLS access after a foreign call and a call-in (2.4); the condition
  wait at depth two on a recursive mutex, with its depth-one control
  (2.2, 1.2.28), as a contract regression.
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
- **Thread and process end**: the last thread ends through `thrd_exit`
  with a TSS destructor and an `atexit` handler registered (2.1); a
  thread writes to a heap object and frees it at once (5.5); a volatile
  load and store on two threads (5.2).
- **End to end**: `lean-c-frontend`'s two-thread TLS and atomics
  programs (its milestone 9) through `lean-cc`, and the milestone-12
  multithreaded application (Redis up to 7.2, or curl).
- **Mutation testing** of the machine and the TSO model (PLAN.md,
  *Validation*): drop a rule's premise (the race check, the view bound,
  the empty-buffer premise of locked instructions), and the litmus tests
  must catch it.
- **Cerberus** has a concurrency mode. It may be used only as a black-box
  binary. Whether it covers the fragment, and its exploration bounds,
  are to be checked before relying on it, so it is optional.

## 9. The PRs

Each PR is labelled `needs-human-review` where it touches the trusted
base. Arrows show what each depends on.

| PR | Contents | Trusted? | Depends on |
|---|---|---|---|
| **C0** | this note | review | — |
| **C1** | `docs/PROFILE.md`: the x86 atomics mapping with the store-side barrier; cross-thread TLS and automatic access; `consume` as `acquire` | docs | C0 |
| (merged) | sequential atomics (#165, `e53fc60b7`: `AtomicStep` and its labels, 4.1–4.2); TLS (#156, `0f69aad87`: `TlsMap`, `resolveIn`, `mainTls`, 4.3); "atomics" and "tls" below name these merged slices | yes | — |
| **C2** | `Open.Step.vol`: the same-span read and write case for `xchg`, emitting one volatile write event (5.2); its test with the `seq_cst` `volatile _Atomic` store | yes | atomics |
| **C2e** | the shared concurrent event interface: `TId`, `TEvent`, `Event.threadEnd`, and the `EnvOp` additions (`spawn`, `syncRel`, `syncAcq`, `Key`, `drain`, `aload`, `aobserve`, `tlsPriv`, `threadHandle`, `threadReserve` and `threadCancel` (with `spawn` naming the reservation it consumes), `threadJoined`, `threadDetached`, `mallocBlock`, `astore` (with a `locked` flag for a store the target performs as a locked instruction), `armw`, the copy-register forms `aloadR`, `astoreR` and `armwR`, `objAcc`, `acas` (with its outcome), `acasFail`, `afence`, `readRep`, `writeRep` with addresses and lengths only and the copy registers, `tlsShare`, origins), with no semantics, so that C4 and C5 use one definition (6.2) | yes | C1 |
| **C3** | the access journal in `Mem` for ordinary accesses (4.1), including the direct byte accesses of `Red.memcpy`, with the check that no use of block contents escapes it | yes | atomics, coordinator's approval |
| **C4a** | first, the TLS map in `Act` and `Red.globalVar` through `resolveIn` (4.3); then `C/Conc/`: threads, `spawn`, `threadEnd`, per-thread TLS, clocks, race detection with origins and the acquire-joined checking clock, histories, all load/store/RMW rules (3.2–3.5), the journal subtraction for atomic steps (4.1); `docs/C-SEMANTICS.md` section | yes | C2e, C3, tls |
| **C4b** | fences and `seq_cst` (3.5–3.6) | yes | C4a |
| **C4c** | the environment's atomic operations (the widths 1.2.13 accepts for `libatomic`: exact-width and over 16 bytes) and races (2.6); the channels (2.2); the thread-aware `C.Conc.EnvSpec` and its lift (2.5); example contracts, each with its accesses' origins, for `thrd_create` (completion before start) and `thrd_join`, mutexes, `cnd_wait`, `call_once`, `malloc`/`free`/`realloc`, `thrd_exit` with its three phases (2.1), `__errno_location` (`tlsShare`), and `libatomic`'s sized entry points (`__atomic_load_4` and the like) and the lock-free query, and, **once kim-em/lean-c-frontend#228 reports sites**, every call to the four generic symbols, exact-width ones included, and so the lock path (until then refused at intake, 1.2.13, 6.2); C4c also adds the dropped-`volatile`-event entries (1.4) to `docs/C-SEMANTICS.md`, *Known imprecisions*; `thrd_sleep`'s contract reads `*duration` (7.26.5.7p2) as an access of the caller's buffer, with origin `prog`, and writes `*remaining` only when it reports an interruption, with a regression in which a peer's unordered write of the `timespec` races with the call | yes | C4a, C4b (the `scF` check of a failed compare-exchange's read, 2.6, and the out-of-line fence's `afence`, 6.2); kim-em/lean-c-frontend#228 for the lock path and the generic forms; ABI-MATCH's PR C (decision 50:b's switch) for the address-matched foreign call (6.2) |
| **C4d** | litmus tests and the decision procedure; frontend-generated tests for `atomic_init` (D13) and runtime-order helpers (R11) | no | C4b, C4c, the frontend request of section 11 for R11 (and R10 under D13 (b)) |
| **C4e** | the axiomatic transcription and the soundness theorem: first for the channel-free core, then with the channel and `spawn` witnesses (3.1) | no | C4b; C4c for the witnessed part |
| **C5** | `Target/X64/Tso.lean` (5.2–5.4), per-thread stacks and static TLS areas and the `spawn` checks (2.4); environment operation lists with in-step drains, deallocation and the overlay's domain (5.2, 5.5); volatile events through the checked correspondence (5.2); `docs/TARGET-SEMANTICS.md` section; the footprint lemma for the emitted instructions | yes | C1, C2e (parallel with C4); C2 for the volatile part, which reuses its checked `xchg` write-event case |
| **C5c** | the linearisation proofs of the grouped `libatomic` and library operation lists (5.2) against the pinned code | no | C4c, C5 |
| **C5b** | TSO litmus tests (the SDM's examples); hardware litmus harness, nightly | no | C5 |
| **C6** | `ConcCorrectness.lean`: the three statements, `ConcImageStart`, and, once decision 50:b's switch (ABI-MATCH PR C) has landed, the thread-aware lift `Abi.TEvMatch` with `RefinesBy`/`ImprovesBy`/`SameBy` (6.2); statement-deps goldens; `docs/TRUST.md` (single-copy atomicity, environment mapping, the scope of the sequential statements) | statements | C4b, C4c, C5 (C4b so that the goldens fingerprint the fence and `seq_cst` rules); ABI-MATCH's PR C if it lands first |
| **C7a** | thread-local semantics with sync events, both sides, and their relation to the machines | no | C6 |
| **C7b** | the footprint-preservation simulation notion (7.2, step 2), and the sequential theorems' passes proved in it | no | C7a |
| **C7c** | the mapping theorem: TSO executions of mapped sync events are allowed by the C machine (7.2, 3(b)) | no | C7a, building-block access sequences (section 11) |
| **C7d** | the DRF composition theorem (7.2, 3(c)), and `ConcRefinesStatement` | no | C7b, C7c |
| **C8** | per optimisation pass: its footprint obligation, as each lands (milestone 8) | no | C7b |
| **C9** | `ConcNoStuck`, `ConcSafe`; exit tests | statements | C7d |

C4 and C5 are independent and can run in parallel once C1 lands. The
compiler side of atomics (milestone 9: lowering the atomic nodes to the
building blocks under the sequential theorem) is a prerequisite of C7b,
not part of this table.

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

To `kim-em/lean-verified-asm`, label `cross-repo`:

> **[from lean-verified-c-compiler] Memory-access footprint of Kraken's
> x86 step, and per-access contracts of the atomic building blocks**
>
> `lean-verified-c-compiler` milestone 10 defines an x86-TSO semantics
> over Kraken's sequential x86 step, in its own repository
> (`VerifiedCCSpec/Target/X64/Tso.lean`): per-thread store buffers,
> writes collected from the `require_write_access` hooks, and locked
> instructions and `mfence` requiring an empty buffer. Nothing in Kraken's
> semantics changes, and TSO stays out of this repository's scope as your
> PLAN.md says. We need three things:
>
> 1. **A footprint theorem for `Executable.step` on x86-64**, in the fork
>    (and offered upstream), for the outcomes that do not end in
>    `nonmem_load` or `nonmem_store` (we treat those as faults, so their
>    continuations, which take a replacement `DataMem`, are out of
>    scope; `Effects.Footprint` makes them terminal): for every
>    instruction and every resolution of `undefined`, (a) the final `dmem` has the initial domain and
>    equals the initial `dmem` outside the spans of the
>    `require_write_access` effects the step issued; (b) two memories
>    that agree on the domain at every read and write span, and on the
>    contents at every read span, give the same hooks and the same
>    outcome up to memory, with final memories that agree on the write
>    spans. Mappedness must be part of it: `MachineData.store` probes its
>    destination with `Mem.loadInt` after the write hook, so unmapping a
>    written byte turns a store into `nonmem_store`. (c) Each write is
>    preceded by its `require_write_access`. A statement shape:
>    `theorem step_footprint (e) (s) : Effects.Footprint (e.step s .done) s.data.dmem`
>    (with `.done`, as the lifting uses it: an arbitrary continuation may
>    change memory with no hook),
>    with `Effects.Footprint` defined over the `Effects` tree.
> 2. **A classification of instructions**, `Instr.lockedAccess` (the
>    `lock` flag, or `xchg` with a memory operand), `Instr.isMfence`, and
>    `Instr.weakStores` (fast-string `rep movs`/`stos`, non-temporal
>    moves), with the SDM section each follows. These can live in the
>    fork or in `lean-verified-asm`, as you prefer.
> 3. **Per-access contracts of the atomic building blocks**: for each
>    block (load, store, exchange, RMW, compare-exchange, fence, at each
>    order and width), the sequence of its memory accesses to the atomic
>    object (address, width, plain or locked, read or write, and the
>    instruction making it), in addition to the sequential contract. Your
>    PLAN.md says that the mapping's correctness across threads is
>    "tested, not proved". We will prove it here from these sequences, and
>    need nothing more from you for that.
>
> This blocks `lean-verified-c-compiler` milestone 10 (PRs C5, the TSO
> model, for item 1; and C7c, the mapping theorem, for items 2 and 3). Until
> item 1 lands we prove the footprint property locally for the
> instructions the compiler emits.

A second request, to `kim-em/lean-c-frontend`, label `cross-repo`:

> **[from lean-verified-c-compiler] Two atomics questions: `volatile`
> through runtime-order helpers, and `atomic_init`**
>
> 1. An atomic operation on a `volatile` object that lowers to a
> `libatomic` call (a non-constant order, or an object that is not
> lock-free) goes through `genLoad` (and the store and RMW
> counterparts), which pass the address as `void *`, so the `volatile`
> qualifier is lost. The same happens to a `volatile` buffer argument
> (`out`, `val`, `ret`, `expected`, `desired`), which `typedBuf` refuses
> inline but the fallback passes as `void *`. Could the elaborator
> reject both (diagnostic `atomic.volatile-helper`, say)? Tests: a
> runtime-order load of a `volatile _Atomic int`, a constant-order load
> of a `volatile _Atomic` 16-byte structure, and a generic load from an
> ordinary object into a `volatile` buffer, are refused. The same
> question for `atomic_flag_clear` and `atomic_flag_test_and_set` on a
> `volatile atomic_flag`: the inline lowering through
> `derefAs p ucharT` drops the qualifier. Keeping it, or refusing, both
> work for us.
>
> 2. (Only if we decide to treat initialisation as non-atomic; our
> current proposal treats it as a relaxed store, as GCC does.)
> `__c11_atomic_init` is elaborated as a relaxed `atomicStore` (lock-free
> objects) or a generic `__atomic_store` call (`CFrontend/Elab/Body.lean`,
> the `"__c11_atomic_init"` case). C17 7.17.2.2p3 says that
> initialisation "does not avoid data races; concurrent access to the
> variable being initialized, even via an atomic operation, constitutes
> a data race". So the initialisation has to be a non-atomic store of
> the value through the object's non-atomic type, whatever its size.
> Could the elaborator emit an ordinary assignment there (or a
> dedicated node documented as a non-atomic store in `docs/AST.md`)?
> GCC 11's `<stdatomic.h>` expands the public `atomic_init` macro to a
> relaxed `atomic_store_explicit`, so this also needs the frontend's
> own definition of the macro. A test, through the driver with the
> public macro: the AST of `atomic_init(&x, 1)` for an `_Atomic int`,
> and of `atomic_init(&s, v)` for an `_Atomic struct S` of 16 bytes
> with `v` a `struct S`, contains no atomic node and no `libatomic`
> call.
>
> 3. (Filed separately as kim-em/lean-c-frontend#228.) Could the
> elaborator report, with each unit, the call sites its
> builtin lowering generated for the generic helpers (`__atomic_load`,
> `__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange`):
> the function and the call's position in the AST? A handwritten call
> to the same symbol has the same AST, so only the lowering can say
> which calls it made. A test: a unit with one builtin `__atomic_load`
> on a 24-byte structure reports one site, and a unit declaring the
> symbol through an `asm` label reports none.
>
> Item 1 blocks requirement R11 of `lean-verified-c-compiler`'s
> `docs/design/CONCURRENCY.md` (milestone 10); item 2 is conditional
> on its decision D13; item 3 blocks the generic helpers' provenance
> premise (6.2).

## 12. Open for implementing PRs

From Codex round 80 on, the coordinator's design-level trim applies.
A finding about the exact behaviour of the pinned glibc belongs to the
PR that implements that library contract (C4c, or the stream and exit
contracts in its follow-ups), and it is listed here instead of being
designed in this document. That covers `errno` values, unwind order,
cleanup passes, specific code offsets and spill placement. Each entry
names its round and finding. The implementing PR checks it against
the pinned runtime, writes the contract and adds the regression.

- **Round 80, finding 1: `errno` on `thrd_create`'s clone path.** A
  late failure under `RLIMIT_NPROC` returns `thrd_error`, has written
  the handle, and leaves `errno == EAGAIN`. `__clone_internal` also
  reads `errno` before trying `clone3` and restores it before it falls
  back to `clone` on `ENOSYS`, even when creation succeeds. The
  `thrd_create` contract should make these accesses by 2.3's rule, and
  a regression should check the value and the race on a shared `errno`.
- **Round 80, finding 3: streams opened during a null flush.**
  `_IO_flush_all` follows the current stream's next pointer, so a
  stream that a callback opens during the traversal (inserted at the
  head) is not visited by that flush. Codex observed a `tmpfile` with
  four buffered bytes still at size zero after the outer `fflush(NULL)`,
  and written only by the next flush. The `fflush(NULL)` contract should
  state the traversal rule, and the callback regression should check
  when the new stream's output becomes visible.
- **Supporting odd-size atomics without a dedicated block.** Intake
  refuses every atomic operation on a type that needs a partial-word or
  mixed `libatomic` path (1.2.13, 1.4). Lifting that refusal needs one
  of two things. Either the helper word must be dedicated storage, with
  a compiler placement rule, an allocator premise (including the
  allocator's buffered stores at the hand-off) and a link layout
  premise. Or every neighbour's writes must be visible to the source,
  so that they justify helper retries. It also needs the partial-word
  contracts: a two-step compare-exchange with its snapshot
  (`EnvOp.aobserve`), and the retry rule for store, exchange and
  compare-exchange. Findings about helper-word sharing (rounds 79 to 82)
  are answered by this item.
- **Round 89, finding 1: the relocation forms of the helper-symbol
  link check.** The call-site relocations of lowered helper calls
  (`R_X86_64_PLT32`) and the loader's binding (`R_X86_64_JUMP_SLOT` in
  `.rela.plt`, with the driver's eager-binding and retained-relocation
  flags) are checked separately, and the positive fixture runs through
  the final link (1.2.13).
- **Round 99, finding 2: `stdout`'s internal lock after
  `fclose(stdout)`.** Refilling an unbuffered `stdin` after
  `fclose(stdout)` is defined and returns the input byte on the pinned
  glibc, and the refill still takes the default-mode lock of the static
  `stdout` object before testing its flags (`_IO_file_underflow`,
  `0x84135`–`0x84192`). The stream contract should keep the internal
  lock state of the static `stdout` object apart from its closed file
  association, rather than retiring the key at `fclose`, and the
  regression should add a close-then-refill case.
- **Round 102, finding 4: reads before a stream lock.** The pinned
  glibc's `fputs` calls `strlen` on its argument (`0x77c64`) before it
  takes the stream lock (`0x77c90`), so the lock's acquire does not
  order that scan. The stream contract should list each function's
  pre-lock accesses of the caller's buffers, and a fixed-schedule
  regression should have a peer change the string's terminator while
  holding the stream lock and expect the race with the scan.
- **Round 102, finding 6: a pthread key created in a destructor pass.**
  On the pinned glibc a key-0 destructor can create and set key 1 on
  its fourth pass, and key 1's destructor still runs before
  `pthread_join` returns. The contract should state the pass in which a
  new key's destructor runs and keep it within the pass limit, with the
  fourth-pass regression.
- **Round 103, finding 1: `fflush(NULL)` and a foreign memory stream.**
  On the pinned glibc a foreign `open_memstream` stream is not on the
  list `fflush(NULL)` traverses: a peer's null flush completes while the
  stream is held with `flockfile`, before and after a failed `freopen`,
  while the same flush blocks on a held `tmpfile`. The stream contract
  should record which streams are on that list, and the regression
  should check both the skip and the `tmpfile` case.
- **Round 104, finding 4: normal exit and an unlisted memory stream.**
  Both of the pinned glibc's exit-cleanup passes start from the same
  stream-list head, so a foreign `open_memstream` stream that is not on
  the list is skipped by both. The held-memory-stream regression of
  round 103 should be extended to normal exit, with a worker holding
  that stream's lock, and expect the exit not to block.
- **Round 106, finding 1: `thrd_exit` inside a TSS destructor.** On the
  pinned glibc a destructor that re-arms its key and calls `thrd_exit(9)`
  on its fourth invocation restarts the destructor passes (four more
  invocations), and the join returns 9 rather than the start routine's
  7. The termination contract should state the restart, how the cap
  counts across it, and which result the join delivers, with that
  regression.
- **Round 107, finding 4: thread results across APIs.** On the pinned
  glibc, a `pthread_create` worker's `thrd_exit(-7)` reaches
  `pthread_join` sign-extended, and a `thrd_create` worker's
  `pthread_exit(p)` reaches `thrd_join` as the low 32 bits of `p`. The
  termination contract should state both conversions, with what
  provenance the converted pointer has, and test each.
- **Round 110, finding 2: the null flush's eligibility reads.** The
  pinned `_IO_flush_all` reads a stream's orientation and buffer
  pointers on the path its state selects (it branches at `0x85ce4`,
  before the input buffer pointers, for a negative descriptor with no
  pending output). The stream contract should list the reads of each
  path, with the cookie-stream no-race control and the race test.
