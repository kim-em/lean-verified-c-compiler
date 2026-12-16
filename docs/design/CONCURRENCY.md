# Concurrency: the C11-fragment memory model, x86-TSO and the concurrency theorem

Status: **design note for milestone 10** (PLAN.md, *Milestones* 10;
ledger decision 25: finishing the C semantics includes this milestone).
There is no Lean code yet. The note proposes the source memory model, how
threads enter the open semantics, the target-side shared-memory model,
the theorem statements, the compiler's obligations and a sequence of PRs.
It changes theorem statements (section 6), so it waits for Kim's review.
Every choice that needs a decision is collected in section 10, with
options and a recommendation.

Inputs:
- PLAN.md: *The source semantics*, *The target semantics*, *The
  correctness theorems* (*Concurrency*), *Language scope*, *Shared
  decisions* (*Atomics and TLS*), milestones 9 and 10;
- `docs/C-SEMANTICS.md` (the conventions, *The environment*,
  *Restrictions of the supported domain*), `docs/TARGET-SEMANTICS.md`,
  `docs/PROFILE.md`, `docs/TRUST.md`, `docs/design/MEMORY-SPIKE.md`,
  `docs/design/KRAKEN-NOTES.md`;
- `VerifiedCCSpec/C/Step.lean` (`State`, `Step`, `openLTS`),
  `VerifiedCCSpec/C/Env.lean` (`Event`, `EnvOp`, `EnvSpec`),
  `VerifiedCCSpec/Sem/Behaviour.lean` (`LTS`, `Behaves`, `Refines`,
  `Safe`), `VerifiedCCSpec/Target/X64/Open.lean` (`OState`, `Open.Step`)
  and `VerifiedCCSpec/Correctness.lean`, all at `a35817dd`;
- the standard: ISO/IEC 9899 as WG14 N1570, 3.14 (memory location),
  5.1.2.4 (multi-threaded executions and data races), 6.2.4p4 (thread
  storage duration), 7.17 (atomics, especially 7.17.3 order and
  consistency, 7.17.4 fences, 7.17.7.4 compare-exchange), 7.26.4
  (mutexes) and 7.26.5.1, 7.26.5.6 (`thrd_create`, `thrd_join`).
  Paragraph numbers are N1570's, as in `docs/C-SEMANTICS.md`. C17 (N2176)
  makes no change to these clauses that this note relies on, but the
  paragraph-by-paragraph comparison has not been done yet; PR C1
  (section 9) does it;
- the Intel SDM, Vol. 3A, chapter *Multiple-Processor Management*:
  *Locked Atomic Operations* (guaranteed atomic operations, bus locking,
  the `LOCK` prefix) and *Memory Ordering* (the ordering rules for
  write-back memory, the examples, fast-string operations); Vol. 2, the
  `LOCK`, `XCHG`, `XADD`, `CMPXCHG` and `MFENCE` entries. Section numbers
  differ between editions (8.1 and 8.2 in editions up to 2022), so the
  section titles are the reference;
- the GCC manual, *Built-in Functions for Memory Model Aware Atomic
  Operations* (`__atomic` builtins: the orders, and the note that
  `__ATOMIC_CONSUME` is implemented as `__ATOMIC_ACQUIRE`), and observed
  GCC 11.5.0 `-O2` output on x86-64 (section 7.1);
- the companions, read at these commits: `lean-c-frontend` `82abe900d`
  (`docs/AST.md`, *Atomic operations*, *Static and thread storage*; its
  PLAN.md on threads and atomics), `lean-verified-asm` `076f3f988`
  (PLAN.md, *Atomics*, *Thread-local access*; STATUS.md), Kraken (the
  fork, as `lean-verified-asm` pins it) `775e797c4` (`Kraken/Effects.lean`,
  `Kraken/X64/Syntax.lean`, `Kraken/X64/Semantics.lean`: `Instr.regular
  … lock`, `MachineData.load`/`store`, `xchg`, `xadd`, `cmpxchg`,
  `mfence`, `fsBase`).

**Provenance.** The model below is designed from the standard's text and
the SDM's text. No formal C concurrency semantics, paper about memory
models, or other compiler's source was read for it. Where the note says
that the operational machine of section 3 has a property (that it never
produces out-of-thin-air values, that it forbids load buffering), the
argument is given here from the definitions, not cited. This PR adds
rows for the SDM sections and the GCC manual section to `docs/SOURCES.md`.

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
11. Cross-repository request (draft, not filed)

## 1. The fragment of the C11 model

### 1.1 What is in

- **Threads**, created and joined through the C library (`pthread_create`,
  `pthread_join`, `thrd_create`, `thrd_join`), which are external
  functions: the environment creates threads (section 2).
- **Non-atomic accesses**, with data races undefined (5.1.2.4p25: two
  conflicting actions in different threads, at least one not atomic,
  neither happening before the other). Conflict is 5.1.2.4p4 over memory
  locations (3.14): a scalar object, or a maximal run of adjacent
  non-zero-width bit-fields.
- **Atomic operations** on lock-free objects (sizes 1, 2, 4 and 8,
  aligned to their size: `docs/PROFILE.md`, *Atomics and TLS*), as the
  frontend gives them (`docs/AST.md`, *Atomic operations*): `atomicLoad`,
  `atomicStore`, `atomicExchange`, `atomicRMW`, `atomicCompareExchange`
  (strong and weak, with success and failure orders), and the plain
  operators on `_Atomic` objects, which are `seq_cst` operations.
- **Orders**: `relaxed`, `acquire`, `release`, `acq_rel` and `seq_cst`
  (7.17.3p2–6). `consume` is accepted and treated as `acquire` (1.2).
- **Fences**: `atomic_thread_fence` with every order (7.17.4.1; the
  7.17.4p2–4 synchronisation rules and the 7.17.3p9–11 rules for
  `seq_cst` fences). `atomic_signal_fence` constrains only a thread and
  its own signal handlers (7.17.4.2). Signals are outside the theorem
  (PLAN.md, *Language scope*), so it has no effect between threads and
  is a no-op in the model.
- **Release sequences** as C17 defines them (5.1.2.4p10, with the
  "same thread" clause), **synchronizes-with** (5.1.2.4p11, 7.17.4p2–4)
  and **happens-before** (5.1.2.4p16, 18).
- **Objects that are not lock-free**: the frontend calls `libatomic`'s
  generic entry points (`__atomic_load` and the rest). These are
  external calls, and their contracts say which atomic operation the
  environment performs (2.6).
- **Mutexes, condition variables and the other C-library
  synchronisation**: external calls whose contracts perform atomic
  operations of the environment on the environment's memory. NOTE 2 of
  5.1.2.4 describes mutex calls this way: an acquire on the mutex's
  locations, and a release on unlock.

### 1.2 What is excluded or strengthened, and why

Each item makes the semantics either refuse a program (a documented
restriction, `docs/C-SEMANTICS.md`, *Restrictions*), or have fewer
executions than C17 allows. The latter is a **strengthening**: it keeps
the semantics sound, because every execution it has is one C permits.
It only restricts the compiler, which must then produce code whose
behaviours are among the fewer executions. Each strengthening below is
one that x86-64 code compiled by the mapping of section 7.1 satisfies
anyway.

1. **`consume` is `acquire`.** An acquire load makes every evaluation
   sequenced after it happen after the release (5.1.2.4p11, 16). A
   consume load only orders the evaluations it carries a dependency to
   (5.1.2.4p14–16, NOTE 7). So acquire gives a superset of the
   happens-before edges. With more happens-before edges, fewer values
   are visible (5.1.2.4p19, 22) and fewer pairs of accesses race
   (5.1.2.4p25). Reading `consume` as `acquire` is therefore a
   strengthening, and it is more defined than C, since some races under
   consume are not races under acquire. GCC's manual says it implements
   `__ATOMIC_CONSUME` as `__ATOMIC_ACQUIRE`. Dependency tracking
   (`kill_dependency`, 7.17.3.1) then has no effect, and is not modelled.
2. **No out-of-thin-air values, and no load buffering.** 7.17.3p13–14
   constrain atomic stores to values computable by a finite sequence of
   evaluations. NOTE 3 shows that this still allows the "load buffering"
   outcome `r1 == r2 == 42` of its first example. p15 asks that
   implementations not allow the self-justifying outcome of its second
   example, but only as recommended practice. The machine of section 3
   lets a load read only a store that has already been executed in the
   interleaving. So a load never reads a store sequenced after a load
   whose value that store depends on: the union of sequenced-before and
   reads-from is acyclic in every execution. This excludes both examples.
   x86-64 never reorders a load with a later store (SDM, *Memory
   Ordering*: "writes are not reordered with older reads"), so compiled
   code has no such outcomes either. The compiler must not move an
   atomic or shared store above an earlier atomic load.
3. **Every store's place in the modification order is chosen when it
   executes, after everything the storing thread has seen.** The machine
   inserts each store into the location's modification order at a
   position no earlier than the thread's view (3.4), and never between an
   entry and the read-modify-write that read it (7.17.3p12). This allows
   every outcome x86-TSO produces, including a store placed before
   another thread's earlier-executed but still-buffered store (5.3). It
   is not a strengthening of the modification-order rules themselves:
   the machine allows every modification order that respects
   happens-before (5.1.2.4p7) and coherence (5.1.2.4p22).
4. **A `seq_cst` load reads at or after the last `seq_cst` modification
   of its location in S**, and at or after what earlier `seq_cst` fences
   published (3.6). 7.17.3p6 also allows reading a non-`seq_cst`
   modification that is in the visible sequence but precedes that last
   modification in the modification order, provided it does not happen
   before it. The machine does not allow that. Under the mapping,
   `seq_cst` stores are locked and fences drain the buffer, so x86-64
   cannot produce such a read either.
5. **Mixed-size atomic accesses are undefined (restriction).** In C17
   an atomic object has one type, so all atomic accesses to it have one
   size. GCC's `__atomic` builtins also apply to ordinary objects, so one
   program can access the same bytes atomically with two sizes, or at
   two offsets. The machine keeps one history per location (block,
   offset, width). An atomic access that overlaps a location with a
   history, with a different offset or width, is undefined. This is an
   explicit restriction (no clause of C17 applies; GCC documents no
   meaning for it).
6. **A compare-exchange needs a writable object even when it fails
   (restriction).** 7.17.7.4p2 calls compare-exchange an atomic
   read-modify-write operation whatever its outcome, and `lock cmpxchg`
   writes its destination even when the comparison fails (SDM,
   `CMPXCHG`). A compare-exchange on an object defined `const` is
   reachable only through a cast that removes the qualifier, since the
   generic functions take a pointer to non-`const` (7.17.7.4p1). Making
   it undefined on failure too is an explicit restriction. The
   sequential atomics PR applies it (section 4).
7. **Not modelled.** Dependency ordering (item 1), signal handlers and
   `atomic_signal_fence` between a thread and its handler, `fork`,
   asynchronous cancellation, memory-mapped I/O, and non-temporal or
   write-combining memory (5.4). `_Atomic` objects that are not
   lock-free are accessed only through `libatomic` (1.1). A mix of
   `libatomic` calls and inline atomic instructions on one object does
   not arise from the frontend, which chooses by object size.

### 1.3 Volatile is not atomic

A `volatile` access is an observable event (`Event.vol`), but it is not
atomic. Two `volatile` accesses in different threads that conflict and
are not ordered by happens-before race, and the race is undefined
(5.1.2.4p25 makes no exception for `volatile`). An access to a
`volatile _Atomic` object is an atomic operation and a `volatile` event,
performed in one step. The sequential atomics PR does this for loads
and stores, and still refuses `volatile` RMWs, exchanges and
compare-exchanges (4.2).

## 2. Threads in the open semantics

### 2.1 Threads are created by the environment

The C library creates threads. `pthread_create(&t, attr, start, arg)` is
an external call, like any other. Its contract (2.6) lets the
environment, during the call, start a new thread whose first action is a
call into the units at `start` with argument `arg`. So:

- a **new environment operation** `EnvOp.spawn (t : TId)` creates thread
  `t`, with the environment in control of it and nothing pending. `t` is
  fresh: the environment chooses it, as it chooses addresses, and it
  appears in the trace;
- on the new thread, the environment then calls in at the start
  routine's address. This is the existing `Event.callIn fa args ops`,
  now tagged with thread `t`. `CallInTarget` is unchanged: the start
  routine is a function whose address has escaped (it was passed to
  `pthread_create`);
- the start routine's return is `Event.retOut v` on `t`. The environment
  may then end the thread (`Event.threadEnd ops`, from `wait` with
  nothing pending on `t`), or call in again. `pthread_exit` is an
  external call that never returns: its contract ends the thread with
  frames still on its stack;
- when a thread ends, its remaining automatic objects and its
  thread-local objects die (6.2.4p4: the lifetime of an object of thread
  storage duration is the execution of its thread). Pointers to them
  become indeterminate, as `docs/C-SEMANTICS.md` already treats
  pointers to dead objects;
- `exit` on any thread ends the process: every thread stops, as now
  (`Event.exit`, `State.halted`). Returning from `main` is still `exit`.

The environment thereby keeps every choice the C library makes: thread
identifiers, the order of thread start-up, scheduling, and when a joined
thread is reported as finished.

### 2.2 Synchronisation at creation and join is the environment's

C17 makes the completion of `thrd_create` synchronize with the start of
the new thread (7.26.5.1p2), and the end of a thread synchronize with the
completion of `thrd_join` on it (7.26.5.6p2). The machine needs no
special rule for this. The contracts say it with the environment's
atomic operations on memory of its own (2.4). `pthread_create` performs
a release store to a word of the new thread's descriptor, an object the
environment allocated. The new thread's first `callIn` performs an
acquire load of that word. `pthread_join` does the same with a word the
ending thread writes. glibc implements these functions with atomic
operations on such words, so the model has the structure of the real
library. The happens-before edges then come from the general rules
(5.1.2.4p11). The same mechanism gives mutexes (an acquire RMW in
`pthread_mutex_lock`, a release store or RMW in
`pthread_mutex_unlock`; 7.26.4.3p2: earlier unlocks synchronize with the
lock), condition variables, once-initialisation and barriers. POSIX's
synchronisation rules for the `pthread_*` functions are not a recorded
source. The contracts for them are written to match the C17 text for the
`thrd_*` and `mtx_*` functions, which glibc implements on top of the same
code. This is the shared contract format's business (PLAN.md, *External
functions*), and section 9 puts the contracts in their own PR.

### 2.3 Per-thread TLS instances

6.2.4p4: "There is a distinct object per thread, and use of the declared
name in an expression refers to the object associated with the thread
evaluating the expression", and it "is initialized when the thread is
started". So:

- each thread has a **TLS instance map** from each thread-local symbol
  of the linked units (and each thread-local symbol of the environment
  that a unit declares) to a block. The startup memory has the instances
  for the initial thread. `EnvOp.spawn t` allocates fresh blocks for `t`,
  initialised from the symbol's initialiser, the units' or the
  environment's bytes, as static objects are (`InitMem`);
- a use of a thread-local name resolves through the current thread's
  map (`Linked.resolveIn`, from the TLS PR; section 4.3 says how
  milestone 10 completes it);
- a TLS block's address is not a link-time constant. It is revealed
  lazily, like an automatic object's, and is not among the image's
  pinned symbol addresses (`Main.pins`). On the target it lies at a
  fixed offset from the thread pointer (`%fs` base);
- **access from another thread** is implementation-defined (6.2.4p4:
  "the result of attempting to indirectly access an object with thread
  storage duration from a thread other than the one with which the
  object is associated is implementation-defined"). GCC and glibc give
  it the meaning of an ordinary access to that memory while the owning
  thread lives. The proposal is to adopt that meaning: such an access is
  an ordinary access to a live block, subject to the race rules. This
  needs a new `docs/PROFILE.md` entry (PR C1).

### 2.4 Per-thread stacks

In the source, a thread's activations are its own `Cont` and `Frame`
lists, and its automatic objects are blocks in the one shared `Mem`. Any
thread may access them through a pointer while they live (6.2.4p5 makes
access from another thread implementation-defined; ordinary access, as
for TLS), subject to the race rules. On the target, each thread has its
own stack region with a guard page. The environment provides it at
spawn: `pthread_create` maps it. The target's `spawn` operation carries
the region, the initial `rsp`, and the thread pointer (`fsBase`) with
the TLS blocks laid out below it as the psABI's TLS supplement
specifies. The loader assumption (`Open.LinkLoaded`) still describes
only the initial thread. For later threads, the target semantics checks
these facts at `spawn`, and a `spawn` that violates them is the
environment's contract violation (`envBad`), as an allocation over the
image is today:
- the region is disjoint from the image's footprint, from every live
  allocation of the environment, and from every other live thread's
  stack;
- the guard page is unmapped;
- `rsp` is aligned as the psABI requires at a call.

Stack exhaustion is witnessed per thread, at that thread's guard page,
and it is the same permitted fault (`Beh.fault`) for the whole process.

### 2.5 Trace events carry the thread

The concurrent semantics' events are `TEvent := TId × Event`. The
`Event` constructors are unchanged, with two additions:
`Event.threadEnd ops`, and `EnvOp.spawn t` among the operations. Calls
between our units remain internal and have no event. Atomic accesses are
not events: they are internal steps, just as ordinary memory accesses are
(5.1.2.3p6 lists `volatile` accesses, file output and interactive
devices as the observable behaviour; atomic accesses are not on that
list). The thread tag makes the trace say which thread made each
external call. Contracts need that: `pthread_self` and `errno` are per
thread, and a mutex's owner is a thread.

### 2.6 Environment memory operations with orders

`EnvOp.read a v` and `EnvOp.write a v` are byte operations today. They
become **non-atomic** byte accesses of the thread on whose behalf the
environment acts, and they take part in race detection. Atomic
operations of the environment are new operations, each one indivisible
on a lock-free location:
- `EnvOp.aload a n bs o`, `EnvOp.astore a n bs o`;
- `EnvOp.armw a n old new o`, for exchange, fetch-and-op and a
  successful compare-exchange;
- `EnvOp.afence o`.

Here `o` is one of the C orders, and `n` is 1, 2, 4 or 8. A failed
compare-exchange is an `aload` with the failure order. The contracts of
`libatomic`'s entry points say that the call performs exactly the
corresponding operation on the object it was given. The contracts of
mutex and thread functions perform them on the environment's own words
(2.2).

**A race involving an access of the environment is the environment's
contract violation** (`envBad`), not undefined behaviour of the units.
This extends the existing rule that the environment may touch only
shared live memory. Safety (`Sem.Safe`) then speaks about the units'
own races. Foreign code that races with the units is a foreign
component breaking its contract, which the refinement theorem already
excuses. This is decision D3.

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
the machine consistent with an axiomatic transcription of 5.1.2.4 and
7.17.3–4 (`C17Exec.Consistent`, written paragraph by paragraph, outside
the trusted base). It also proves that the machine detects every race of
the execution it produces (PR C4e). The validation theorem plays the role
the interpreter-soundness theorem plays for `CFrontend.Interp`: it ties
the trusted definition to the standard's own formulation. Decision D1.

The machine allows a subset of C17's executions (section 1.2). Every
execution it allows is one C17 allows, and it detects every race in
every execution it allows. Missing some of C17's executions only removes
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

/-- An atomic location: a block, an offset and a lock-free width. -/
structure Loc where
  b : BlockId
  off : Nat
  size : Nat           -- 1, 2, 4 or 8

/-- What a release passes on to an acquire that synchronizes with it:
the releasing thread's clock and its views (5.1.2.4p11, 7.17.4p2–4). -/
structure Snap where
  clock : Clock
  view : Loc → Nat     -- the least position the thread may still read

/-- One store in a location's modification order (5.1.2.4p7). -/
structure Entry where
  bytes : List AByte   -- with pointer fragments, as `Mem` holds them
  writer : TId
  rmw : Bool
  sc : Bool
  /-- For a release store, its own snapshot. For a relaxed store, the
  snapshot at the writer's last release fence, if any (the hypothetical
  release sequence of 7.17.4p2–3). -/
  head : Option Snap

/-- Per byte of shared memory: what race detection needs (5.1.2.4p25). -/
structure Access where
  lastWrite : Option (TId × Nat × Bool)   -- thread, its clock entry, atomic?
  reads : TId → Option (Nat × Bool)       -- per thread: last read since that write

structure Thread where
  st : State           -- the sequential state; its `Mem` field is a stale copy, ignored
  clock : Clock
  view : Loc → Nat
  relFence : Option Snap   -- the snapshot at the last release fence
  acqPend : Snap           -- joined from relaxed reads, taken at an acquire fence
  tls : Nat → Option BlockId   -- symbol index ↦ this thread's instance

inductive CState where
  | run (ths : TId → Option Thread) (m : Mem) (mo : Loc → List Entry)
        (acc : BlockId → Nat → Access) (scF : Loc → Nat)
  | wrong | envWrong | halted | trapped
```

`m` is the authoritative memory. For a location with a history, its
bytes in `m` are those of the last entry of `mo ℓ`. Non-atomic accesses
read and write `m` directly: in an execution without races, a non-atomic
read sees the unique visible side effect (5.1.2.4p19 and NOTE 8), which
is the last write in the interleaving. Any other case is a race, which
the machine detects.

### 3.3 One step of one thread

A step of thread `t` runs one step of the sequential relation `Step` on
`t`'s state, with the global memory plugged in. If the step performs an
atomic load, the memory plugged in is a *view memory* `m[ℓ ↦ e.bytes]`.
Here `e` is the entry of `mo ℓ` that the load reads, chosen among those
the rules of 3.4–3.6 allow. The step's atomic access is its
`AtomicStep` label, and its ordinary accesses are in the access journal
(4.1). The concurrent rule then:

1. **checks for races** (5.1.2.4p25). For each byte that a non-atomic
   access of the step touches, it looks at the `Access` record. A write
   conflicts with the last write and with every recorded read; a read
   conflicts with the last write. If some conflicting access is by
   another thread, does not happen before this one (its clock entry is
   not at most `t`'s clock for its thread), and is not atomic together
   with this one, the step goes to `wrong` instead. An atomic access
   checks the same records against non-atomic accesses only. The
   granularity is the byte, with memory locations as 3.14 defines them:
   a bit-field access's footprint is the bytes that its run of
   bit-fields occupies (4.1, R9);
2. **updates the location's history** for an atomic store or RMW. The
   entry goes in at a position allowed by 3.4. The bytes of `ℓ` in `m`
   are set to those of the last entry, which is not this one if it was
   inserted before the end. A non-atomic write to a location with a
   history replaces the history with one entry. The race check has
   already shown that every earlier access to the location happens
   before it, so by write-write coherence (5.1.2.4p7) it is last in the
   modification order;
3. **updates `t`'s clock, view, `relFence` and `acqPend`** (3.5, 3.6),
   and increments `t`'s own clock entry.

Steps that make an event (external calls, returns, `volatile` accesses)
are taken by one thread and are tagged with it. Environment steps
(`extRet`, `envStep`, `callIn`, `threadEnd`) apply the environment's
operations as now. They also apply the race checks, with `envWrong` in
place of `wrong`, and the history updates for the atomic operations
of 2.6. The interleaving is free: any thread that can step may step.
There is no fairness assumption. An execution in which one thread
starves is a behaviour, and the theorem quantifies over all source
behaviours, so this costs nothing.

### 3.4 Reads, writes and coherence (5.1.2.4p7, p22; 7.17.3p12)

Positions in `mo ℓ` are compared by index. A thread's `view ℓ` is the
least position it may read; it covers every store to `ℓ` that happens
before the thread's current point.

- **A load** of `ℓ` by `t` may read any entry at a position `≥ view ℓ`,
  and its new view is that position. This is the visible sequence of
  5.1.2.4p22: its first element is the last store that happens before the
  load, and no later element happens after it. The read-read coherence
  sentence of p22 is the monotonicity of the view.
- **A store** by `t` is inserted at any position `> view ℓ`, except
  immediately after an entry that an RMW read. That keeps an RMW's write
  right after the entry it read: 7.17.3p12, "atomic read-modify-write
  operations shall always read the last value (in the modification
  order) stored before the write". The new view is the new entry's
  position. Insertion before entries other threads have stored but `t`
  has not seen is allowed. It is what 5.1.2.4p7 and p22 allow, and what
  x86-TSO needs (5.3).
- **An RMW** reads an entry `e` at a position `≥ view ℓ` that no RMW has
  read yet, and inserts its write immediately after `e`.

### 3.5 Synchronisation (5.1.2.4p10–11, 16, 18; 7.17.4p2–4)

- **Release sequences.** The snapshot that a read of the entry at
  position `i` synchronizes with is computed from `mo ℓ`, not stored. It
  is the join of the `head` snapshots of the entries at positions
  `h ≤ i` such that every entry in `(h, i]` was written by `h`'s writer
  or is an RMW (5.1.2.4p10). The `head` of a relaxed store is the
  writer's last release-fence snapshot, which is the hypothetical release
  sequence of 7.17.4p2–3. Computing it from the list keeps the rule
  literal. It also stays correct when a later insertion breaks the
  contiguity that an earlier entry relied on.
- **Acquire.** An acquire load, or an RMW with acquire, joins that
  snapshot into `t`'s clock and views (5.1.2.4p11). A relaxed load joins
  it into `acqPend`. An acquire fence joins `acqPend` (7.17.4p2, p4).
- **Release.** A release store's `head` is `t`'s snapshot at the store.
  A release fence sets `relFence` to `t`'s snapshot (7.17.4p2–3).
- **Happens-before** is the order the clocks track: (sequenced-before
  ∪ synchronizes-with)⁺. Without consume, 5.1.2.4p16 and p18 reduce to
  that. The machine's race check is exact for it.

### 3.6 `seq_cst` (7.17.3p6, p9–11)

S is the interleaving order of `seq_cst` operations. The machine
executes each operation in one step, so S is total, and it is consistent
with happens-before. `scF ℓ` is a global position frontier:
- a `seq_cst` store or RMW to `ℓ` is inserted after `scF ℓ`, and sets
  `scF ℓ` to its position. This makes S consistent with the modification
  orders;
- a `seq_cst` load, and a `seq_cst` RMW's read, read at a position
  `≥ max (view ℓ) (scF ℓ)`: the last `seq_cst` modification preceding in
  S, or later (7.17.3p6; item 4 of 1.2);
- a `seq_cst` fence joins `t`'s views into `scF` and then `scF` into
  `t`'s views. This gives p9 (a read after a fence sees the last
  `seq_cst` modification before the fence, or later), p10 (a store
  before a fence is seen by `seq_cst` reads after the fence in S), and
  p11 (a store before one fence is seen by reads after a later fence).
  A `seq_cst` fence is also an acquire and a release fence (7.17.4.1p2).

### 3.7 What the machine forbids and allows, in litmus terms

These are the expectations the validation tests check (section 8). Each
one follows from the rules above and the paragraphs cited.

| Shape | Orders | Machine | Reason |
|---|---|---|---|
| message passing | release store / acquire load | forbidden to read stale data | 5.1.2.4p11, p19 |
| message passing | relaxed | stale data read is a race, so undefined | 5.1.2.4p25 |
| store buffering (SB) | release / acquire | `r1 == r2 == 0` allowed | no rule forbids it |
| SB | `seq_cst` | `r1 == r2 == 0` forbidden | 7.17.3p6 |
| SB | relaxed, with `seq_cst` fences | forbidden | 7.17.3p11 |
| load buffering (LB) | relaxed | `r1 == r2 == 1` forbidden | strengthening 1.2.2 |
| out-of-thin-air (7.17.3p15) | relaxed | forbidden | strengthening 1.2.2 |
| coherence (CoRR, CoWW) | relaxed | forbidden | 5.1.2.4p7, p22 |
| IRIW | acquire | allowed | no rule forbids it |
| IRIW | `seq_cst` | forbidden | 7.17.3p6 |
| two RMWs reading one store | any | forbidden | 7.17.3p12 |
| release sequence through another thread's RMW | release / relaxed RMW / acquire | synchronizes | 5.1.2.4p10 |
| release sequence through another thread's plain store | release / relaxed / acquire | does not synchronize | 5.1.2.4p10 |
| fence-to-fence | release fence, relaxed store, relaxed load, acquire fence | synchronizes | 7.17.4p2 |

## 4. How the sequential atomics and TLS PRs fit

The milestone-9 slices give atomics and TLS their sequential meaning
first (PLAN.md, milestone 9: "atomics under the sequential semantics").
The concurrent machine reuses their rules unchanged. For that, they must
have the shape below. These requirements go to the coordinator for the
PRs in flight (slugs `atomics` and `tls`).

### 4.1 Atomic accesses are labelled; ordinary accesses are journalled

The concurrent machine has to know which accesses a sequential step
made: which bytes, read or written, atomic or not, and with which order.

**Atomic accesses** come with their label. The sequential atomics PR
(slug `atomics`, `VerifiedCCSpec/C/Atomic.lean`) gives every atomic
operation and fence one step of a labelled relation,
`AtomicStep X r m acc r' m'`, which `Step.atomic` (a silent step) and
`Step.atomicUB` consume. The label `acc : AtomicAcc` is one of:
- `access o blk off size read written`: one indivisible access to the
  location `(blk, off, size)` with order `o`, with the value read
  (`some v` for a load, an RMW, an exchange and either outcome of a
  compare-exchange) and the value written (`some v` for a store, an RMW,
  an exchange and a successful compare-exchange);
- `fence o`;
- `signalFence o`.

The concurrent machine refines `Step.atomic` by reading the label.
- An `access` with `read = some v` is a load from the history: the
  machine plugs the chosen entry's bytes into the view memory (3.3, R3),
  and `v` is what `AtomicStep` decoded from them.
- An access with `written = some w` is a store into the history at a
  position chosen by 3.4. It is an RMW when `read` is `some` too.
- The location in the label is the history's key (`Loc`).
- `fence o` and `signalFence o` are the fence rules of 3.5–3.6; the
  signal fence does nothing.

So the concurrent machine's atomic rules are one rule per label shape,
over `Step.atomic` taken unchanged. This replaces requirements R1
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
`Mem.Load`, `Mem.Store` and `Mem.Initialise` append to (block, offset,
size, read or write). The sequential semantics ignores it, and its rules
do not change. The concurrent step clears it before the step and reads
it after. The alternative is to change `Step`'s signature to return the
accesses, which would touch every rule. Decision D6. The journal is a
change to a shared definition (`Mem`), so it has its own small PR, C3,
and needs the coordinator's approval before it starts. The non-atomic
store that a failed compare-exchange makes to `expected` (the atomics
PR's separate `writeBack` rule) is journalled like any other store.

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
  comparison gives (7.17.7.4p4). The comparison is on bytes
  (`docs/AST.md`).
- **R7.** Compare-exchange on an object that is not writable is
  undefined even when it fails (1.2.6).

It met the others differently, and the concurrent machine follows its
choices:
- **R1 and R4** (one step per operation, fences their own rules): each
  atomic operation and each fence is one `AtomicStep`, not a `Red`
  constructor (4.1). A failed compare-exchange is the atomic read
  (`access` with `written = none`), followed by the separate `writeBack`
  rule. That rule is a non-atomic store to `expected`, sequenced after
  the read, as 7.17.7.4p2 describes the update of `expected`.
- **R6** (`consume`): the labels record `consume` as `acquire` (1.2.1).
  The validity checks of orders are the frontend's.
- **R8** (`volatile _Atomic`): a `volatile` atomic load or store is one
  step with both effects, the atomic access and the `Event.vol`. A
  `volatile` RMW, exchange or compare-exchange is still refused. It needs
  one `Step` to carry an ordered list of events, which a shared PR will
  provide. The concurrent machine inherits the refusal and needs nothing
  more: the step is tagged with its thread as any event step is.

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
  It does not include the whole declared storage unit when that unit
  also covers other memory locations (3.14's example). The compiler must
  not widen a bit-field store over another memory location
  (5.1.2.4 NOTE 13). Section 7.3 lists this obligation.

## 5. The target side: x86-TSO over Kraken

### 5.1 What the SDM says

Kraken is sequential: a locked instruction means the same as its
unlocked form (`Instr.regular … lock`, "a single thread cannot observe"
it), and `mfence` is a no-op. For write-back memory, the SDM's *Memory
Ordering* section states:
- reads are not reordered with other reads;
- writes are not reordered with older reads;
- writes are not reordered with other writes, except non-temporal moves
  and fast-string operations;
- reads may be reordered with older writes to different locations, but
  not with older writes to the same location;
- reads and writes are not reordered with locked instructions;
- reads and writes cannot pass an earlier `mfence`, and `mfence` cannot
  pass earlier reads or writes;
- a processor's writes are seen in the same order by all processors;
  writes are not ordered across processors; any two stores are seen in a
  consistent order by processors other than those performing the
  stores; causality (transitive visibility) holds;
- locked instructions have a total order;
- a processor may read its own write before other processors see it
  (intra-processor forwarding).

The *Locked Atomic Operations* section adds that aligned accesses of up
to 8 bytes are atomic, that a `LOCK`-prefixed instruction is atomic, and
that `XCHG` with a memory operand is locked whether or not it has the
prefix.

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
- **drain** (silent). For any thread with a non-empty buffer, the
  oldest entry is written to `mem`. Buffers are FIFO and `mem` is single,
  so every processor sees one thread's writes in one order, and any two
  stores in one order.
- **environment.** As in `Open.Step`, per thread, with the operations
  of 2.6 interpreted by the mapping of 7.1: a read reads through the
  thread's buffer; a non-atomic, relaxed or release write is buffered; a
  `seq_cst` store, an RMW and a `seq_cst` fence need an empty buffer and
  act on `mem`; acquire and release fences do nothing. `spawn` adds a
  thread with an empty buffer and the registers the environment gives,
  checked as in 2.4. The environment is foreign code compiled with the
  same mapping (GCC's: section 7.1), so this is how its operations
  behave on the hardware. `docs/TRUST.md` records that as a premise.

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
store. This is the only point where the machine needs more than "append
at the end", and it is why item 3 of 1.2 is not a strengthening.

### 5.4 What the model does not cover, and the restrictions

- **Fast-string operations** (`rep movs`, `rep stos`, which the block
  operations of `lean-verified-asm` use). The SDM allows the stores
  *within* one string operation to become visible out of order. Stores
  of different string operations stay ordered, and so do a string
  operation and other stores. In the model, the writes of one
  instruction form one buffer group. A drain may take any entry of the
  oldest group, which gives exactly the SDM's latitude. (Whether Kraken
  steps `rep` one iteration at a time is to be checked in PR C5; the
  group would then be the run of iterations.)
- **Non-temporal stores, `clflush`, write-combining memory and
  `sfence`/`lfence` as ordering devices**: the compiler emits none of
  these on the paths the theorem covers. The model treats non-temporal
  moves as unsupported (`unsupported`, a stuck state that
  `ConcNoStuckStatement` rules out).
- **Single-copy atomicity** (decision D8). The model performs every
  access in one step, so it treats every access as indivisible. The SDM
  guarantees that only for naturally aligned accesses of up to 8 bytes,
  and for locked instructions. A misaligned or wider plain access may be
  split on the hardware, and the split is observable only to a
  concurrent conflicting access. For the units' accesses, such an access
  corresponds to a source race, which is undefined, so the theorem
  already permits anything there. For the environment's accesses, it is
  the environment's race (2.6). The difference is recorded in
  `docs/TRUST.md` as a premise of the model. The alternative is to split
  such accesses into byte accesses in the model.
- **Interrupts, signals and context switches** are not modelled. A
  context switch passes through an interrupt and `iret`, which the SDM
  lists as serializing, so the thread's buffer drains before it resumes,
  on the same processor or another. The model's threads are therefore
  not tied to processors.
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
as x86-TSO is out of scope" there. PLAN.md here says that the TSO
semantics is "built on the Kraken fork". The proposal reads this as
"built on top of the fork's semantics", and asks Kim whether PLAN.md
should say so (decision D5).

What the model's correctness rests on, and what the proofs need from
the fork, is a **footprint theorem** about Kraken's step:
- the final `dmem` differs from the initial one only at bytes inside the
  `require_write_access` spans the step issued;
- the step's result depends on `dmem` only at bytes inside the
  `require_read_access` spans;
- every write is announced before it is made.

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
their statements in this milestone** (decision D4). When the concurrency
theorem is proved, the single-thread statements become corollaries of it
(one thread, no `spawn`: TSO with one thread is sequential, since a
thread's own buffer is transparent to it). The proposal is then to
replace them, so that one family of statements remains (no
compatibility shims).

### 6.2 The concurrency statements

New file `VerifiedCCSpec/ConcCorrectness.lean`, with the same premises
as the existing statements and the concurrent semantics on both sides:

```lean
namespace VerifiedCC.Main

/-- The initial states of the concurrent source for the loaded image:
one thread (thread 0) in the state `ImageStart` gives, with the
initial thread's TLS instances, empty histories and race records, and
the empty trace. -/
def ConcImageStart (units : List (Opts × Ast.Program)) (L : Link.Linked) (s₀ : MachineState)
    (c : C.Conc.CState × List C.Conc.TEvent) : Prop := …

/-- **The concurrency theorem (refinement), its statement.** Every
behaviour of the loaded image under x86-TSO, with any number of threads
the environment creates, is permitted by a behaviour of the concurrent
C semantics of the source units. A data race of the units is undefined
behaviour of the source (5.1.2.4p25), so it is covered by the
version with undefined behaviour: after a prefix at which some source
execution races, the target is unconstrained. -/
def ConcRefinesStatement (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
    (foreign : List Link.Component) (envRet : Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf units).WF →
    Open.LinkLoaded L st (ifaceOf units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf units) x → E.imageArea x) →
    ∃ c₀, ConcImageStart units L s₀ c₀ ∧
      Refines (Tso.lts (Open.image L st (ifaceOf units))) (Tso.init s₀)
        (C.Conc.lts (srcOf units) E) c₀

/-- **No unexpected stuck states, concurrent.** As `NoStuckStatement`. -/
def ConcNoStuckStatement (compile : Compiler) : Prop :=
  ∀ E units bases foreign envRet L st s₀,
    LinkedFrom compile units bases foreign envRet L → (srcOf units).WF →
    Open.LinkLoaded L st (ifaceOf units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf units) x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, ConcImageStart units L s₀ c₀ ∧
      ∀ bt, Behaves (Tso.lts (Open.image L st (ifaceOf units))) (Tso.init s₀) bt →
        ∃ bs, Behaves (C.Conc.lts (srcOf units) E) c₀ bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr

/-- **The theorem for data-race-free programs** (PLAN.md, *Concurrency*).
If no source execution from an initial state matching the image reaches
undefined behaviour (`Sem.Safe`: in particular, no execution has a data
race of the units, `C.Conc.RaceFree`), every machine behaviour is a
source behaviour, or extends a prefix after which the environment broke
its contract (a race of the environment's among them), or is a
stack-exhaustion fault after a source trace prefix. -/
def ConcSafeStatement (compile : Compiler) : Prop :=
  ∀ E units bases foreign envRet L st s₀,
    LinkedFrom compile units bases foreign envRet L → (srcOf units).WF →
    Open.LinkLoaded L st (ifaceOf units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf units) x → E.imageArea x) →
    (∀ c₀, ConcImageStart units L s₀ c₀ → Safe (C.Conc.lts (srcOf units) E) c₀) →
    ∃ c₀, ConcImageStart units L s₀ c₀ ∧
      ∀ bt, Behaves (Tso.lts (Open.image L st (ifaceOf units))) (Tso.init s₀) bt →
        ∃ bs, Behaves (C.Conc.lts (srcOf units) E) c₀ bs ∧
          (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨
            ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)
```

`C.Conc.lts L E : LTS (CState × List TEvent) TEvent` is the machine of
section 3. Its `ub` states are `wrong`, which includes the units' races;
`envBad` is `envWrong`, which includes the environment's races.
`C.Conc.RaceFree` is defined separately, so that the documentation can
state the DRF reading: no execution reaches a step whose race check
fails. `Safe` implies it, so `ConcSafeStatement` is the theorem for
data-race-free programs that are otherwise free of undefined behaviour.
The `Behaviour.lean` notions (`Refines`, `Improves`, `Safe`) are reused
unchanged, since both sides are `LTS`s over the same event type.

The statements add to the trusted base `C.Conc.*`, `Tso.*`, the new
`EnvOp` and `Event` constructors, and `ConcImageStart`.
`scripts/main-statements.txt` gains the three statements, and
`scripts/statement-deps.sh` tracks them like the others.

## 7. The compiler's obligations and the proof strategy

### 7.1 The mapping of atomics to x86-64

This table is what GCC 11.5.0 emits at `-O2` (observed), what
`lean-verified-asm`'s building blocks implement (its PLAN.md,
*Atomics*), and what the SDM justifies:

| C operation | x86-64 | Why it is enough (SDM) |
|---|---|---|
| load, any order (`relaxed`, `acquire`, `seq_cst`) | `mov` | reads are not reordered with reads; writes not with older reads |
| store, `relaxed` or `release` | `mov` | writes are not reordered with writes or older reads |
| store, `seq_cst` | `xchg` (GCC and the asm library); `mov` then `mfence` is equivalent | `xchg` with memory is locked: it drains the buffer, so a later load cannot pass it |
| exchange, any order | `xchg` | locked |
| fetch-add/sub, any order | `lock xadd`; `lock add`/`sub` when the result is unused | locked |
| fetch-and/or/xor/nand, result unused | `lock and`/`or`/`xor` (nand: the loop) | locked |
| fetch-and/or/xor/nand, result used | `mov`, then a `lock cmpxchg` loop | the RMW is the successful `cmpxchg`; failed attempts change nothing (below) |
| compare-exchange, strong or weak, any orders | `lock cmpxchg`; on failure, a plain store of the observed value to `expected` | locked; `expected` is not atomic |
| fence `acquire`, `release`, `acq_rel` | nothing (a compiler barrier) | TSO already orders everything but older writes against later reads |
| fence `seq_cst` | `mfence` (the asm library); GCC 11 emits `lock or $0, (%rsp)` | both drain the buffer and are totally ordered |
| `atomic_signal_fence`, any order | nothing | no signal handlers in the model |
| objects that are not lock-free, sizes over 8 | calls to `libatomic` | external calls, under their contracts |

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
  permission, is restriction 1.2.6.

### 7.2 The proof strategy

PLAN.md: "Composing per-thread proofs alone is not enough." The plan is
to put the cross-thread reasoning into one generic theorem, proved
once, which the per-thread proofs plug into:

1. **Thread-local semantics with sync events.** On both sides, define the
   semantics of one thread, in which every atomic operation, fence,
   `spawn` and `threadEnd` is a *sync event* carrying its location,
   values and order. At each sync event, shared memory may have changed
   arbitrarily (rely), within what the thread has not got private. This
   is how the open semantics already treats an external call (the
   environment's `EnvOps`). So the sequential simulation proofs, with
   the memory bridge, extend to it. The other threads are the "rely" at
   sync events.
2. **Per-pass obligation: footprint preservation.** Each pass's
   per-thread simulation must also show that, between two consecutive
   sync events, the target's accesses to shared memory are covered by
   the source's: target writes ⊆ source writes, target reads ⊆ source
   reads ∪ source writes. Accesses to memory the thread has not shared
   (unexposed stack slots, spills) are not counted. Sync events must
   match exactly (same order, location, width, value and memory order,
   or a stronger order where the pass strengthens). This is a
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
     position given by its drain order and S given by the execution
     order of locked instructions. Show each sync event's read is
     allowed by 3.4–3.6: this is the mapping argument of 7.1.
   - (c) Show that every non-atomic read of the source reads what the
     target read, unless the source execution has a race before it. If
     another thread's write to a location intervened between the source
     read and the last sync event, footprint preservation puts a
     conflicting source access there, and the clocks show that it does
     not happen before. That is a race, so the source reaches `wrong`
     after the prefix so far, and `Improves` lets the target go on.
   - For an infinite target execution, the drain order of each store is
     fixed by a finite prefix, or the store never drains. A store that
     never drains is never seen by another thread, so it can be placed
     after every store executed later. So the positions are consistent
     across prefixes.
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
  memory location (5.1.2.4 NOTE 13; R9).
- **No movement of shared accesses across a sync event**: in the first
  version, every atomic operation, fence and external call is a full
  barrier to the compiler, which excludes "roach motel" motion into
  critical sections. Moving non-atomic accesses across relaxed atomics
  is allowed by the model (relaxed operations add no happens-before),
  but it is left for a later relaxation of the obligation.
- **Speculative reads** of shared memory are allowed only where the
  memory bridge proves the address mapped and readable. x86-TSO tolerates
  races (5.1.2.4 NOTE 14), but the footprint obligation counts the read,
  so a speculative read must be covered by a source access in the same
  region, or proved dead and excluded from the obligation.
- **Atomic operations are never removed, merged or reordered** with each
  other in the first version, even where C would allow it (two adjacent
  relaxed loads of one location).
- Register promotion, GVN of loads, LICM and dead-store elimination of
  **non-atomic** shared accesses within a region between sync events are
  allowed. They are exactly the transformations DRF justifies (5.1.2.4
  NOTE 12).

## 8. Validation

- **Litmus tests of the source machine**, definitions-only, like
  `SemTests*.lean`: the shapes of 3.7, plus the standard's own examples
  (7.17.3p14, p15). An allowed outcome is shown by an explicit execution.
  A forbidden outcome needs all executions, so a small decision
  procedure for finite litmus programs (bounded threads, straight-line
  code) with a soundness proof enumerates them (PR C4d).
- **The axiomatic transcription and the soundness theorem** (3.1, PR C4e).
- **Litmus tests of the TSO model**: the SDM's own examples in its
  *Memory Ordering* section, each with its stated allowed and forbidden
  outcomes, checked by the same kind of enumeration (PR C5b).
- **Hardware litmus runs**: the same shapes compiled by GCC and by
  `lean-cc`, run many times on the pinned bench machine. Every observed
  outcome must be allowed by the model. Run nightly, never on the merge
  path.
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
| **C1** | `docs/PROFILE.md` (the x86 atomics mapping with the store-side barrier; cross-thread TLS and automatic access; `consume` as `acquire`); the C17 paragraph check of the clauses in the inputs | docs | C0 |
| (in flight) | sequential atomics (slug `atomics`: `AtomicStep` and its labels, 4.1–4.2); TLS (slug `tls`: `TlsMap`, `resolveIn`, `mainTls`, 4.3) | yes | — |
| **C3** | the access journal in `Mem` for ordinary accesses (4.1), with tests that each memory rule journals what it touches | yes | atomics, coordinator's approval |
| **C4a** | first, the TLS map in `Act` and `Red.globalVar` through `resolveIn` (4.3); then `C/Conc/`: threads, `spawn`, `threadEnd`, per-thread TLS, clocks, race detection, histories, all load/store/RMW rules (3.2–3.5); `docs/C-SEMANTICS.md` section | yes | C3, tls |
| **C4b** | fences and `seq_cst` (3.5–3.6) | yes | C4a |
| **C4c** | the environment's atomic operations and races (2.6); example contracts for `pthread_create`/`join`, mutexes and `libatomic` | yes | C4a |
| **C4d** | litmus tests and the decision procedure | no | C4b, C4c |
| **C4e** | the axiomatic transcription and the soundness theorem | no | C4b |
| **C5** | `Target/X64/Tso.lean` (5.2–5.4), per-thread stacks and `spawn` checks; `docs/TARGET-SEMANTICS.md` section; the footprint lemma for the emitted instructions | yes | C1 (parallel with C4) |
| **C5b** | TSO litmus tests (the SDM's examples); hardware litmus harness, nightly | no | C5 |
| **C6** | `ConcCorrectness.lean`: the three statements, `ConcImageStart`; statement-deps goldens; `docs/TRUST.md` (single-copy atomicity, environment mapping, the scope of the sequential statements) | statements | C4c, C5 |
| **C7a** | thread-local semantics with sync events, both sides, and their relation to the machines | no | C6 |
| **C7b** | the footprint-preservation simulation notion (7.2, step 2), and the sequential theorems' passes proved in it | no | C7a |
| **C7c** | the mapping theorem: TSO executions of mapped sync events are allowed by the C machine (7.2, 3(b)) | no | C7a, building-block access sequences (section 11) |
| **C7d** | the DRF composition theorem (7.2, 3(c)), and `ConcRefinesStatement` | no | C7b, C7c |
| **C8** | per optimisation pass: its footprint obligation, as each lands (milestone 8) | no | C7b |
| **C9** | `ConcNoStuck`, `ConcSafe`; the sequential statements as corollaries, then replaced (D4); exit tests | statements | C7d |

C4 and C5 are independent and can run in parallel once C1 lands. The
compiler side of atomics (milestone 9: lowering the atomic nodes to the
building blocks under the sequential theorem) is a prerequisite of C7b,
not part of this table.

## 10. Decisions for Kim

- **D1. Trusted presentation of the memory model.**
  (a) the operational machine of section 3 is trusted, and an axiomatic
  transcription of 5.1.2.4/7.17 is validated against it by a proved
  theorem (recommended: it fits `Behaves`, traces and the open
  environment);
  (b) the axiomatic model is trusted, which needs a notion of behaviour
  for event sets and value-guessing over `Mem`;
  (c) both trusted, with an equivalence proof.
- **D2. The strengthenings of 1.2** (consume as acquire; no load
  buffering or out-of-thin-air; `seq_cst` loads at or after the frontier;
  mixed-size atomics and compare-exchange on read-only objects
  undefined). (a) accept all (recommended); (b) model consume and drop
  the strengthenings, at a large cost in the machine and the proof.
- **D3. A race involving an access of the environment.** (a) the
  environment's contract violation, `envBad` (recommended: Safe stays a
  property of the units); (b) undefined behaviour, as for the units'
  own races.
- **D4. Statements.** (a) add `ConcRefines`, `ConcNoStuck` and
  `ConcSafe` alongside the sequential statements now, and replace the
  sequential ones by corollaries once proved (recommended); (b) replace
  the three statements now by their concurrent versions, unproved until
  C7d; (c) keep both families for good.
- **D5. Where the TSO model lives.** (a) in this repository, over the
  unchanged fork, with the footprint theorem requested from
  `lean-verified-asm` (recommended). PLAN.md's "built on the Kraken
  fork" would then read "built on the Kraken fork's semantics"; (b) in
  the Kraken fork, which changes `lean-verified-asm`'s scope, since its
  PLAN says TSO is out of scope there.
- **D6. How the machine learns a step's non-atomic accesses** (atomic
  ones come from `AtomicStep`'s labels, 4.1). (a) an access journal in
  `Mem` (recommended: no rule changes); (b) a new output of `Step`,
  which touches every rule.
- **D7. Single-copy atomicity in the TSO model.** (a) every access in
  one step, with the gap recorded in `docs/TRUST.md` (recommended); (b)
  split misaligned and wide plain accesses into byte accesses.
- **D8. Cross-thread access to thread-local and automatic objects**
  (implementation-defined, 6.2.4p4–5). (a) ordinary access while the
  object lives, as GCC and glibc do (recommended); (b) undefined.

## 11. Cross-repository request (draft, not filed)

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
>    (and offered upstream): for every instruction and every resolution
>    of `undefined`, (a) the final `dmem` equals the initial one outside
>    the spans of the `require_write_access` effects the step issued;
>    (b) the step's outcome is unchanged if `dmem` is changed outside the
>    spans of its `require_read_access` effects; (c) each write is
>    preceded by its `require_write_access`. A statement shape:
>    `theorem step_footprint (e) (s) : Effects.Footprint (e.step s ret) s.data.dmem`,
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
