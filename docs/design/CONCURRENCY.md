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
  `XCHG`, `XADD`, `CMPXCHG` and `MFENCE` instruction entries (Vol. 2).
  Older editions number the chapter 8;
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

**Provenance.** The model below is designed from the text of the
standard and of the SDM. No formal C concurrency semantics, paper about
memory models, or other compiler's source was read for it. Where the note
says that the operational machine of section 3 has a property (that it
never produces out-of-thin-air values, that it forbids load buffering),
the argument is given here from the definitions, not cited. This PR adds
rows for the SDM sections and the GCC manual section to
`docs/SOURCES.md`.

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
- **Non-atomic accesses**, with data races undefined (5.1.2.4p35: two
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
  signal handlers executed in it (7.17.4.2p2). Signals are outside the
  theorem (PLAN.md, *Language scope*), so it has no effect between
  threads and is a no-op in the model.
- **Release sequences** as C17 defines them (5.1.2.4p10, with the
  "same thread" clause), **synchronizes-with** (5.1.2.4p11, 7.17.4p2–4)
  and **happens-before** (5.1.2.4p16, p18).
- **Objects that are not lock-free**: the frontend calls `libatomic`'s
  generic entry points (`__atomic_load` and the rest). These are
  external calls. Their contracts perform one indivisible operation on
  the whole object (2.6), of any size.
- **Mutexes, condition variables, thread creation and join, and
  allocation**: external calls whose contracts carry the
  synchronisation the standard specifies (7.26.4.3p2, 7.26.5.1p2,
  7.26.5.6p2, 7.22.3p2), as release and acquire operations on the
  environment's synchronisation channels (2.2).

### 1.2 What is excluded or strengthened, and why

Each item makes the semantics either refuse a program (a documented
restriction, `docs/C-SEMANTICS.md`, *Restrictions*), or have fewer
executions than C17 allows. The latter is a **strengthening**. It keeps
the semantics sound, because every execution it has is one C permits. It
only restricts the compiler, which must then produce code whose
behaviours are among the fewer executions. Each strengthening below is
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
6. **Mixed-size atomic accesses are undefined (restriction).** In C17
   an atomic object has one type, so all atomic accesses to it have one
   size. GCC's `__atomic` builtins also apply to ordinary objects, so one
   program can access the same bytes atomically with two sizes, or at
   two offsets. The machine keeps one history per location (block,
   offset, width). An atomic access that overlaps a location with a
   history, with a different offset or width, is undefined. This is an
   explicit restriction (no clause of C17 applies; GCC documents no
   meaning for it).
7. **A compare-exchange needs a writable object even when it fails
   (restriction).** 7.17.7.4p3 calls compare-exchange an atomic
   read-modify-write operation whatever its outcome, and `lock cmpxchg`
   writes its destination even when the comparison fails (SDM,
   `CMPXCHG`). A compare-exchange on an object defined `const` is
   reachable only through a cast that removes the qualifier, since the
   generic functions take a pointer to non-`const` (7.17.7.4p1). Making
   it undefined on failure too is an explicit restriction. The
   sequential atomics PR applies it (section 4).
8. **Not modelled.** Dependency ordering (item 1), signal handlers and
   `atomic_signal_fence` between a thread and its handler, `fork`,
   asynchronous cancellation, memory-mapped I/O, and non-temporal or
   write-combining memory (5.4). `_Atomic` objects that are not
   lock-free are accessed only through `libatomic` (1.1). A mix of
   `libatomic` calls and inline atomic instructions on one object does
   not arise from the frontend, which chooses by object size. Where it
   arises otherwise, it is a mixed-size access (item 6).

### 1.3 Volatile is not atomic

A `volatile` access is an observable event (`Event.vol`), but it is not
atomic. Two `volatile` accesses in different threads that conflict and
are not ordered by happens-before race, and the race is undefined
(5.1.2.4p35 makes no exception for `volatile`). An access to a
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
  frames still on its stack (`threadEnd` with frames pending, which
  abandons them);
- when a thread ends, its remaining automatic objects and its
  thread-local objects die (6.2.4p4: the lifetime of an object of thread
  storage duration is the execution of its thread). Pointers to them
  become indeterminate, as `docs/C-SEMANTICS.md` already treats
  pointers to dead objects;
- **the last thread cannot simply end.** C17 says that "the program
  terminates normally after the last thread has been terminated", as if
  `exit(EXIT_SUCCESS)` were called at that time (7.26.5.5p5; returning
  from a thread's start function is `thrd_exit`, 7.26.5.1p3). So
  `threadEnd` needs another live thread. When the last thread ends, the
  environment performs `Event.exit 0 ops` on it instead, with the exit
  processing as for any `exit` (the operations, and `atexit` handlers
  called in before it). A state with no thread never arises, so a
  process whose threads have all finished is not stuck;
- `exit` on any thread ends the process: every thread stops, as now
  (`Event.exit`, `State.halted`). Returning from `main` is still `exit`.

The environment thereby keeps every choice the C library makes: thread
identifiers, the order of thread start-up, scheduling, and when a joined
thread is reported as finished.

### 2.2 The library's synchronisation: environment channels

C17 specifies synchronisation at several library calls:
- the completion of `thrd_create` synchronizes with the start of the new
  thread (7.26.5.1p2);
- the end of a thread synchronizes with the completion of `thrd_join`
  on it (7.26.5.6p2);
- earlier unlocks of a mutex synchronize with a lock (7.26.4.3p2, and
  likewise `mtx_timedlock` and `mtx_trylock`);
- each deallocation synchronizes with the next allocation of the same
  region, in a total order of the calls that allocate or deallocate it
  (7.22.3p2).

The library makes these edges with memory of its own, which is no
object of the program (7.1.4p5: implementations "may share their own
internal objects between threads if the objects are not visible to users
and are protected against data races"). So the model gives the
environment **synchronisation channels**: two new operations,
`EnvOp.syncRel (k : Nat)` and `EnvOp.syncAcq (k : Nat)`. `syncRel k`
joins the acting thread's snapshot (its clock and views, 3.5) into
channel `k`. `syncAcq k` joins channel `k` into the acting thread. A
channel is a release sequence that never breaks. The environment chooses
the keys. The contracts use them like this:
- `pthread_create` (and `thrd_create`) performs `syncRel` on the new
  thread's channel before it returns, and the new thread's first
  `callIn` performs `syncAcq` on it;
- `threadEnd` performs `syncRel` on the thread's join channel, and
  `pthread_join` performs `syncAcq` on it before it returns;
- `pthread_mutex_unlock` and `pthread_mutex_lock` use a channel keyed by
  the mutex's address. Condition variables, once-initialisation and
  barriers are similar;
- `free` performs `syncRel` on a channel keyed by the region's address,
  and `malloc`, `calloc`, `realloc` and `aligned_alloc`, when they
  return that region again, perform `syncAcq` on it. Race records are
  kept per block (3.2), and a new allocation is a new block. So two
  objects at one address never race with each other, and the channel
  supplies the edges that 7.22.3p2 gives to *other* memory.

POSIX's synchronisation rules for the `pthread_*` functions are not a
recorded source. Their contracts are written to match the C17 text for
the `thrd_*` and `mtx_*` functions, which glibc implements with the
same code. This is the shared contract format's business (PLAN.md,
*External functions*), and section 9 puts the contracts in their own PR.

### 2.3 Per-thread TLS instances

6.2.4p4: "There is a distinct object per thread, and use of the declared
name in an expression refers to the object associated with the thread
evaluating the expression", and its value "is initialized when the
thread is started". So:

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

### 2.4 Per-thread stacks and TLS areas on the target

In the source, a thread's activations are its own `Cont` and `Frame`
lists, and its automatic objects are blocks in the one shared `Mem`. Any
thread may access them through a pointer while they live (6.2.4p5 makes
access from another thread implementation-defined; ordinary access, as
for TLS), subject to the race rules. On the target, each thread has its
own stack region with a guard page, and its own static TLS area. The
environment provides both at spawn: `pthread_create` maps them. The
target's `spawn` operation carries the stack region, the initial `rsp`,
the thread pointer (`fsBase`), and the TLS area, laid out as the psABI's
TLS supplement specifies (variant II: the TLS blocks below the thread
pointer). The loader assumption (`Open.LinkLoaded`) still describes only
the initial thread. For later threads, the target semantics checks these
facts at `spawn`. A `spawn` that violates them is the environment's
contract violation (`envBad`), as an allocation over the image is today:
- the stack region and the TLS area are mapped and writable, and are
  disjoint from the image's footprint, from every live allocation of
  the environment, and from every other live thread's stack and TLS
  area;
- the TLS area holds, at each thread-local symbol's offset from
  `fsBase`, that symbol's initial image (its `.tdata` bytes, or zeros
  for `.tbss`);
- the guard page is unmapped;
- `rsp` is aligned as the psABI requires at a call.

While the thread lives, its stack and TLS area are **reserved**: an
environment allocation, or another `spawn`, that meets them is a contract
violation, as an allocation over the image's area is today. When the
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
`C.Conc.EnvSpec`. Its `contract`, `allowed`, `diverge`, `pre` and
`topLevel` take the trace so far as `List TEvent` and the acting thread
`t`, and its `imageArea` is as now. A sequential `C.EnvSpec` lifts to it
(`C.EnvSpec.toConc`): the contract sees the events of the acting thread
only, and the lifted specification forbids `spawn`. So a single-thread
statement is the concurrent one at a lifted specification (6.1).

### 2.6 Environment memory operations with orders

`EnvOp.read a v` and `EnvOp.write a v` are byte operations today. They
become **non-atomic** byte accesses of the thread on whose behalf the
environment acts, and they take part in race detection. Atomic
operations of the environment are new operations, each indivisible on
its whole location:
- `EnvOp.aload a n bs o` and `EnvOp.astore a n bs o`;
- `EnvOp.armw a n old new o`, for exchange, fetch-and-op and a
  successful compare-exchange;
- `EnvOp.afence o`.

Here `o` is one of the C orders, and `n` is the size of the object. For
an object that is lock-free, `n` is 1, 2, 4 or 8, as for the units'
atomics. For one that is not, `n` is the object's size, whatever it is:
16 for `__int128` or `_Atomic double _Complex`, or the size of a
structure. The location is the whole object, with one modification
order (3.2), so a `libatomic` operation never tears. A failed
compare-exchange is an `aload` with the failure order. The contracts of
`libatomic`'s entry points say that the call performs exactly the
corresponding operation on the object it was given. On the target, such
an operation is indivisible too, and needs the acting thread's buffer to
be empty (5.2). That is a premise about `libatomic`, which implements
these operations under a lock taken with a locked instruction. The
premise holds as long as every access to the object goes through
`libatomic`, which the frontend guarantees for the units. An access by
other means is a mixed-size access (1.2.6) or a race.

**A race involving an access of the environment is the environment's
contract violation** (`envBad`), not undefined behaviour of the units.
This extends the existing rule that the environment may touch only
shared live memory. 7.1.4p5 already requires library functions not to
access objects other threads can reach except through their arguments,
and to protect their internal objects against data races. Safety
(`Sem.Safe`) then speaks about the units' own races. Foreign code that
races with the units is a foreign component breaking its contract,
which the refinement theorem already excuses. This is decision D3.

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
the machine consistent with an axiomatic transcription of C17's 5.1.2.4
and 7.17.3–4 (`C17Exec.Consistent`, written paragraph by paragraph from
the C17 wording, outside the trusted base). It also proves that the
machine detects every race of the execution it produces (PR C4e). The
validation theorem plays the role the interpreter-soundness theorem
plays for `CFrontend.Interp`: it ties the trusted definition to the
standard's own formulation. Decision D1.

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

/-- An atomic location: a block, an offset and a width. The width is
1, 2, 4 or 8 for the units' atomics, and the object's size for an
object accessed through `libatomic` (2.6). -/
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

/-- Per byte, for race detection (5.1.2.4p35): for each thread and each
kind of access, the clock value of its latest such access. Keeping all
four kinds per thread is what makes the check exact: a later atomic
access by a thread cannot hide its earlier non-atomic one. -/
structure Access where
  naRead  : TId → Option Nat
  naWrite : TId → Option Nat
  atRead  : TId → Option Nat
  atWrite : TId → Option Nat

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
read sees the unique visible side effect (5.1.2.4p20 and NOTE 9), which
is the last write in the interleaving. Any other case is a race, which
the machine detects.

**A location without a history** (`mo ℓ = none`) behaves as if its
history were a single **initial entry**, holding the current bytes of
`ℓ` in `m`, with no writer, no head, and published. The first atomic
access to `ℓ` creates that entry. This covers:
- static initialisation (the startup memory);
- the initialisation of automatic and TLS objects, which is not atomic
  (7.17.2.1, and the frontend's *Static and thread storage*: "an object
  of atomic type is initialised as its non-atomic type");
- `atomic_init` (7.17.2.2), which the frontend gives as a non-atomic
  store.

The race check makes these non-atomic writes happen before the first
atomic access, or the access is a race (7.17.2.2p3: "concurrent access
to the variable being initialized, even via an atomic operation,
constitutes a data race"). A non-atomic write to bytes of a location
with a history removes the history (`mo ℓ := none`). The race check has
shown that every earlier access to the location happens before the
write, so the write is last in the modification order (5.1.2.4p25), and
by write-read coherence every later read must read it or a later store
(5.1.2.4p31). The implicit initial entry is exactly that. Views that
name a removed entry are then void.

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
   greater than `t`'s clock entry for `u`, so that it does not happen
   before this access, and when at least one of the two is non-atomic.
   A race takes the step to `wrong` instead. The granularity is the
   byte, with memory locations as 3.14 defines them: a bit-field
   access's footprint is the bytes that its run of bit-fields occupies
   (4.4, R9). The access is then recorded under its thread and kind;
2. **updates the location's history** for an atomic store or RMW. The
   entry goes in at a position allowed by 3.4, with a fresh identity.
   The bytes of `ℓ` in `m` are set to those of the last entry, which is
   not this one if it was inserted before the end. A read by a thread
   other than the entry's writer sets `published`;
3. **updates `t`'s clock, view, `relFence` and `acqPend`** (3.5, 3.6),
   and increments `t`'s own clock entry.

Steps that make an event (external calls, returns, `volatile` accesses)
are taken by one thread and are tagged with it. Environment steps
(`extRet`, `envStep`, `callIn`, `threadEnd`) apply the environment's
operations as now. They also apply the race checks, with `envWrong` in
place of `wrong`, the history updates for the atomic operations of 2.6,
and the channel updates of 2.2. The interleaving is free: any thread
that can step may step. There is no fairness assumption. An execution in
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
  current order when the read happens. **It cannot change afterwards.**
  If the reader is not `e`'s writer, `e` is now published, and no store
  can be inserted before it (3.4). If the reader is `e`'s writer, the
  heads it can gain anything from are other threads', and `e` belongs to
  their sequences only through a chain of RMWs. Nothing can be inserted
  inside such a chain, since each RMW sits immediately after the entry
  it read. So no later insertion breaks a release sequence that a
  read has already synchronized through.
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
  snapshot (7.17.4p2–3).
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
| message passing | relaxed | stale data read is a race, so undefined | 5.1.2.4p35 |
| store buffering (SB) | release / acquire | `r1 == r2 == 0` allowed | no rule forbids it |
| SB | `seq_cst` | `r1 == r2 == 0` forbidden | 7.17.3p6 |
| SB | relaxed, with `seq_cst` fences | forbidden | strengthening 1.2.5 |
| load buffering (LB) | relaxed | `r1 == r2 == 1` forbidden | strengthening 1.2.2 |
| out-of-thin-air (7.17.3p15) | relaxed | forbidden | strengthening 1.2.2 |
| coherence (CoRR, CoWW, CoRW, CoWR) | relaxed | forbidden | 5.1.2.4p25–p31 |
| IRIW | acquire | allowed | no rule forbids it |
| IRIW | `seq_cst` | forbidden | 7.17.3p6 |
| two RMWs reading one store | any | forbidden | 7.17.3p12 |
| release sequence through another thread's RMW | release / relaxed RMW / acquire | synchronizes | 5.1.2.4p10 |
| release sequence through another thread's plain store | release / relaxed / acquire | does not synchronize | 5.1.2.4p10 |
| a store inserted into a release sequence after an acquire read through it | release, relaxed store; acquire; third thread's store | the insertion is not possible | 1.2.3, 3.5 |
| fence-to-fence | release fence, relaxed store, relaxed load, acquire fence | synchronizes | 7.17.4p2 |
| release store, release-only RMW reading it, acquire fence | release; `fetch_add` release; acquire fence | synchronizes | 7.17.4p4 |
| two atomic writers, one non-atomic reader synchronized with one writer | relaxed, relaxed + release flag, acquire | race with the other writer | 5.1.2.4p35 |
| free, then reallocation of the region on another thread | `free`, `malloc` | no race on memory written before `free` | 7.22.3p2 |
| first atomic load of a statically initialised `_Atomic int` | any | reads the initial value | 3.2 |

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
every operation reading or writing a block's contents appends to (block,
offset, size, read or write). That is `Mem.Load`, `Mem.Store` and
`Mem.Initialise`, and also the rules that read and write bytes directly:
`Red.memcpy` uses `Mem.getBytes` and `Mem.setBytes` on blocks
(`VerifiedCCSpec/C/Expr.lean`), and does not go through the scalar
operations. PR C3 therefore routes every direct use of a block's
contents in `Expr.lean` and `Step.lean` through two journalled
operations, `Mem.ReadBytes` and `Mem.WriteBytes`, or journals the range
in the rule. A check in its tests lists the uses of `Block.contents`,
`getBytes` and `setBytes` outside `Mem.lean`, and fails on an unjournalled
one. A regression test journals both ranges of a `memcpy` that leaves
memory unchanged (copying an object onto an equal one), whose read would
otherwise leave no trace. The sequential semantics ignores the journal,
and its rules do not change. The concurrent step clears it before the step and reads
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
  comparison gives (7.17.7.4p5). The comparison is on bytes
  (`docs/AST.md`), as C17's 7.17.7.4p3 says: it "compares the contents
  of the memory".
- **R7.** Compare-exchange on an object that is not writable is
  undefined even when it fails (1.2.7).

It met the others differently, and the concurrent machine follows its
choices:
- **R1 and R4** (one step per operation, fences their own rules): each
  atomic operation and each fence is one `AtomicStep`, not a `Red`
  constructor (4.1). A failed compare-exchange is the atomic read
  (`access` with `written = none`), followed by the separate `writeBack`
  rule. That rule is a non-atomic store to `expected`, sequenced after
  the read, as 7.17.7.4p3 describes the update of `expected`.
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
  (5.1.2.4 NOTE 19, p37). Section 7.3 lists this obligation.

## 5. The target side: x86-TSO over Kraken

### 5.1 What the SDM says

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
- **drain** (silent). For any thread with a non-empty buffer, the
  oldest entry is written to `mem`. Buffers are FIFO and `mem` is single,
  so every processor sees one thread's writes in one order, and any two
  stores in one order.
- **environment.** As in `Open.Step`, per thread, with the operations
  of 2.6 interpreted by the mapping of 7.1:
  - a read reads through the thread's buffer;
  - a non-atomic, relaxed or release write is buffered;
  - a `seq_cst` store, an RMW, a `seq_cst` fence, any atomic operation
    on an object that is not lock-free (2.6), and `syncRel` and `syncAcq`
    (2.2) need an empty buffer and act on `mem`;
  - acquire and release fences do nothing.

  `spawn` adds a thread with an empty buffer and the registers the
  environment gives, checked as in 2.4. **`threadEnd` needs the ending
  thread's buffer to be empty**, so drains come first. A thread's exit
  goes through the kernel, which is serializing (11.2.2), and the stores a
  thread makes just before it exits, the one `pthread_join` relies on
  among them, are therefore never lost. The thread's state is removed
  only then. The environment is foreign code compiled with the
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
  instruction form one buffer group. A drain may take any entry of the
  oldest group, which gives the SDM's latitude for order. 11.2.4.1 also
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
  11.1.1 guarantees that only for naturally aligned accesses of up to 8
  bytes, unaligned ones within a cache line, and locked instructions
  (11.1.2). An access split across cache lines, or a wider plain access
  (SSE, `rep movs`), may be split on the hardware, and the split is observable only to a
  concurrent conflicting access. For the units' accesses, such an access
  corresponds to a source race, which is undefined, so the theorem
  already permits anything there. For the environment's accesses, it is
  the environment's race (2.6). The difference is recorded in
  `docs/TRUST.md` as a premise of the model. The alternative is to split
  such accesses into byte accesses in the model.
- **Interrupts, signals and context switches** are not modelled. A
  context switch passes through an interrupt and `iret`, and `iret` is a
  serializing instruction (SDM Vol. 3A, *Serializing Instructions*), so the thread's buffer drains before it resumes,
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
the fork, is a **footprint theorem** about Kraken's step. Kraken's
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

For the view memory of 5.2, a thread's buffer holds only bytes that were
mapped when the thread wrote them. Mappings change only through the
environment's allocations and frees, and a free of memory that a buffer
still holds bytes of is a race of the environment (2.6). So the view
memory and `mem` have the same domain.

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
initial thread's TLS instances (`Linked.mainTls`), no histories (every
location starts with its implicit initial entry, 3.2), empty race
records and channels, and the empty trace. -/
def ConcImageStart (units : List (Opts × Ast.Program)) (L : Link.Linked) (s₀ : MachineState)
    (c : C.Conc.CState × List C.Conc.TEvent) : Prop := …

/-- **The concurrency theorem (refinement), its statement.** Every
behaviour of the loaded image under x86-TSO, with any number of threads
the environment creates, is permitted by a behaviour of the concurrent
C semantics of the source units. A data race of the units is undefined
behaviour of the source (5.1.2.4p35), so it is covered by the
version with undefined behaviour: after a prefix at which some source
execution races, the target is unconstrained. -/
def ConcRefinesStatement (compile : Compiler) : Prop :=
  ∀ (E : C.Conc.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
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
state the DRF reading: no execution reaches a step at which **a race
check of the units** fails, that is, a step of the units' code that goes
to `wrong` by a race. A race in which the environment's access is the
later one goes to `envWrong` (2.6), so it is not counted. `Safe` implies
`RaceFree` so defined: `Safe` excludes every execution that reaches
`wrong`. So `ConcSafeStatement` is the theorem for programs whose units
are data-race-free and otherwise free of undefined behaviour, in every
environment that keeps its contracts, including race-freedom on its own
side.

`E` is the thread-aware environment specification of 2.5. The
sequential statements' `C.EnvSpec` lifts to it (`C.EnvSpec.toConc`), so
a contract written for one thread is used unchanged when no thread is
spawned.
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
  critical sections. Moving non-atomic accesses across relaxed atomics
  is allowed by the model (relaxed operations add no happens-before),
  but it is left for a later relaxation of the obligation.
- **Speculative reads** of shared memory are allowed only where the
  memory bridge proves the address mapped and readable. x86-TSO tolerates
  races (5.1.2.4 NOTE 20, p38), but the footprint obligation counts the read,
  so a speculative read must be covered by a source access in the same
  region, or proved dead and excluded from the obligation.
- **Atomic operations are never removed, merged or reordered** with each
  other in the first version, even where C would allow it (two adjacent
  relaxed loads of one location).
- Register promotion, GVN of loads, LICM and dead-store elimination of
  **non-atomic** shared accesses within a region between sync events are
  allowed. They are exactly the transformations DRF justifies (5.1.2.4
  NOTE 18, p36).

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
- **Mixed-compiler litmus runs**: each thread runs the same compiler,
  either one can pass alone, and an incompatible `seq_cst` convention
  (7.1: the barrier on the store side) shows only when compilers mix. So
  store buffering with `seq_cst` accesses is also run with one thread's
  store compiled by `lean-cc` and its following load by GCC (separate
  functions in separate objects), and the other way round, in every
  combination over the two threads. `r1 == r2 == 0` must never be
  observed. The same is done for message passing with release and
  acquire.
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
| (in flight) | sequential atomics (slug `atomics`: `AtomicStep` and its labels, 4.1–4.2); TLS (slug `tls`: `TlsMap`, `resolveIn`, `mainTls`, 4.3) | yes | — |
| **C3** | the access journal in `Mem` for ordinary accesses (4.1), including the direct byte accesses of `Red.memcpy`, with the check that no use of block contents escapes it | yes | atomics, coordinator's approval |
| **C4a** | first, the TLS map in `Act` and `Red.globalVar` through `resolveIn` (4.3); then `C/Conc/`: threads, `spawn`, `threadEnd`, per-thread TLS, clocks, race detection, histories, all load/store/RMW rules (3.2–3.5); `docs/C-SEMANTICS.md` section | yes | C3, tls |
| **C4b** | fences and `seq_cst` (3.5–3.6) | yes | C4a |
| **C4c** | the environment's atomic operations (any width for `libatomic`) and races (2.6); the channels (2.2); the thread-aware `C.Conc.EnvSpec` and its lift (2.5); example contracts for `pthread_create`/`join`, mutexes, `malloc`/`free` and `libatomic` | yes | C4a |
| **C4d** | litmus tests and the decision procedure | no | C4b, C4c |
| **C4e** | the axiomatic transcription and the soundness theorem | no | C4b |
| **C5** | `Target/X64/Tso.lean` (5.2–5.4), per-thread stacks and TLS areas and the `spawn` checks (2.4); `docs/TARGET-SEMANTICS.md` section; the footprint lemma for the emitted instructions | yes | C1 (parallel with C4) |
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
- **D2. The strengthenings of 1.2**: consume as acquire; no load
  buffering or out-of-thin-air; no store placed before a published
  entry; `seq_cst` loads at or after the frontier; `seq_cst` fences
  ordering relaxed accesses; mixed-size atomics and compare-exchange on
  read-only objects undefined. (a) accept all (recommended); (b) model
  consume and drop the strengthenings, at a large cost in the machine
  and the proof.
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
- **D9. How the library's synchronisation is modelled** (2.2). (a)
  abstract environment channels, `syncRel` and `syncAcq`, keyed by the
  environment (recommended: the library's internal objects are not
  program objects, 7.1.4p5); (b) atomic operations of the environment on
  blocks it allocates for the purpose, which needs the library's private
  memory to be blocks of the source.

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
>    of `undefined`, (a) the final `dmem` has the initial domain and
>    equals the initial `dmem` outside the spans of the
>    `require_write_access` effects the step issued; (b) two memories
>    that agree on the domain at every read and write span, and on the
>    contents at every read span, give the same hooks and the same
>    outcome up to memory, with final memories that agree on the write
>    spans. Mappedness must be part of it: `MachineData.store` probes its
>    destination with `Mem.loadInt` after the write hook, so unmapping a
>    written byte turns a store into `nonmem_store`. (c) Each write is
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
