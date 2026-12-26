# Concurrency: the C11-fragment memory model, x86-TSO and the concurrency theorem

Status: **design note for milestone 10** (PLAN.md, *Milestones* 10;
ledger decision 25: finishing the C semantics includes this milestone).
There is no Lean code yet. The note proposes the source memory model, how
threads enter the open semantics, the target-side shared-memory model,
the theorem statements, the compiler's obligations and a sequence of PRs.
The theorem statements (section 6) are in part B (#149).
Every decision is collected in section 10 with its resolution.

**This is part B of two, and the whole note.** Part A (PR #281) is the
memory model and its mechanisms: section 1 except item 13 of 1.2, the
generic channel definition at the opening of 2.2, sections 3, 4 and 5,
7.1, 7.3, part of section 8, and section 10. Part B (this PR, stacked on
part A) adds item 13 of 1.2, items 29 and 30 and the later departures (31 to 38), the corollary sentences at the ends of items 11 and 28 and a sentence of item 15, then 2.1, the rest of 2.2 (the keys in detail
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
- the sequential atomics and TLS PRs, since merged (section 4; slugs `atomics` and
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
rows for the SDM sections, the GCC manual section, and the pinned
`libatomic.so.1.2.0` (by disassembly) to `docs/SOURCES.md`; the rows for
POSIX.1-2017 and the pinned glibc `libc.so.6` land with Part B's library
contracts (#149).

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
11. Cross-repository requests (drafts; item 3 filed)
12. Open for implementing PRs

## 1. The fragment of the C11 model

### 1.1 What is in

- **Threads**, created and joined through the C library's C11 calls
  (`thrd_create`, `thrd_join`), which are external functions: the
  environment creates threads (section 2). Unit references to
  `pthread_*` are refused at intake (Part B 2.2, #371).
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
  operators on `_Atomic` objects, which are `seq_cst` operations. The
  public `<stdatomic.h>` macros that GCC 11 wraps in a statement
  expression or a compound literal (`atomic_load`, `atomic_store`,
  `atomic_exchange`, `atomic_compare_exchange_*`, `atomic_init`, and
  `kill_dependency`, a statement expression) stay
  outside the profile while intake refuses those wrappers (`.stmtExpr`,
  `.compoundLit`, `VerifiedCCSpec/Frontend/Slice.lean`); lifting those
  intake refusals is a separate prerequisite, and 6.2's site checks stay the gate on
  generated generic-helper calls only.
- **Orders**: `relaxed`, `acquire`, `release`, `acq_rel` and `seq_cst`
  (7.17.3p2–6). `consume` is accepted and treated as `acquire` (1.2),
  except on an inline clear: a constant `consume` clear is refused and a
  runtime one becomes `seq_cst` (1.2.14); the out-of-line
  `atomic_flag_clear_explicit` follows its named contract (part B 2.6).
- **Fences**: `atomic_thread_fence` with every order (7.17.4.1; the
  7.17.4p2–4 synchronisation rules and the 7.17.3p9–11 rules for
  `seq_cst` fences). `atomic_signal_fence` constrains only a thread and
  signal handlers executed in it (7.17.4.2p2). Signals are outside the
  theorem (PLAN.md, *Language scope*), so it has no effect between
  threads and is a no-op in the model.
- **Release sequences** as C17 defines them (5.1.2.4p10, with the
  "same thread" clause), **synchronizes-with** (5.1.2.4p11, 7.17.4p2–4)
  and **happens-before** (5.1.2.4p16, p18).
- **`libatomic` calls on lock-free objects only.** Objects that are not
  lock-free are refused (1.4, N5). The frontend calls `libatomic`'s
  generic entry points (`__atomic_load` and the rest) for an operation
  whose order is not a constant, or whose buffers the typed lowering
  does not accept (1.2.9). These are external calls. Their
  contracts perform one indivisible operation on the whole object
  (2.6), which is naturally aligned and of 1, 2, 4 or 8 bytes (the
  exact-width path). **These generic-helper contracts are for generated
  calls once 6.2's site checks land** (the frontend's `generated` flag,
  kim-em/lean-c-frontend#228, is pinned on main by #526): until then `Intake` refuses every call to the four generic
  symbols (`__atomic_load`, `__atomic_store`, `__atomic_exchange`,
  `__atomic_compare_exchange`), so a runtime-order load of an aligned
  `_Atomic int` is refused today. The sized entry points of 1, 2, 4 and
  8 bytes (`__atomic_load_4` and the like) and the lock-free query are
  not behind that gate; the pinned frontend does not yet admit the sized
  entry points' direct spelling (a frontend prerequisite of PR C4c).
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
C17 has no clause for, the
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
   then has no effect, and is not modelled (the header's
   `kill_dependency` is refused at intake, 1.1).
2. **No out-of-thin-air values, and no load buffering.** 7.17.3p13
   constrains atomic stores to values computable by a finite sequence of
   evaluations. NOTE 3 (p14) shows that this still allows the "load
   buffering" outcome `r1 == r2 == 42` of its first example. p15 asks
   that implementations not allow the self-justifying outcome of its
   example, but only as recommended practice. The machine of section 3
   lets a load read only a store that has already been executed in the
   interleaving. So the union of sequenced-before and reads-from is
   acyclic in every execution: no cycle of loads and the stores they
   read closes back through sequenced-before. This excludes both
   examples. x86-64 never reorders a store before an older load (SDM
   11.2.2: "writes are not reordered with older reads"), so compiled
   code has no such outcomes either. The compiler must not move an
   atomic or shared store above an earlier atomic load. **The machine
   enforces the acyclicity reading of p13, not its literal one**
   (decision D15). Read literally, p13 asks for one finite sequence of
   evaluations, each observing the last prior assignment in it, that
   computes the stored value. That excludes more than out-of-thin-air
   values: with `x` and `y` initially 0 and stored `1` by two threads, a
   reader that loads `x` and then, depending on the value, loads `y`
   (else a dummy atomic), storing the difference in `a`, a mirror reader
   from `y` to `x` storing into `b`, and a fifth thread storing `a + b`,
   both readers can see `(1, 0)` in the machine (relaxed or acquire
   loads, as in C17's other rules), so the fifth thread can store `2`,
   but no single sequence justifies `2`: each dependent second load
   would have to come before the other writer's store. The machine
   allows that execution; x86-TSO does not (its stores become visible to
   all other threads at once), so the target never shows it. The
   acyclicity reading is the settled interpretation, and the C17
   corollary excludes the literal one: its claim about p13 is narrowed
   to the acyclicity reading.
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
6. **Atomic locations are spans** (the coordinator's ruling under
   decision 44). The machine keeps one history, with one modification
   order, per location (block, offset, width), whatever the type of the
   access. This is at least as strict as C17, because it fixes a choice
   rather than widening it. Two atomic accesses of different types to
   one span arise only in two ways. In allocated storage, a store sets
   the effective type (6.5p6), and the span is still one scalar object,
   so one atomic object with one modification order is C17's reading.
   Otherwise an access through a type the object's effective type does
   not allow is undefined (6.5p7), so any history is sound. **Unions
   with atomic members, mixed-size atomic accesses, and non-atomic
   accesses to a location that already has an atomic history while
   another thread is live are outside the fragment** (1.4, N2 and N3;
   the execution-level parts are corollary exclusions, not intake
   refusals). The retirement rules, the per-byte
   ordering record and the overlap verdict of earlier drafts are removed
   by the 2026-12-17 narrowing ruling.
7. **A compare-exchange needs a writable object even when it fails
   (restriction).** 7.17.7.4p3 calls compare-exchange an atomic
   read-modify-write operation whatever its outcome, and `lock cmpxchg`
   writes its destination even when the comparison fails (SDM,
   `CMPXCHG`). A compare-exchange on an object defined `const` is
   reachable only through a cast that removes the qualifier, since the
   generic functions take a pointer to non-`const` (7.17.7.4p1). Making
   it undefined on failure too is an explicit restriction. The
   sequential atomics PR applies it (section 4). Writability is the
   inherited block-level check (`Mem.WritableAt`, `docs/C-SEMANTICS.md`,
   *Writability*): a `const` subobject of a writable block (a foreign
   structure's `const` member reached through a cast) passes it, so a
   compare-exchange there, or a failed write-back into such an
   `expected`, is defined in the semantics where C17 makes it undefined
   (6.7.3p7), which only adds executions the compiler must keep.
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
   concurrent machine inherits that. The per-thread clock of 3.3
   orders a thread's steps in **execution order**, which orders more
   than sequenced-before does (the two reads of `x + y` are unsequenced,
   6.5p3). The extra edges join two evaluations of one thread only, and
   **change no race or coherence judgment**: every synchronising
   operation of a thread (an atomic operation, a fence, an external call)
   is a step that is sequenced, one way or the other, with every other
   evaluation of the thread, so an access that executes before it is
   sequenced before it, and one that executes after it is sequenced after
   it. Every edge to another thread therefore leaves from a C17
   sequenced-before edge, and a conflict between two unsequenced
   evaluations of one thread is the sequential semantics' 6.5p2 verdict,
   not a race. The validation proof (3.1) carries this as its clock
   invariant. The cost is one
   difference from C17, which the litmus table of 3.7 shows:
   `ready = (data = 1)`, with `ready` atomic and `data` not, is
   race-free against a reader that acquires `ready` and then reads
   `data`. In C17 the write of `data` is a side effect of an operand,
   not sequenced before the store to `ready`, so it races. This makes
   the semantics more defined than C17. It restricts only the compiler,
   which must complete an atomic operator's operands, side effects
   included, before the operation. The mapping of 7.1 does: the
   operation is one instruction, one helper call or a retry loop whose
   first sample follows the operands, no attempt evaluating one again. `(data = 1) + (ready = 1)` still races, because the
   interleaving that stores `ready` first exists. `(data = 1, ready = 1)`
   is race-free under both readings.
9. **Not modelled.** Dependency ordering (item 1), signal handlers and
   `atomic_signal_fence` between a thread and its handler, `fork`,
   **thread cancellation of either kind** (units cannot reference `pthread_cancel`, which intake
   refuses with every `pthread_*` name, Part B 2.2, and foreign
   cancellation of a unit's thread is outside the model, so no unit
   thread is ever cancelled),
   memory-mapped I/O, and non-temporal or write-combining memory (5.4).
   For an `_Atomic` object that is not lock-free the frontend may
   produce a `libatomic` call, and the concurrency profile refuses the
   operation (1.4, N5). **A lock-free object can be reached both inline
   and through `libatomic`**: the sequential atomics PR sends an
   operation whose order is not a constant to `libatomic`, even for a
   lock-free object (loads, stores, exchanges and compare-exchanges;
   fences, flag operations and lock-free RMWs are made `seq_cst`
   instead, item 14). The reviewed frontend revision (`82abe900d`, 3.2)
   emits the generic entry point, `__atomic_load(size, ptr, out, order)`
   (`CFrontend/Elab/Body.lean`, `genLoad`), and reads the result from a
   temporary; such calls stay refused at intake until
   6.2's site checks land (1.1), so what follows is the contract for
   generated calls after that gate. (For a generic compare-exchange the
   pinned frontend drops the `weak` argument's side effects before the
   call outside sizes 1, 2, 4, 8 and 16, kim-em/lean-c-frontend#160, and
   a nonconstant `weak` with no side effects whatever the size (#158),
   settled frontend departures that 2.6 records. Such a program is refused, not only documented: main's
   driver refuses every atomic builtin before elaboration, and the
   generic compare-exchange stays refused until a targeted refusal of a
   non-constant or side-effecting `weak` argument exists, 2.6.) Its
   contract is the atomic operation on the object plus an ordinary
   write, with origin `prog`, of the bytes read to `*out`. That write is
   `EnvOp.writeRep` (2.6), fed from the copy register that the atomic
   read fills: it stores the abstract bytes of the history entry read,
   pointer fragments included, with only the address and length in the
   label, not the integer bytes of `EnvOp.write`, which would lose the
   provenance of an unexposed pointee (PLAN.md, the memory model). The
   same holds for the write to `*expected` after a failed
   compare-exchange through the helper. **The helpers also read
   caller-provided buffers**: the generic `__atomic_store` reads `*val`,
   `__atomic_exchange` reads `*val` and writes `*ret` (the two must not
   overlap, item 17), and the generic compare-exchange reads both `*expected` and
   `*desired` on either outcome, before the comparison (2.6); the sized
   compare-exchange takes `desired` by value. Each read is an ordinary
   access with origin `prog` (journalled as any `EnvOp`) and a `readRep`
   into the copy register, from which the atomic update takes the
   abstract bytes it writes, so that a pointer stored through the helper
   keeps its fragments. Such a call's environment operation (2.6) has
   the object's block, offset and width, **taken from the call's pointer
   arguments at entry** (their block and offset, not their address), and
   so has each caller buffer's access: if a peer ends the block's
   lifetime while the call is pending, the helper's access gets 1.2.10's
   lifetime verdict, even when a new object occupies the address
   (6.2.4p2). It is the same location
   (3.2) as the inline accesses and shares their modification order. It
   is not a mixed-size access. On the target, the sized helpers follow
   the pinned runtime's paths, not the inline mapping of 7.1:
   `__atomic_store_4` is an `xchg` even for a relaxed store (5.2), and
   each call is one step by the one-step premise (`docs/TRUST.md`). An access at another offset or width whose bytes overlap the location is mixed-size, outside the fragment by N3's execution-level exclusion (1.4); a disjoint span (`s.b` beside `s.a`) is another location. Dynamic TLS
   (the general- and local-dynamic models that `docs/PROFILE.md` lists
   for shared libraries, where a module's block for a thread is
   allocated on first use) is left out of the first version: the theorem
   covers units linked into the executable, with static TLS (2.4,
   decision D11).
10. **The end of an object's lifetime conflicts with every access to it
    (restriction).** 6.2.4p2 makes a reference to an object outside its
    lifetime undefined. In a multi-threaded execution, the machine reads
    "inside the lifetime" as "happens before the end of the lifetime".
    The end of a lifetime is the return or block exit for an automatic
    object, `threadEnd` for a thread-local one, and the deallocation for
    an allocated one. Each end is recorded as a write to every byte of
    the object, by the thread that ends it, and race-checked like any
    access (3.3). **Its origin is the deallocation's**: `prog` for a
    lifetime the program ends (a return, a block exit, the `threadEnd`
    of a thread the units created or whose end is a compiled `thrd_exit`
    or start-routine return, or a `free` made on the program's behalf),
    and `env` for an environment-owned allocation that foreign code
    frees on its own account (`EnvOps.free`), or the `threadEnd` of a
    foreign worker that exits on its own account (its thread-local
    objects' retirement). So another thread's access to a local, a
    thread-local or a heap object must happen before the object dies: an
    unordered pair is a lifetime violation, and an access ordered after
    the end is the access's own failure (6.2.4p2), both charged by 3.3's
    attribution rule (a foreign worker's write still buffered when a unit
    frees the object is the environment's). C17 does not say how a lifetime's end is ordered
    with other threads, so this is a documented restriction. x86-64
    needs it: a store still in another thread's buffer when the object
    dies could drain into whatever reuses the storage, a later frame, a
    new thread's TLS area, a new allocation, all of which the source
    gives fresh blocks. Under the restriction that happens only after
    the source's undefined behaviour (5.5).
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
    strengthening as for the bytes of one scalar. The machine and the
    internal transcription (`C17Exec.Consistent`, 3.1) use these
    byte-level locations, so the machine finds no race there; the **C17
    corollary excludes** that execution by its 3.14 hypothesis (3.1,
    6.2). **This is the concurrency model's own notion of conflict, not
    the sequential `Touch.Same`**: two accesses conflict when their byte
    ranges overlap in one block. `Touch.Same` (unsequenced accesses,
    6.5p2) is narrower (its guards on main: the same span and
    whole-complex agreement, a representation access inside the other's
    range, `Touch.cplx`). So a 4-byte and an 8-byte member of a union, written
    by two threads without synchronisation, race here, while the same
    two writes unsequenced in one thread are not "the same location" for
    `Touch.Same`. **That the union members race is a reading, not
    normative text** (the coordinator's ruling under decision 44). 3.14
    makes each member a memory location of its own and 5.1.2.4p4 defines
    conflict per memory location, so the normative text alone could be
    read as making the two writes non-conflicting and the program
    defined. 6.5.2.3's footnote 99 gives, as a data race, an access to a
    whole union in one thread that conflicts with an access to a member
    in another, so it treats overlapping storage as conflicting. The
    machine takes that reading: unordered accesses through overlapping
    union members, at least one a write and one not atomic, are a data
    race. No implementation gives the literal reading. The C-SEMANTICS
    entry that the implementing PR writes for this verdict is tagged **"UB by interpretation"**; so is the whole-span journal of a typed aggregate load, store or initialisation (`Mem.LoadAgg`, `StoreAgg`, `InitAgg`), padding included, which 6.2.6.1p6 and footnote 51 let omit padding: unreachable while intake refuses structure values (`tests/intake/reject/struct-copyinit.c`, `struct-param.c`, `struct-return.c`) but the structure assignment of the aggregates unblocker's PR B (`Slice.copyOk`; since the nauty padding lift of a structure with padding bytes too, which its whole span then includes, `tests/intake/accept/struct-assign-pad.c`), the profile's dependency, and an explicit `memcpy` accesses it (7.24.2.1p2). The two notions answer
    different questions (5.1.2.4p4 and 6.5p2) and are kept separate; the
    race check does not use `Touch.Same`. The alternative, per-object
    locations from effective types, is decision D12.
12. **`atomic_init` is a relaxed atomic store (strengthening).**
    7.17.2.2p3: initialisation "does not avoid data races; concurrent
    access to the variable being initialized, even via an atomic
    operation, constitutes a data race". GCC 11's `<stdatomic.h>` and
    the frontend both make it a relaxed store (3.2). Reading it as one
    finds fewer races than C17, so it is more defined, and it restricts
    only the compiler, which compiles it as a relaxed store anyway. A
    program that races with its own initialisation then has no data
    race, its loads reading the stored value or the entry before it.
    That removes the race, not every undefined case: for an automatic
    atomic without an initialiser the entry before it is the implicit
    one, holding indeterminate bytes. The load itself is defined: the inherited decoder gives an indeterminate value for them (`.undef`
    for a one-byte object, `.mixed` for a wider one), which can be copied
    (`docs/C-SEMANTICS.md`, *Bytes and the uninitialised-read rule*),
    and a later use of the value, in arithmetic or a comparison, goes
    `wrong`, as for any indeterminate value. Treating it as a non-atomic
    store instead is decision D13 (b), which needs R10.
13. **Atomic operations beyond the word path are refused
   (restriction; its type check is at compile time).** 1.4's N5 refuses every
   atomic operation on an object that is not lock-free and every
   statically recognised `libatomic` entry-point call (a call through an
   environment-supplied pointer is an ordinary foreign call, 6.2) that accesses an object that is not both naturally aligned and of 1, 2, 4 or 8 bytes (a lock-free query accesses no object and is exempt, 1.4, 6.2), taking the type as written at the operation after
   any cast; the accepted operations are on the word path (5.2), which
   accesses exactly the object (a sized `__atomic_test_and_set_N`
   accesses its low byte, whose alignment and span, not the cast type's,
   are checked, 2.6). **Raw references to the generic helper
   symbols are refused too**: a declaration or call that names
   `__atomic_load`, `__atomic_store`, `__atomic_exchange` or
   `__atomic_compare_exchange` directly, through an `asm` label or
   through an alias, is refused, even unused: a call of the raw symbol
   passes a byte count and a `void *` with no atomic operand type for
   intake to check. This is a reference to the external
   ABI symbol; GCC's type-generic builtins of the same spelling, which
   `<stdatomic.h>` expands to, are not raw references, and only the call
   their lowering generates to the symbol is under the temporary gate
   below. The pinned frontend lowers a
   builtin to an ordinary external `.call` (`libatomicCall`,
   `LeanCFrontend/Elab/Expr.lean`), which can reuse an existing declaration
   of the symbol, so the check runs **on the unit before lowering**: a
   declaration whose name or `asm` label is one of those symbols, or an
   `alias` attribute that targets one, is refused there, as is an inline
   or top-level `asm` template that names one, or defines a symbol alias
   (`.set`, `.equ`, `.weakref`) targeting one; the check adds no
   restriction on other aliases (the slice's own `alias` and `asm` refusals still apply). The linked-image check rejects any other
   reference from a verified unit's code to those symbols than the call
   sites the compiler records for its own lowered calls, and checks
   each symbol's `R_X86_64_JUMP_SLOT` binding separately (relocation
   forms: C4c, section 12). **The semantics does not check the pointer
   conversion** (`docs/C-SEMANTICS.md`, *Alignment*), so a generated
   helper call whose address is not aligned to the size is `wrong`,
   since a misaligned operand is no valid pointer to the object
   (6.3.2.3p5 and p7, 6.5.3.2p4, 7.1.4p1). **Every generated call to the four generic symbols** (such
   as a runtime-order load of an aligned `_Atomic int`, 1.2.9) stays
   refused at intake (a flagged call is `slice.atomic`, #526) until C4c's
   contracts and 6.2's site checks land; the raw-reference refusal is permanent,
   and the sized entry points and the lock-free query do not wait. A
   type-based refusal's message names the type's size and alignment, and
   a raw-reference refusal names the symbol. Tests: deferred to PR C4c.
14. **Runtime orders that the frontend makes `seq_cst`
    (strengthening).** At the reviewed frontend revision, an order that
    is not a constant does not always reach `libatomic`: `memOrderOf`
    turns the order of a fence and of the `atomic_flag` operations into
    `seq_cst`, and `atomicRMWOrLoop` does the same for a lock-free RMW
    (`CFrontend/Elab/Body.lean` at `82abe900d`). So
    `atomic_thread_fence(o)` with a runtime `o == memory_order_relaxed`
    enters the semantics as a `seq_cst` fence. A stronger order adds
    happens-before edges (7.17.4p2–4) and also constraints on S and on
    coherence (7.17.3p6, p9–11: in relaxed store buffering with both
    intervening fences promoted, two zero reads are ruled out by the
    frontier even with no fence-to-fence synchronizes-with; a constant
    order whose fold overflows is refused, 1.4); both only
    remove executions, so this finds fewer races and is more defined
    than C17, and it restricts only the compiler, which emits the
    `seq_cst` code. The frontend replaces the order **before** checking
    it, so an invalid runtime order is replaced too:
    `atomic_flag_clear_explicit` with a runtime `memory_order_acquire`,
    which 7.17.8.2p2 forbids, becomes a valid `seq_cst` clear. That is a
    separate departure, of the same kind: it defines what C17 leaves
    undefined. **`consume` is different**: 7.17.8.2p2 forbids only
    `memory_order_acquire` and `memory_order_acq_rel` for a clear, so a
    clear with `memory_order_consume` is valid C17. The frontend rejects
    the constant form of the inline clear (its `isStoreOrder` check,
    frontend policy, a refusal and so a restriction of the fragment), and makes a runtime
    `consume` a `seq_cst` clear, as for any runtime order. The order
    expression itself is evaluated, its reads and side effects included,
    unsequenced with the other operands (`memOrderOf` and `unseqRMW` at
    the current pin, lean-c-frontend 92db4912; at `82abe900d` one without
    side effects was dropped).
15. **The folded lock-free query's argument is not evaluated (restriction).**
    `atomic_is_lock_free(p++)` (7.17.5.1) is folded to a constant when
    the answer is known (`lockFreeQuery`), and the folded form does not
    evaluate `p++` (a query that does not fold, such as one with a
    non-constant size, is an emitted `__atomic_is_lock_free` call, which
    evaluates its arguments and takes the named query contract, 2.6); the pinned GCC 11.5 also drops `p++` in that form,
    but not every side effect: for `__atomic_is_lock_free(4, (++side,
    &x))` it emits the increment while folding the answer to 1, and the
    pinned frontend keeps it too (`lockFreeEvaluated`), so only the forms
    GCC also drops, such as `p++`, are dropped. 7.1.4p1 asks a library function
    implemented as a macro to evaluate each argument exactly once, and the
    fold drops more than side effects: the argument's reads (a race with
    an unsynchronised write of `p` in `atomic_is_lock_free(p)`, an acquire
    load's synchronisation, an exposure, a provenance commitment, a
    conflict with an unsequenced sibling, 6.5p2) and its undefined
    evaluations (`atomic_is_lock_free(*pp)` with `pp` null, 6.5.3.2p4).
    The semantics sees the AST, so the theorems cannot notice (a frontend
    departure, `docs/TRUST.md`). **So the driver refuses, before folding,
    every `atomic_is_lock_free` and `__atomic_is_lock_free` whose pointer
    argument is not a null pointer constant or `&` applied to a (possibly
    parenthesised) identifier naming an object of static or automatic
    storage duration** (1.4; round 141), which subsumes the earlier
    side-effect, atomic-access, exposure and object-read triggers: such an
    argument reads no object, has no side effect, commits no provenance
    and, its identifier in scope, is never undefined, so the fold erases
    nothing C17 or the semantics observes and the C17 corollary needs no
    hypothesis for it; a size or null-pointer argument whose fold
    overflows is refused too (1.4). The refusal is a completeness gap; an emitted
    (unfolded) query is refused alike, for simplicity.
16. **`atomic_fetch_add` and `atomic_fetch_sub` on an atomic pointer add
    bytes (implementation choice).** 7.17.7.5p1 makes these operations
    "applicable to an object of any atomic integer type"; p3 mentions
    address types ("the result may be an undefined address") and NOTE p5
    likens them to `+=`, which scales by the pointee's size. GCC 11's
    `<stdatomic.h>` expands `atomic_fetch_add` to `__atomic_fetch_add`,
    which the frontend lowers, as GCC documents, as an addition of bytes
    (`.ptrAdd 1`); only Clang's `__c11_atomic_fetch_add` scales. So
    `atomic_fetch_add(&p, 1)` on an `_Atomic(int *)` advances `p` by one
    byte. The design keeps GCC's meaning, as the profile's choice for a
    case C17 does not define clearly, and records it in
    `docs/PROFILE.md` (PR C1).
17. **Overlapping exchange buffers are undefined (restriction).** The
    generic `__atomic_exchange` contract reads `*val` and writes `*ret`
    as separate ordinary accesses around the atomic exchange (2.6), so
    with overlapping buffers the bytes it installs and returns depend on
    the order of those copies. C17's `atomic_exchange` passes its
    operand by value, and GCC 11's header passes distinct temporaries,
    so only the raw GNU builtin reaches this. The contract's
    precondition requires `val` and `ret` to be disjoint, **and each of
    them disjoint from the atomic object**. Failing the precondition is
    the program's undefined behaviour (`wrong`). Since only the GNU
    builtin, which C17 does not define, can reach this, no C17-defined
    program is affected.
18. **(Removed by the 2026-12-17 narrowing ruling.)** Objects that are
    not lock-free are refused (1.4, N5), so no RMW is lowered to a
    helper load and a compare-exchange loop.
19. **An access through a zero-size allocation's result is defined
    (strengthening).** `malloc(0)`, `calloc` with a zero size,
    `aligned_alloc(al, 0)` with a supported alignment, and
    `realloc(NULL, 0)`, on success, return a block of one reserved byte (2.2), at the
    requested alignment for `aligned_alloc`, for its identity and the
    allocator's channels, and the semantics does not forbid accessing
    it, while 7.22.3p1 does. A program that makes such an access is
    defined here and undefined in C17, so the C17 corollary (3.1) is
    stated for executions without one.
20. **A static `atomic_flag` without `ATOMIC_FLAG_INIT` starts clear
    (strengthening).** C17 7.17.8p4 makes the state of an `atomic_flag`
    that is not explicitly initialised with `ATOMIC_FLAG_INIT`
    indeterminate. The initial history entry of a static or thread-local
    one holds its zero-initialised bytes (3.4), which GCC's
    representation reads as clear, so the semantics starts it clear,
    defining what C17 leaves indeterminate. **An automatic one without
    an initialiser is a restriction**: it holds indeterminate bytes, and
    the frontend lowers `atomic_flag_test_and_set` to a byte exchange
    followed by a conversion to `_Bool`, which cannot convert an
    indeterminate byte, so its first test-and-set is undefined here,
    where C17 gives it one of the two states.
21. **`thrd_exit` (and `pthread_exit`) ends the thread's automatic
    objects before its TSS destructors run (restriction).** C17 runs the
    destructors before the thread terminates (7.26.5.5p2–4), and the
    blocks of the activations that called `thrd_exit` have not ended
    (6.2.4p6), so a destructor may use a pointer to such a local. The
    pinned glibc unwinds the stack first and runs the destructors on the
    freed stack, where a local's storage can be reused, and the
    semantics follows it (2.1): such a use is undefined here. Programs
    that return from their start function are unaffected, since their
    locals have already ended in C17 too.
22. **(Removed by the 2026-12-17 stdio ruling.)** Units make no stream
   call (Part B 2.6); the stream model is docs/design/CONCURRENCY-STDIO.md's.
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
26. **(Removed by the 2026-12-17 stdio ruling.)** As item 22.
27. **Registering an exit handler orders memory before the handler
   (strengthening).** C17 7.22.4.2 and 7.22.4.3 say when a handler
   runs, not that the registrar's earlier writes are visible to it. The
   pinned glibc's handler list is guarded by a lock that each
   registration releases and the exiting thread takes before each
   handler (2.1), which gives that ordering; the contracts follow it with
   a channel that has no C17 witness, so an execution that relies on it
   (3.1's redundancy rule) is outside the C17 corollary (6.2). It binds only the runtime.
28. **(Removed by the round-124 ruling.)** Units cannot create a
   recursive mutex or call `cnd_timedwait` (2.2's refusals), so no
   condition wait is entered with its mutex held more than once.
29. **An initialiser that ends its thread resets its `once_flag`
   (follows the pinned runtime).** 7.26.2.1p2 says that `call_once`
   calls `func` "exactly once, the first time `call_once` is called with
   that value of `flag`". When an effective call's function ends its
   thread (by `thrd_exit`, or by a foreign call that ends it), the pinned glibc resets the flag and wakes the
   waiters during the unwind (2.2), with no program write, and the next
   effective `call_once` runs its own function argument, which may be
   another function (observed: the first thread
   exits inside its initialiser, and a second `call_once` reruns it).
   The design follows it (2.2). It binds only the runtime. An execution
   that takes this reset is outside the C17 corollary (6.2), and what the rerun enables is a decision-72 blocker (this section's end). The other
   reset, by a program write of `ONCE_FLAG_INIT`'s bytes, was removed by
   the round-124 ruling: a unit uses a flag's address only as
   `call_once`'s literal first argument and never accesses its bytes
   (2.2's refusals), and a foreign component that exposes one is `envBad`.
30. **A `thrd_exit` from inside a TSS destructor restarts the
   destructor passes (follows the pinned runtime).** 7.26.5.5p3 and 7.26.1p3 bound the destructor passes of a thread's termination by `TSS_DTOR_ITERATIONS`, and so the invocations of a re-arming key's destructor (each pass invokes every eligible key's, 7.26.5.5p2). On the pinned glibc a `thrd_exit` called from a destructor starts the passes again, so
   a destructor that re-arms its key runs up to `TSS_DTOR_ITERATIONS`
   more times, and the nested call's result replaces the first
   (observed: a destructor that re-arms its key and calls `thrd_exit(9)`
   on its fourth invocation is invoked four more times, and the join
   returns `thrd_success` and stores 9 through `res`, not the start
   routine's 7). A destructor that writes a
   counter on each invocation therefore makes memory accesses C17 does
   not have. The design follows the runtime (2.1). It binds only the
   runtime. The nested call may also skip destructors the interrupted
   pass had not invoked (2.1). An execution in which a destructor calls
   `thrd_exit` is outside the C17 corollary (6.2), and what the restart's extra invocations or a truncated pass's skipped destructors enable is a decision-72 blocker (this section's end).
31. **The destructor passes clear a null-destructor key's value (follows
   the pinned runtime, decision 43).** 7.26.5.5p2 describes the passes
   for keys with non-null destructors only, so a key created with a null
   destructor keeps its value. On the pinned glibc each pass clears every
   non-null slot it visits, null-destructor keys included, in the
   pass's order (a pass a destructor's `thrd_exit` interrupts may leave
   later slots unvisited, 1.2.30), so a `tss_get` of such a key from another key's
   destructor may return null. The design follows the runtime (2.1); an
   execution in which a `tss_get` from a destructor observes that clear
   (the key's last value set by a `tss_set` was non-null, and the pass
   cleared it) is outside the C17 corollary (6.2). A destructor's own
   `tss_set(key, NULL)` is an ordinary clear, as in C17. C-SEMANTICS anchor
   `c17-141`.
32. **A failed `tss_create` leaves `*key` unwritten (follows the pinned
   runtime).** 7.26.6.1p6 sets `*key` to an indeterminate value on
   failure, a write; the pinned glibc writes nothing (2.1). The access
   differs, so an execution that takes this path is outside the C17
   corollary (6.2). C-SEMANTICS anchor `c17-130`.
33. **A `tss_set` whose allocation fails returns `thrd_nomem`** (follows
   the pinned runtime), where 7.26.6.4p4 gives `thrd_error` (2.1). A
   result departure: covered only as a memory-model execution (6.2).
   C-SEMANTICS anchor `c17-131`.
34. **A `thrd_create` that fails for lack of memory returns `thrd_error`**,
   before the clone (no stack) or in it (`clone`'s `ENOMEM`, which the
   runtime maps to `EAGAIN`) (follows the pinned runtime), where 7.26.5.1p4 gives `thrd_nomem`
   for a failed allocation (2.2). A result departure: covered only as a
   memory-model execution (6.2). C-SEMANTICS anchor `c17-132`.
35. **`aligned_alloc` attempts some unsupported alignments** (follows
   the pinned runtime): an alignment of zero or one that is not a power
   of two, up to its `SIZE_MAX / 2 + 1` bound, is not refused (one up to 16 is served by `malloc`, whose storage is 16-byte aligned; a larger one is rounded up to the next power of two) and the
   allocation attempted, which may still fail for lack of memory, where
   7.22.3.1p2 requires null (2.2). A result and allocation departure
   (a successful call creates a live block, even if its result is
   discarded); 6.2 excludes every execution in which such a call
   succeeds, since its allocator state has no C17 counterpart (a later
   in-place shrink and tail reuse can lose a 7.22.3p2 edge without
   touching the storage).
   C-SEMANTICS anchor `c17-133`.
36. **An `atexit` registration can fail for lack of memory before 32
   have succeeded** (follows the pinned runtime, whose static initial
   block for the `atexit` list also holds its own registration, the
   loader's finalizer), where 7.22.4.2p3 requires support for at least
   32 (2.1). The `at_quick_exit` list has its own initial block, empty
   before loader constructors run (earlier foreign registrations count), so its first 32 registrations need no allocation and
   cannot fail for memory (7.22.4.3p3 holds while registration is open). The shared cutoff (2.1) is part of the departure: once either exit processing finds its list empty, a registration with the other API fails too, though C17 leaves unspecified only a registration that does not happen before that API's own `exit` or `quick_exit` call (7.22.4.2p2, 7.22.4.3p2). A
   result departure: covered only as a memory-model execution (6.2).
   C-SEMANTICS anchor `c17-134`.
37. Removed by the round-125 ruling: not a departure (7.5p3 lets a
   library call set `errno`; `free`'s read and restore of it is 2.2's).
38. Removed by the round-136 ruling; units make no stream call (2.6);
   anchor `c17-136` is retired.

**Every `wrong` verdict an execution reaches only by taking one of Part B's runtime departures (items 29 to 36) is a decision-72 blocker** (#477; 12, round 124): C17 has no counterpart for what a departure changes, a call it does not make or one it makes that the runtime skips (29, 30), a clear or an unwritten `*key` (31, 32), or a result or failure it does not give (33 to 36), so the races and undefined operations of an added call's accesses, and of the threads, handlers and branches a departure enables or that a skipped call leaves unordered, are less defined (`envWrong` instead where 3.3 attributes the race to a foreign component's own access). Lifting the blocker leaves in place the 6.2 exclusions of items 29 to 32 and of 35's success; 33, 34, 36 and 35's failure path stay covered only as memory-model executions (6.2).

Tests for this section: deferred to PR C4a, except item 13's (C4c) and
Part B's departures (items 29 to 36), whose contract tests are C4c's and whose corollary
checks are C6's.

### 1.3 Volatile is not atomic

A `volatile` access is an observable event (`Event.vol`), but it is not
atomic. Two `volatile` accesses in different threads that conflict and
are not ordered by happens-before race, and the race is undefined
(5.1.2.4p35 makes no exception for `volatile`); that example is of
non-atomic `volatile` objects. `volatile`-qualified atomic objects are
outside the concurrent fragment (1.4, N1), so no access of a unit is
both an atomic operation and a `volatile` event.

### 1.4 Known restrictions and imprecisions (interim)

These are refusals by `Intake` that last until a named later PR lifts
them. They are not departures from C17 (1.2): a refused program is
outside the fragment, not given a different meaning.

- **`_Atomic` aggregates, wherever declared, and inline atomic
  operations on them** (an object of such a type, `atomic_flag`
  included, so `(atomic_flag_test_and_set)(&f)` is admitted only once
  R13 lands), until R13 (4.2; queue item *atomic-aggregates*),
  which also supplies their layout: GCC inlines the lock-free ones of
  size 1, 2, 4 or 8, but the sequential rules size their access through
  the scalar `accessOf`, so such a node would not step.
- **A compare-exchange with success write-back**
  (`.atomicCompareExchange` with its write-back flag set,
  `AtomicStep.casOkWB`), refused by the AST check whatever its producer,
  until its success phase and journal are specified (4.1, 4.2).
- **The atomics forms of the documented frontend gaps**
  (`docs/C-SEMANTICS.md`, *Atomics*), each until its frontend fix,
  refused by the pre-lowering check (1.2.13), which still sees the
  builtin's name and argument types, each with a diagnostic naming the
  gap:
  - every GNU buffer operation (`__atomic_load`, `__atomic_store`,
    `__atomic_exchange`, `__atomic_compare_exchange`) that lowers inline,
    whatever its buffers' types: the pinned frontend emits a `buffer =
    true` node, which the sequential rules do not step (`AtomicNodeIn`
    covers the value forms only), until the byte-copy rules and their
    journal are specified (kim-em/lean-c-frontend#154); the AST check
    also refuses the four `buffer = true` node forms, whatever their
    producer;
  - GCC's fetch builtins on a pointer object, whatever the operand
    (#146: the operand becomes `(long)(T *)n`, undefined for a negative
    `n`); the scaled operators (`++`, `--`, `+=`, `-=`) on an `_Atomic`
    pointer lower otherwise and stay;
  - `__sync_val_compare_and_swap` on a pointer object, for the
    provenance of the pointer it returns (#163: on
    success the lowering yields `expected`, not the value read, which a
    dereference can tell apart when the two are different pointers at
    one address);
  - `__atomic_is_lock_free` and `atomic_is_lock_free` whose pointer
    argument is not a null pointer constant or `&` applied to a
    (possibly parenthesised) identifier naming an object of static or
    automatic storage duration (#147: a folded query drops `p++`; 1.2.15
    lists what else it drops), checked on the typed operand before
    folding (1.2.15);
  - the inline GNU `__atomic_test_and_set`, whose result the pinned
    frontend converts to `_Bool` where GCC 11.5 returns the old byte
    zero-extended, so the two differ for an old byte above 1;
  - `__atomic_always_lock_free` whose pointer argument is not a null
    pointer constant (GCC 11.5 gives 0 for `(n, &x)` with a file-scope `_Atomic int x`,
    where the frontend's fold from the pointee type gives 1);
  - an order, size or `weak` argument, or a pointer argument taken as a
    null pointer constant, that the frontend folds as an integer
    constant although its evaluation overflows (`atomic_thread_fence((INT_MAX
    + 1) ? memory_order_release : memory_order_relaxed)`): the pinned
    classifiers (`memOrderArg`, `weakOf`, the lock-free size fold,
    `isNullPointerConstant`) drop `evalIntConst`'s overflow flag, so the
    fold erases an undefined evaluation (6.5p5; no such argument is an
    integer constant expression, 6.6p4), refused before folding when the
    flag is set;
  - a non-constant or side-effecting `weak` argument of
    `__atomic_compare_exchange` or `__atomic_compare_exchange_n`,
    whatever path the call lowers to (#160: outside sizes 1, 2, 4, 8
    and 16 a side effect is dropped, 2.6; at those sizes the pinned
    `weakOf` evaluates the argument, and the refusal is the profile's
    choice), refused before elaboration.

  #152 needs no refusal: the pinned frontend evaluates a non-constant
  order argument (`memOrderOf`, and `unseqRMW` before an inline fetch),
  so `atomic_thread_fence(1 / n ? memory_order_acquire :
  memory_order_relaxed)` with `n == 0` divides by zero before the fence.
- **Scalar `_Atomic` types the sequential rules do not lay out or
  step**: a type `atomicScalarOk` rejects (`VerifiedCCSpec/C/Layout.lean`),
  such as `_Atomic(float _Complex)` or an `_Atomic` enumeration,
  **wherever it appears**, a declaration with no atomic operation
  included (its object still needs a layout), though the frontend emits
  `atomicLoad` for it, until a rule for it exists.
- **Scope of the type-based refusals** (this list, N1 and N2): they
  apply to the unit's objects (definitions and object declarations),
  compound literals, casts, accesses and the functions the unit
  defines, not to typedefs, tag declarations or the parameter types of
  functions the unit only declares, so the prototypes of
  `<stdatomic.h>` (`volatile atomic_flag *` among them, 7.17.8.1p1)
  refuse nothing on their own.

**The narrowing refusals (2026-12-17 ruling).** The concurrent fragment
leaves out these combinations of constructs, which the first
implementation PRs (C4a–c) do not need. Each is one refusal, and no
rule of this note specifies them. `Intake` refuses what it can see,
with a diagnostic naming the refusal. What only an execution shows is
excluded from the C17 corollary by a stated hypothesis (3.1, 6.2), and
the step that reaches it has the failing access's own failure, charged
by 3.3's attribution rule: *less defined than C17,
blocking* the follow-up that lifts the refusal.
- **N1. `volatile` atomics**: every `volatile`-qualified `_Atomic` type
  and `volatile atomic_flag`, wherever it appears in a unit, and every
  atomic operation or `libatomic` call whose pointer operand or buffer
  has a `volatile`-qualified pointee **before conversion to a parameter
  type** (so `(atomic_flag_test_and_set)(&f)` on an ordinary
  `atomic_flag f` is not refused by N1, and is admitted once R13 gives
  `atomic_flag` objects a layout, though the parameter is `volatile
  atomic_flag *`, 7.17.8.1p1). An atomic object defined
  `volatile` only in a foreign component is accessed as a
  non-`volatile` atomic object, with no `Event.vol`.
- **N2. Atomics and unions**: every union type with an `_Atomic` member
  at any depth, and, in a unit with any atomic operation, every union
  type with a `volatile` member at any depth; across units, which no
  per-unit check sees, an atomic operation whose operand or buffer lies
  in a union object with a `volatile` member is an execution-level
  exclusion (these keep out the `*expected` case of
  `AtomicUBSome.volExpected`, #337); and an atomic access to an
  `_Atomic` member of a union object defined only in a foreign
  component, whatever the members' spans, is an execution-level
  exclusion too.
- **"Another thread is live"** in N3 and N7 means another thread
  can still take a step, the thread retained to run exit handlers after
  the last thread's end included (Part B 2.1); 3.2's history reset uses
  the same condition.
- **N3. Mixed-size and overlapping accesses to atomic storage**
  (N3 and N5 constrain object accesses; a lock-free query, which
  accesses no object, 7.17.5.1, is exempt from both): statically, the GNU `__atomic` and `__sync` builtins on an object
  whose type is not `_Atomic`; in an execution, an atomic access whose
  bytes overlap a location with an atomic history at another offset or
  width, and a non-atomic access (a lifetime end excepted, 1.2.10) to a
  byte of a location with an atomic history while another thread is
  live. With no other thread live, such a write resets the history
  (3.2) and ends the location, so a later access of another width starts
  a new one.
- **N4. Reallocated atomic storage**, in an execution: a
  `realloc` that keeps in place a block with a byte in an atomic
  history. (Unmapping is the target's, 5.5, under the rules that hold
  for every page; the source's lifetime end carries no mapping.)
- **N5. Helpers beyond 8 bytes**: every atomic operation on an object
  that is not lock-free, and every named call of a `libatomic` entry point
  for an object that is not both naturally aligned and of 1, 2, 4 or 8
  bytes, at the width the helper accesses (5.2)
  (the generic helpers at other sizes, the 16-byte sized entry points).
  Intake refuses what the types show; an address found misaligned only
  at run time gets the settled misalignment verdict at the call's
  entry, before the helper's buffer accesses (5.2) (`wrong`, 6.3.2.3p5 and p7, 6.5.3.2p4), not this refusal. A call
  through an environment-supplied pointer has the generic foreign-call
  contract, and the shape is an execution premise of it (5.2,
  `docs/TRUST.md`). This subsumes 1.2.13's partial-word and mixed-path refusal.
- **N6. Pointer compare-exchange across a pointee's death**, in an
  execution: a compare-exchange, inline or through a `libatomic` helper
  (the word path, 5.2), whose compared bytes (the saved `*expected`
  operand or buffer, or the atomic object's selected entry) include, at
  the comparison, before the first phase included, a byte of a pointer
  representation whose block's lifetime has ended, a byte saved apart in
  character storage included (6.2.4p2).
- **N7. Inline assembly while another thread is live**, in an
  execution: any step of any thread while an `asm` frame is pending on a
  thread's stack, a frame suspended below a callback included, and
  another thread is live; the step that makes a second thread live
  while such a frame is pending (a `thrd_create` from a callback) is the
  verdict, so no peer runs during an `asm` frame's lifetime. **The
  entry step itself** (`asmEnter`, and the operand-free `asmS0`) taken
  while another thread is live is the verdict, before any memory effect
  or event. With one thread live, an `asm` statement whose write-only
  memory operand overlaps a location with an atomic history is excluded
  too (its entry invalidates the bytes without a history entry), and
  intake refuses an `asm` memory operand of `_Atomic` type.
  The inherited `asmEnter` invalidates write-only memory operands at
  entry and runs `AsmContract.pre` on `Mem.envView`, neither of which
  is right with a peer running; with one thread live the sequential
  rules apply unchanged.
- **N8. The prefill invariant: no live instance can have published its address, or been accessed, before its prefill.** For each initialised automatic aggregate `x` whose address can escape (7.1's drain predicate) or that has an `_Atomic` subobject at any depth (the prefill is unjournalled, so it must meet no atomic history on `x`'s bytes, 3.2; no other `x` can carry one, since N3 refuses the GNU builtins on non-`_Atomic` objects and any other route needs the address), intake checks on the AST, so a direct AST client meets it too: (a) `x`'s block has exactly one `.init x`, a direct statement of that block (not inside a nested statement, so not in a loop); (b) before it in the block, `x` is not named (a syntactic test that counts a compound literal or statement expression as naming it, conservatively; the slice's initialiser checks use the plain occurrence, `Expr.mentionsLocal`, since it refuses both forms anyway) (the frontend evaluates each initialiser value in place, at its own step, since its decision 56, lean-c-frontend#318, so it emits no temporary naming `x` before its `.init`), so nothing can carry the address anywhere before that `.init`; (c) no `goto` after it in its block, at any depth, targets a label at or before it in that block, at any depth, which covers both a second reach of the declaration (6.2.4p6) and a first reach after a jump past it (6.8p3). With (a) to (c), on every admitted path to the prefill the current instance's address has not been published, so no peer can read in 7.1's window, and nothing has accessed its bytes, which are a fresh block's (`Mem.alloc`), so the prefill meets no atomic history (3.2). Static refusals: on main `slice.goto-reinit` already refuses (c)'s jumps, for every aggregate (and `slice.jump-init` the jump past the declaration that a first reach needs). docs/design/C17-PROFILE.md's PR 3 lifts them, with its own re-entry lowering, and from PR C6 on intake refuses (c)'s jumps again for the aggregates N8 covers, so that lift stands, for aggregates, only for those it does not (COMPLETENESS); (a) and (b) are new, hold of every frontend output the slice admits, and bind direct AST clients from PR C6 on, the first PR to accept threads at intake (7.3).

**Known imprecisions (interim).** In these cases the design drops a
`volatile` event, until a named fix: C17 requires it where the access is
through a `volatile`-qualified lvalue (a generic function's parameter,
5.1.2.3p6, 6.7.3p8), while an access through a non-`volatile` lvalue is
undefined in C17 (6.7.3p7). (Since A5-1c, docs/design/ATOMICS.md, the
sequential semantics gives an atomic access through a non-`volatile`
lvalue that hits bytes it marks `volatile` its event; the cases below
reach storage it does not mark, a foreign object's, or a helper call.) None
makes a defined program undefined (decision 72 forbids a spurious
`wrong`): a cast-hidden object cannot be refused at intake, so each is
treated as a non-`volatile` access, **the volatile access is not in the
trace**, and the theorems do not promise it. In each the program does
not go `wrong` and makes no `Event.vol` for that access, and the target
admits the access with no volatile event (5.2). Ruled by the
coordinator, after round 90.

- **An atomic object defined `volatile` only in a foreign component**,
  reached through a `void *` (N1's last sentence covers every such
  access, a foreign `volatile _Atomic int` loaded inline included); for
  example a `volatile atomic_flag` from a
  foreign component (N1 refuses the type in the units), by a direct call
  of the out-of-line `atomic_flag_clear` or `atomic_flag_test_and_set`
  (or their `_explicit` forms): the named contract's atomic store or
  exchange of the flag's byte, with no `Event.vol`. The macro forms on a
  `void *` operand expand to GNU builtins on a non-`_Atomic` operand,
  which N3 refuses; a call through a foreign pointer is an ordinary
  foreign call under the generic contract (2.6), which promises no
  particular effect.

C4c records this in `docs/C-SEMANTICS.md`, *Known imprecisions*.

Tests for this section: deferred to PR C4a.

## 2. Threads in the open semantics

**Foreign code shares no thread-library state with the units** except
through the C11 `<threads.h>` calls the units make, and a unit and
foreign code touching the same such state anyway is `envBad`: one
premise in `docs/TRUST.md` (the 2026-12-17 narrowing ruling), in place
of per-function rules for foreign keys, handler registrations, waiters,
mutexes, once flags and thread handles.

### 2.1 Threads are created by the environment

The C library creates threads. `thrd_create(&t, start, arg)` is
an external call, like any other (on the pinned glibc it runs the
runtime's `pthread_create`, which foreign components may also call;
units reference no `pthread_*` function, 2.2). Its contract (2.2) lets the
environment, during the call, start a new thread whose first action, for a compiled `start`, is a call into the units at `start` with argument `arg`. **A value a library call holds for later delivery** (`thrd_create`'s `arg`, a value `tss_set` stores, a saved thread result) **is kept as the source value**, of its own type (a pointer with its provenance, a thread result an `int`), and delivered as that value; if its pointee dies meanwhile the pointer is indeterminate (6.2.4p2), and its later use takes the ordinary lifetime verdict (R12). On the three delivery paths (a start routine's argument, a TSS destructor's argument, `tss_get`'s result) the retained value is the source parameter or result, not a decoding of the ABI bits, which match the trace's. So:

- a **new environment operation** `EnvOp.spawn (t : TId) (base : Nat)` creates thread
  `t`, whose thread pointer is `base` (2.4), with the environment in control of it and nothing pending. A creation that reserved a place in the thread count (`EnvOp.threadReserve`, 2.2) names the reservation in its `spawn`, which consumes it. `t` is
  fresh: the environment chooses it, as it chooses addresses, and it
  appears in the trace;
- on the new thread, the environment then calls in at the start
  routine's address. This is the existing `Event.callIn fa args ops lo top`,
  now tagged with thread `t`. `CallInTarget` is unchanged: the start
  routine is a function whose address has escaped (it was passed to
  `thrd_create`, or handed to a foreign component). **Every callback is invoked through its API's
  type**: a start routine, TSS destructor, exit handler or once
  initialiser whose definition is not compatible with that type
  (`thrd_start_t`, `int (*)(void *)`, or `void *(*)(void *)` for one a foreign component passed to `pthread_create`; `tss_dtor_t`, `void (*)(void *)`,
  7.26.1p4; `void (*)(void)` for an exit handler or once initialiser)
  makes the invocation undefined (6.3.2.3p8, 6.5.2.2p9), charged to the side that supplied the callback for that invocation: `wrong` when a unit passed one defined in the units (to `thrd_create`, `tss_create`, `atexit`, `at_quick_exit` or `call_once`), `envBad` when a foreign component did (a cast to a foreign API's type); a foreign definition a unit passes goes unchecked, even where its contract gives a type: more defined than C17, as an external call without a contract type is (`docs/C-SEMANTICS.md` c17-46), so it only restricts the compiler; `tss_create`'s null destructor stays allowed;
- **a foreign start routine** (separately compiled, run entirely by the
  environment, 2.2) makes no `callIn` and no `retOut`; its completion is the environment's: the contract lets the environment end the thread after running the destructor phase on it. When the thread ends through a compiled callback's `thrd_exit(r)`, the
  result is visible in the tagged trace, and the join delivers it, as
  7.26.5.6p2 requires. Otherwise **the environment supplies the result at the thread's end**: whenever the environment supplied the termination of a thread a unit may join (one whose start routine is foreign, one whose compiled start routine a foreign call ends, and the initial thread when a foreign call ends it, 7.26.5.5p4; a unit joins no foreign-created thread, 2.2), the thread's saved result (2.2's join) is fixed at its end, before `threadEnd`, to the `int` the foreign contract gives, carried as `EnvOp.threadResult r` among the thread's `threadEnd` operations so that both machines read the same value and a join retrieves it by `TId` (on the target, the low 32 bits of the foreign start routine's `int` return or of the `void *` passed to `pthread_exit`, as the pinned `thrd_join` converts it), and a successful `thrd_join` writes that result to `*res` if `res` is non-null (7.26.5.6p2). Tests: deferred to PR C4c.
- the start routine's return is `Event.retOut v` on `t`. **The start
  invocation is marked**, as the hosted `main` is (2.1): the contract
  records which `callIn` on `t` is the start routine's, and that one's
  `retOut v` is `thrd_exit(v)` for a `thrd_create` start routine (7.26.5.1p3), and the runtime's `pthread_exit(v)` for one that a foreign component passed to `pthread_create`, so it begins phase 1 below
  at once, with `v` as the join result. For a compiled start routine no other `callIn` on `t`, and no labelled top-level step of the environment on `t` (silent scheduling steps excepted), may come first (7.26.5.1p2: the new thread executes `func(arg)`); a foreign start routine (above) may call in to exported or escaped unit functions as ordinary callbacks (`CallInTarget` unchanged), and `threadEnd` comes only after the destructors. A return
  from any other call-in on `t` (a callback) is an ordinary return,
  after which the environment may call in again. **The result's type is the API's**: a `thrd_create` start routine
  returns `int`, which `thrd_join` writes through `int *res`; the result
  of a thread a foreign component created is the environment's, since
  only foreign code joins it (2.2). The C17 destructor-phase rules below
  (no `tss_create` from a destructor, no use of a key created after the
  thread entered its first destructor) bind the units' `tss_*` keys; `pthread_key_*`
  keys are foreign state (the premise of 2). A foreign call of the
  runtime's `pthread_exit` never returns, and **it and the return of a
  foreign-created thread's start routine are `thrd_exit`'s phase 1**
  (below) before `threadEnd`, since the pinned `thrd_exit` calls
  `pthread_exit`. **Cleanup handlers and cancellation are not
  modelled**: `Intake` refuses a unit that references
  `__pthread_register_cancel`, `__pthread_unregister_cancel`,
  `__pthread_unwind_next`, `pthread_cancel`, `pthread_setcancelstate`
  or `pthread_setcanceltype` (an unspecified external function would
  otherwise get `Contract.any`), and the separate-link driver refuses a
  foreign object whose undefined symbols include any of them. **The scan
  also refuses** a foreign object whose undefined symbols include the
  other cleanup-registration entry points (`__gcc_personality_v0` and
  `__pthread_cleanup_routine`, which `-fexceptions` cleanup builds
  reference, and glibc's legacy `_pthread_cleanup_push` family), and
  `Intake` refuses a unit that references them; it does not refuse
  `_Unwind_Resume` (the coordinator's ruling). These refusals are a
  cheap enforcement of a premise, not a model of the runtime: **foreign
  code respects the C11 and POSIX contracts, does not cancel threads or
  register cleanup handlers, and runtime-internal behaviour is a stated
  premise in `docs/TRUST.md`, not modelled** (the 2026-12-17 scope
  ruling), which covers what a scan cannot see, among it C++ runtimes
  and the cleanups `pthread_exit`'s forced unwind runs. A foreign
  component that cancels or unwinds another thread acts outside its
  contract, which the refinement theorem excuses as it does a foreign
  race (2.6). `pthread_exit` first ends the automatic objects of every
  frame on the thread's stack (the early unwind of 1.2 item 21; each of those lifetime ends takes the origin of the code that issued the thread-ending call, by 1.2.10's rule, compiled or foreign), then runs the TSS destructors while the thread-local objects live; a
  return from the start function has already ended the frames. **A
  thread-ending operation that foreign code issues from inside a TSS
  destructor is outside the model**, the environment's (`envBad`); the
  verdict follows the code that issues it, so a compiled callback's
  `thrd_exit` under a foreign call inside a destructor is a `thrd_exit`
  from that destructor and takes the restart of 1.2.30, whatever ended
  the thread. Tests: deferred
  to PR C4c;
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
     destructors on the same stack, where the old frames' slots may be reused. A return from the start function
     has already ended them, as C17 says; for an explicit `thrd_exit`
     C17 does not (7.26.5.5p2–4 runs the destructors before the thread
     terminates, and 6.2.4p6: calling a function does not end the
     caller's block), so ending them early is **a pinned-runtime
     restriction**, 1.2 item 21. Then the contract lets the environment
     call in the TSS destructors on the thread, as ordinary `callIn`s,
     while its **thread-local** objects live. **A destructor that is not
     in the verified units** (registered by a unit, but defined in a
     separately compiled component) is not a `callIn`, since
     `CallInTarget` requires a definition in the units. It runs entirely
     in the environment, as a foreign start routine does (2.1, above):
     the contract performs its effects as environment operations and
     counts its completion in the pass; the destructor itself makes no
     `callIn` or `retOut` and is not `envBad`. Exit handlers that are
     foreign are run the same way. **A call such a foreign callback makes
     into a unit is a `callIn`** (`CallInTarget`), as from any foreign
     code, and the unit's observable events and terminal outcomes
     (`_Exit`, `abort`, an `exit` call) are the run's.
     **Foreign C++ thread-local destructors are outside the profile**, a
     `docs/TRUST.md` premise: the link scan refuses a foreign object
     that references `__cxa_thread_atexit_impl` or
     `__cxa_thread_atexit`, and `Intake` a unit that does, as a cheap
     enforcement; their callbacks are not modelled. A destructor that
     uses a pointer to one of the thread's former locals uses an object
     dead under 1.2.21's early-retirement restriction (6.2.4p2). **The keys are contract
     state**: `tss_create` adds a live key with its destructor, whose
     value is null in every existing and future thread (7.26.6.1p3; a unit's `tss_create` reusing a slot that a foreign deletion freed during a thread's destructor passes, which the pinned glibc can let call the new destructor with the old value, is `envBad`, `docs/TRUST.md`),
     and, on success, writes the key to `*key` (7.26.6.1p6), an ordinary
     write with origin `prog`; on failure C17 sets `*key` to an
     indeterminate value, a write, while the pinned glibc leaves the
     caller's bytes untouched, and the contract follows glibc: **no
     write, a runtime departure** (1.2.32) (an
     unordered read of `*key` races with C17's write but not with
     glibc's). `tss_set` (which may fail, returning `thrd_error`,
     7.26.6.4p4; C17 does not say what the stored value is then, and the
     contract follows the pinned runtime, which leaves it unchanged; the
     pinned glibc fails the first non-null set of a higher-numbered key
     when its allocation fails, and returns `thrd_nomem` rather than
     C17's `thrd_error`, a status departure (1.2.33).
     That failure also leaves `errno` at the failed `calloc`'s `ENOMEM`
     (observed), a write that the contract performs by 2.3's rule, as
     for the failed `atexit` registration) sets the calling thread's value for a live key,
     and `tss_get` reads it; `tss_delete` is refused at intake (2.2's
     round-133 refusal), so every key stays live. **Destructor-phase rules**: each thread
     records when it entered its first destructor; `tss_create` called
     from a destructor is undefined (7.26.6.1p5), and a key passed to
     `tss_get` or `tss_set` **while the calling thread is
     in its destructor passes** must have been returned by a `tss_create`
     that completed before that entry (7.26.6.3p2, 7.26.6.4p2), else undefined. The cutoff ends with the passes:
     a last-thread exit handler on the retained identifier may create a
     key and use it (the pinned runtime accepts this), under the
     exit-handler TSS rule below. **The destructor passes follow the pinned glibc** (decision 43,
     a premise in `docs/TRUST.md`): C17's passes (7.26.5.5p2–3, at most
     `TSS_DTOR_ITERATIONS` of them, 7.26.1p3) as that runtime runs them,
     with its departures 1.2.30 (a destructor's `thrd_exit` restarts or
     truncates the passes) and 1.2.31 (a pass also clears a
     null-destructor key's value). Tests: deferred to PR C4c.
  2. `Event.threadEnd ops` then ends the thread. Its automatic and
     thread-local objects die here (6.2.4p4), the last thread's too;
  3. if it was the last thread, the process is in **exit processing**.
     The count is the runtime's, decremented before `threadEnd`, so a
     thread that decremented it earlier may still be between its
     decrement and its own `threadEnd` when the count reaches zero; it
     stays live, may finish with its `threadEnd` and join release while
     the handlers run, and its TLS lives until then. The ended thread's
     synchronisation state (clock, views, `acqPend`) carries over to the
     handlers and, through `spawn`, to a worker one creates; whether C17 orders the ended thread's evaluations before them is open (7.26.5.5p5's "as if" `exit`; 5.1.2.3p3), so the carry-over is an unwitnessed edge of 3.1's removal test, removed together with the unwitnessed channel edges (happens-before recomputed once, every read's eligible entries and every violating pair with its classification compared, in a handler-created worker too), while its automatic and thread-local objects are retired.
     In exit processing the environment may call in the `atexit`
     handlers (7.22.4.4p3), on the ended thread's identifier with a
     fresh empty stack and no thread-local objects; its TSS state is the
     pinned runtime's after the passes (the same `docs/TRUST.md`
     premise), and no further destructor pass runs
     (7.26.6.1p4). C17 runs these handlers after every thread has
     terminated (7.26.5.5p5), so it gives them no calling thread: an
     execution in which such a handler calls `tss_get` or `tss_set`, or
     accesses a thread-local object of a thread still between its count
     decrement and its `threadEnd`, is outside the C17 corollary (6.2). **A thread a handler
     creates whose end would leave no thread cannot end** (1.2.24): a
     thread's end **first lowers the count**, as its own step apart from
     `threadEnd`, as the pinned `start_thread` does; if that takes the
     count to zero in this exit processing, the thread has no
     `threadEnd` and blocks forever (a `thrd_join` of it never returns)
     and no longer counts. In exit processing entered by an `exit` call
     the calling thread still counts, so such a thread ends as usual.
     **That entry's thread may still end inside a handler**, by
     `thrd_exit`; a later thread end that takes the count to zero is
     then an implicit second `exit` call (7.26.5.5p5), undefined by
     7.22.4.4p2, charged by **the origin of the code that ends that
     thread**: `wrong` when compiled code ends it (a compiled start
     routine's return, or a compiled `thrd_exit`), `envBad` when foreign
     code does, whichever side's start routine the thread runs.
     The thread retained to run these handlers counts as live for N3 and N7
     (1.4's definition), so a second thread a handler creates is
     "another thread" for them.
     **In exit processing entered by the last thread's end, a handler's `thrd_exit` is undefined** (a restriction: the calling thread has already terminated, 7.26.5.5p4–5, so there is none to terminate), charged by the origin of the code that calls `thrd_exit`: `wrong` for compiled code (a compiled handler, or a unit a foreign handler calls in), `envBad` for foreign code; C17 has no thread there to end, so the call is undefined by omission (4p2), and such an execution is outside the C17 corollary (6.2). A handler may end the process by `_Exit(s)` (7.22.4.5p2: no
     further handlers, status `s`), `abort` (abnormal end), or `exit`
     (undefined, 7.22.4.4p2); C4c supplies these terminal contracts.
     **When every handler has returned, the streams are flushed and
     closed** (7.22.4.4p4), by environment steps that other threads'
     steps may interleave with, attempting to write out each stream's
     pending bytes, its output events what the host accepts, and the files that `tmpfile` created are removed (7.22.4.4p4); the runtime's stream walk
     is a premise in `docs/TRUST.md` (the 2026-12-17 scope
     ruling; its callbacks call no unit and return, *stdio at exit*). **Only after that cleanup** does the environment perform
     `Event.exit 0 ops` (an `exit` call or a return from `main` carries
     its own status, 5.2). The handler order is a **live list**
     (7.22.4.4p3): a handler registered while exit processing runs goes
     to the front of the pending list, and the next handler called is
     always the front (with `A` then `B` registered, and `B` registering
     `C`, the order is `B`, `C`, `A`). A handler **counts as called when
     the exiting thread selects it** (removes it from the list under the
     `exitFuncs` key), before its call-in, so a registration that falls
     between the selection and the call-in comes after it: the selection
     stands for the abstract call of 7.22.4.4p3 and 7.22.4.7p3 ("already
     been called") and the call-in begins its body, for both lists, as on
     the pinned runtime. **Registration orders the
     registrar's memory before the handler** (strengthening 1.2.27), as
     the pinned runtime's handler-list lock does: each registration,
     successful or refused, performs `syncAcq` and `syncRel` on an
     `exitFuncs` key, and the exiting thread performs `syncAcq` before
     selecting each handler and `syncRel` before calling it, and both at
     the cutoff step; each of these acquires selects every release on the
     key so far, as a mutex lock does. **Registration closes when the list is found
     empty**: the contract's **cutoff step**, an environment step of the
     exiting thread under that key after the previous handler returns, or
     at the start of exit processing when no handler is pending, finds
     the pending list empty and closes registration for both
     `atexit` and `at_quick_exit` (one flag for both lists, as in the
     pinned `__new_exitfn`); from then on every registration returns
     nonzero and schedules nothing. A registration before it goes to the
     front of its own API's list (`atexit`'s or `at_quick_exit`'s), a pending handler eligible for selection if that list is the active mode's (an `_Exit` before its turn still skips it), **unless it fails for lack of memory**, as the pinned glibc's capacity allows (decision 43, the `docs/TRUST.md` premise; departure 1.2.36):
     it returns nonzero (7.22.4.2p4, 7.22.4.3p4) with nothing queued,
     registration still open, and `errno` set to `ENOMEM` by 2.3's rule.
     A handler that uses a pointer into the ended thread's TLS uses a
     dead object (6.2.4p2), and one that names a thread-local variable
     finds no instance, both undefined: stricter than glibc, a
     restriction recorded in `docs/C-SEMANTICS.md`. A state with no
     thread and no exit processing never arises, so a process whose
     threads have all finished is not stuck. Tests: deferred to PR C4c.
- **`exit` on any thread starts exit processing on that thread, and the
  other threads keep running until the terminal event.** 7.22.4.4p3 runs
  the `atexit` handlers first, then flushes and closes the streams (p4),
  and only then returns control to the host environment (p5); nothing in
  7.22.4.4 stops the other threads before that, and the pinned glibc
  does not. So the exiting thread's `exit` call stays pending while the
  environment calls in the handlers on it, other threads take steps
  meanwhile, and the terminal `Event.exit s ops` (`State.halted`) stops
  every thread at once. A handler that signals a worker through an
  atomic and waits for its acknowledgement then completes, as it does on
  the pinned runtime. **Returning from `main` is still `exit`**
  (5.1.2.2.3: "a return from the initial call to the main function is
  equivalent to calling the exit function with the value returned"). The
  closed wrappers do that conversion today (`C.MainDef`); the open
  machines see only a `retOut`. The call that is converted is **the
  hosted invocation of `main`**, not the first call into the units: a
  foreign `main` can call an exported function, and startup code can
  call a compiled callback before `main` (a thread-ending call on the
  initial thread from such a callback, before the hosted `main` is
  entered, is charged by the origin of the code that issues it, `wrong` for a unit's and `envBad` for foreign code's: C17 runs no code before `main`, 5.1.2.2.1, and the
  pinned runtime has not yet installed the thread's termination context). So the startup contract
  (`__libc_start_main`'s) makes a call-in to the unit symbol `main` on
  the initial thread, that call-in is marked in the thread's state on
  both sides, and the contract answers its `retOut`, and only its, by
  starting exit processing with the returned status. When `main` is
  foreign there is no such call-in and nothing is converted. **Exit
  processing that a foreign `main`'s return starts still sets the
  machine's `exiting` mode.** The startup contract's step that begins
  exit processing for a foreign return is an environment step carrying `EnvOp.exitEnter`. Like the
  converted return, it sets `exiting` to `normal` before it calls in any
  `atexit` handler. So a compiled handler that then calls `exit` makes a
  second call, `wrong` by the repeated-exit check below. **A foreign
  component's own call of `exit` sets the mode too**: its contract's
  step that begins exit processing is an environment step of the calling
  thread, carrying `EnvOp.exitEnter` (C2e) so that both machines see it, and it sets `exiting` to `normal` before it calls in any
  handler, as for a foreign return. No `threadEnd` is emitted for the
  initial thread when exit processing ends the process (its `thrd_exit` or `pthread_exit` ends it like any thread's); and a callback called in by the startup code before
  `main` returns normally, without starting exit processing. **Exit
  processing is tracked at process scope**, whichever way it starts: an
  `exit` call, the return from the hosted `main`, or the end of the last
  thread. **The repeated-exit check is new**:
  `VerifiedCCSpec/C/Env.lean` has no built-in `exit` contract
  (`EnvSpec.contract` defaults to `Contract.any`, and `C/Closed.lean`
  uses whatever contract is supplied), and a trace has no `extCall
  "exit"` for the two implicit entries anyway. So the concurrent machine
  itself, not a contract, enforces it, whatever contract `E` supplies
  for `exit`, and keeps an `exiting` mode at process scope, `normal`
  (set by all three) or `quick` (set by `quick_exit`, a foreign one by `EnvOp.exitEnter`), each entry checking and setting it in one step at its start, and 7.22.4.4p2
  and 7.22.4.7p2 are checked against it: calling `exit` more than once,
  or `quick_exit` more than once, or one of them in addition to the
  other, is undefined behaviour, charged by **who makes the second
  entry**: a call from a compiled unit is the program's (`wrong`), and a
  call by a foreign component on its own account is the environment's
  (`envBad`, so `Safe` is not lost to a foreign contract violation). **A
  valid `quick_exit(s)`** runs the `at_quick_exit` handlers, a live list
  of its own like `exit`'s (7.22.4.7p3: reverse order of registration,
  except that a handler registered during processing runs after those
  already called), runs no `atexit` handler, and then ends the process
  as `_Exit(s)` does (7.22.4.7p2–4); the other threads keep running
  until that terminal event, as for `exit`. **A signal raised during
  `quick_exit` is undefined** (7.22.4.7p2), so an `abort` called while
  that `quick_exit` invocation is executing (from its entry until it
  ends the process, or until any thread-termination unwind discards
  it, a handler's `thrd_exit` or a foreign call that ends the thread; the `quick` mode stays set for the repeated-entry check)
  is charged by its caller's
  origin, as a second entry is: `abort` is one environment step whose
  entry raises `SIGABRT` (7.22.4.1p2), so the check at that step is the
  check at the raise. Tests: deferred to PR C4c.
- **a thread the environment runs on its own** (a foreign worker, or any
  thread with nothing pending, between call-ins) can act on shared
  memory without a pending call. The sequential `envStep` needs a
  pending external call (`C/Step.lean`). The concurrent machine adds
  **`envTop`**: on a thread whose environment is in control with nothing
  pending, the environment performs `Event.envStep ops`, as `E.topLevel`
  allows (2.5), with the operations of 2.6, releases and acquires
  included. Threads interleave between such steps. So a foreign worker
  can publish a release, let a compiled worker observe it and respond,
  and read the response, all before its next call-in or its `threadEnd`.
  **The environment may also run such a thread silently**: `envTop` has
  a silent form, a step with no event that needs no permission from the
  contract, as the sequential `Step.envIdle` does for a pending call
  (computing for a while is never a contract violation), and `Tso.lts`,
  which does not take `E`, has the same unguarded rule, so a foreign
  worker that loops forever (`for (;;) {}`) with nothing pending is a
  silent divergence, not a trace with invented `envStep` events. The
  target has the same rule (5.2), so the run in which `main` starts such
  a worker and calls `thrd_exit` is a silent divergence on both sides.
  That keeps the separately linked foreign components of PLAN.md's
  *Separate compilation* in scope with their own threads. Tests:
  deferred to PR C4c.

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
  with a **successful** `mtx_trylock` (7.26.4.5p2). Its busy and error
  results perform no `syncAcq`;
- each deallocation synchronizes with the next allocation of the same
  region, in a total order of the calls that allocate or deallocate it
  (7.22.3p2).

The library makes these edges with memory of its own, which is no object
of the program (7.1.4p5: implementations "may share their own internal
objects between threads if the objects are not visible to users and are
protected against data races"). So the model gives the environment
**synchronisation channels**: two new operations, `EnvOp.syncRel (k :
Key)` and `EnvOp.syncAcq (k : Key) (R : Finset RelId)`. `syncRel k` adds
a release to channel `k`, with a fresh identity and the acting thread's
snapshot (its clock and views, 3.5). `syncAcq k R` joins the snapshots
of the releases `R` on `k` into the acting thread. `R` is closed under
each thread's earlier releases on `k`: acquiring one of a thread's
releases acquires all its earlier ones. The contract says which releases
an acquire must include: a mutex lock all the releases so far, a join
the joined thread's end. An acquire that leaves out a release the
contract requires is the environment's violation. Leaving releases out
models a library acquire that has not yet seen a release; a `call_once` that finds the flag
complete is not such a case, and acquires the effective call's release
(7.26.2.1p2, below).

**Channels are not barriers.** Neither operation drains a store buffer
on the target (5.2). A library operation whose barrier the proof needs
(a `libatomic` path, 5.2) says so in its contract, with an explicit
**`EnvOp.drain`** in its operation list; the synchronisation-object
calls have none (below). `drain` has no effect in the source, where it
is not a fence: an unrelated mutex lock is not a release or acquire
fence, and C17 gives it no edge (7.17.4p2–3). On the target it drains
the acting thread's buffer. Using `afence seq_cst` instead would invent
happens-before: a thread that writes a plain payload, locks a private
mutex and relaxed-stores a flag would publish the payload to a thread
that acquire-loads the flag, which C17 does not do.
**Synchronisation-object calls carry no `drain`** (D14). On the target a
missing barrier only adds behaviours: the buffer may drain at any time
anyway, so a model without a drain allows everything the hardware does
on any glibc path, with or without a locked instruction. A drain on a
path the hardware takes without one would forbid real executions:
`call_once` on a completed flag is a plain load, and two threads that
each make a relaxed store, call `call_once` on a completed flag, and
then load the other's variable can both read zero on x86-TSO. The source
needs no barrier from these calls either: they give release/acquire
edges through the channels, and C17 gives them no `seq_cst` effect
(7.17.4p2–3). So the model allows that outcome, and the TSO tests
include this case (8). The drains the proof needs are the `libatomic`
paths' (5.2), `spawn`'s and the thread end's. One premise stays: **lock
elision is disabled** (the glibc tunable `glibc.elision.enable` unset,
the default), since a transactional critical section is outside the TSO
model; it is recorded in `docs/TRUST.md` with the pinned glibc, and the
hardware harness checks it at startup.

**Keys.** A `Key` is one of:
- `thread t`, for a thread's **end**: `threadEnd` releases on it and a
  join selects that release. The start is a separate mechanism:
  `spawn` copies the creator's snapshot into the child directly (2.2),
  and puts no release on `thread t`, so a join of a child that has
  started and not ended has nothing to select;
- `obj g`, for one initialisation of a synchronisation object (a mutex,
  a once-flag, a condition variable). The generation `g` is fresh at each initialisation: a successful `mtx_init` for a mutex, a successful `cnd_init` for a condition variable (a mutex or condition variable has no generation before its init call, so a call on a zero-initialised static `mtx_t` is `wrong`), and the first `call_once` on a flag initialised with `ONCE_FLAG_INIT` (7.26.2.1p2); and `mtx_destroy` and `cnd_destroy` retire it. **An initialisation checks no representation**: `mtx_init` and `cnd_init` write one and start the generation, whatever the bytes held (storage after a destroy included), and the first `call_once` on a flag accepts `ONCE_FLAG_INIT`'s startup bytes before it claims the flag. After a retirement,
  a later call on the object before it is initialised again is `wrong`
  (an invalid argument, 7.1.4p1). The contract keeps
  the current generation at each address **tied to the block that holds
  it**: when the block's lifetime ends the entry is invalidated, so a new
  object at the same address starts a new generation and inherits no
  completion or release; a mutex destroyed and initialised again in
  place has a new key too. **The generation is looked up by the resolved live
  block** (a checked operation on the call's pointer, as the pointer
  check below is), since block exits can be silent and bytes cannot tell
  two lifetimes apart. **A `once_flag` has one
  generation**: every flag a unit passes to `call_once` is a
  static-storage object initialised with `ONCE_FLAG_INIT` that the unit
  uses only as `call_once`'s `&f` (2.2's refusals), so its
  claim and completion are the contract's state alone, and the
  contract's claimed and completed representations differ from
  `ONCE_FLAG_INIT`'s bytes (an obligation on the environment, which the
  pinned glibc meets). The one reset is the runtime's (1.2.29): an
  initialiser that ends its thread makes the runtime restore the initial
  bytes, and its waiters retry in the same generation.
  **A program write ends a generation**: 2.2's by-value refusal keeps
  every by-value copy of an `mtx_t` or `cnd_t` out of the units, and a program
  write into a live one's bytes that intake cannot see (`memcpy`, a
  character access) retires its generation, as `mtx_destroy` does; the
  next call on it before an initialisation, and any later phase of a
  pending call on it (a blocked lock, a wait's wake-up or relock: after such a write a
  pending call keeps the generation it entered with, and a
  reinitialisation in between gives it no other; after an ordinary
  `mtx_destroy` and `mtx_init`, a wait's relock uses the current
  generation, 7.26.3.6p2, and after a `mtx_destroy` with no `mtx_init` since it is `wrong` too: the destroy released the mutex, 7.26.4.1p2, though the pinned glibc's busy destroy leaves it usable; #414), is `wrong`, as for a
  zero-initialised one (7.1.4p1: C17 does not say whether the
  overwritten object still represents one); what the pinned glibc then
  does is a permitted target behaviour (decision 43, `docs/TRUST.md`).
  Only a write into a live object retires it: reading or copying its
  bytes out, and writing into a destroyed or never-initialised one
  before `mtx_init` or `cnd_init`, are unaffected; a byte copy creates
  no mutex or condition variable (only `mtx_init` and `cnd_init` create
  one, 7.26.4.2p2, 7.26.3.3p2), so a call on a `memcpy` destination, or
  on the new object of a `realloc`, moved or in place (7.22.3.5p2),
  before an initialisation is `wrong` as for a zero-initialised one,
  although C17 does not say whether copied bytes still identify the
  original either (7.26.1p4). *Less defined than
  C17 (7.1.4p1): blocking* #414 (`docs/C-SEMANTICS.md`'s less-defined
  table).

**Pointer arguments are checked at the call**: every pointer argument
that the function's description requires to be valid (7.1.4p1) is
checked at call entry **by the machine, not by `Contract.pre`** (so
`PreLocal`, 4.1, holds): the check reads the machine's allocation
state, performs no memory access and records no race unless the path
taken accesses the object (a check, the external ABI conversion's included, that fails on a block ended unordered with the call is 3.3's lifetime-only record, and the ledger's rule below is that rule); the allocator ledger's validity checks
(`free`, `realloc`) are placed the same way. It applies whether or not
the path taken accesses the argument (a null
`thr` passed to `thrd_create` on its early-failure path), per argument, except where a null is allowed
(`thrd_join`'s `res`, `tss_create`'s destructor, `free`'s and
`realloc`'s pointer) and for
arguments the library does not dereference (`thrd_create`'s `arg`,
passed to the start routine, and `tss_set`'s value), which any value
passes. **A later access through a checked pointer keeps the call's block and
offset** (`thrd_create`'s handle write, `thrd_join`'s `*res` store after
its wait, a condition wait's relock): it is an access of that block,
journalled with its lifetime record under 3.3's attribution rule, so a block
that died during the wait gives the lifetime verdict and never binds to
a new object at the same address (6.2.4p2, 7.1.4p1).

**`thrd_yield`** (7.26.5.8p2) is a scheduling opportunity only: its
contract accesses no program memory, has no channel operation, and
returns; the interleaving already allows any other thread to run.

**Synchronisation objects are opaque and readable** (D14, a coordinator
ruling). For a live `mtx_t`, `cnd_t` or `once_flag`:
  1. **every library call on the object** (`mtx_init`, `mtx_lock`,
     `mtx_trylock`, `mtx_unlock`, `mtx_destroy`,
     `cnd_init`, `cnd_wait`, `cnd_signal`,
     `cnd_broadcast`, `cnd_destroy`, `call_once`) makes one
     **synchronisation-object access** `EnvOp.objAcc a n k` over the
     object's whole size `n` (7.1.4p5 lets the call access the object it
     is passed, and C17 does not fix which of its bytes the library
     modifies, so a conflict with any byte is C17's reading), on each
     object it acts on, in each of its steps (`cnd_wait` acts on the condition variable and the mutex, in
     two steps, below). Its kind `k` is a read where the call
     changes nothing (`call_once` on a completed flag, and `cnd_signal`
     or `cnd_broadcast` with no waiter, which 7.26.3.4p2 and 7.26.3.1p2
     make do nothing), and otherwise
     an update that writes bytes the environment chooses (the library's
     representation). **Initialisation is the exception**: `mtx_init`
     and `cnd_init` write the whole object with an ordinary, non-atomic
     write (origin `prog`), as an assignment would, so an unordered
     first use races with it. Every other call's access is atomic for race detection, 7.26.4p1 ("For
     purposes of determining the existence of a data race, lock and
     unlock operations behave as atomic operations"), and for
     `call_once`, whose concurrent calls on one flag must not race
     (7.26.2.1p2). Updates make the object's own **representation
     history**, not an atomic location of 3.2: N3 does not apply to it,
     no fence or release-sequence rule reads it, and a program's
     ordinary write of a mutex's or condition variable's bytes appends to
     it as an ordinary access. It implies no ordering, which is the channels', and no barrier
     (above). On the target, an update goes through the thread's
     buffer;
  2. **a program read of the object's bytes** (through `unsigned
     char`) is defined and is an ordinary read: it returns the bytes of
     a write visible to it (5.1.2.4p20), the environment's update (an
     unspecified value) or the program's own write, or, while a call on
     the `mtx_t` or `cnd_t` is pending (on any generation, `mtx_init`,
     `cnd_init` and the destroys included), any bytes on
     both machines (its representation is unspecified, and the pinned
     glibc writes it where the model's updates do not: a blocked lock's
     exchange, a wait's relock, a woken waiter's reference cleanup; the
     target premise tracks no representation; an execution with such a
     read is outside the C17 corollary, 6.2, and covered by the
     refinement theorem only), not undefined behaviour. A plain
     read concurrent with a library call that updates the object
     races, since the call writes the whole object; one concurrent with
     a read-only call does not, since
     neither writes (5.1.2.4p4). That is 7.1.4's reading: the library
     accesses the object through its argument, and its representation
     is unspecified;
  3. **a program write to the bytes of a live object** (through a
     character type or `memcpy`, since 2.2 refuses every by-value use) is
     an ordinary write that races with an unordered library access of the
     object, and retires a mutex's or condition variable's generation
     (above), so its ownership and waiters go with it; the contracts check
     no representation. **While a call on the object is pending** (a
     woken waiter until its `cnd_wait` returns, unless a `cnd_destroy`
     of it has completed since, 7.26.3.2p2), such a write, or the end of
     the storage's lifetime (`free`, `realloc`, scope exit), is `wrong`
     (7.1.4p1: C17 does not say a call may outlive its object; *less
     defined than C17: blocking* #414). Tests: deferred to PR C4c;
  4. **initialisation by the program**: a static `once_flag`'s
     `ONCE_FLAG_INIT` is part of the startup image, and its first
     `call_once` starts its generation. So a mutex initialised by
     `mtx_init` and published with a relaxed store races with another
     thread's first lock, and does not with a release/acquire hand-off. A read of a mutex's bytes
     after `mtx_lock` on one thread, which sees the lock's update; an unordered read of the bytes during another thread's lock,
     which races. `cnd_destroy`'s
     precondition is 7.26.3.2p2's (no thread is still blocked on the
     condition variable), not that every wait call has returned: a woken
     waiter's use of it ends at its wake-up (below), so a destroy after
     a broadcast by a thread that still holds the mutex is defined and
     returns. A glibc path's own spans, contended writes and bookkeeping
     are not modelled: the whole-object access covers them, and the
     coordinator's ruling D14 settles findings about them. Tests:
     deferred to PR C4c;
- `exitFuncs`, one per process, for the exit-handler list (2.1). It
  is a constructor of its own in C2e's `Key`, so it cannot coincide
  with another key;
- `byte a g`, for the allocator, by address and **deallocation
  generation** (below). Ordering across lifetimes is the allocator's
  purpose (7.22.3p2), so these keys survive the objects. Each
  deallocation of byte `a` releases a fresh generation `g`, and an
  allocation acquires the keys of the byte's deallocations not yet
  consumed by an allocation, if any, only, so
  every allocator key has exactly one release, and an acquire takes
  only what 7.22.3p2 gives: the deallocations since the byte's last
  allocation, not older ones (more than one after an in-place
  `realloc`, which is not the next allocation after itself),
  which need not happen before it (a region freed by A, allocated by B,
  passed to C with relaxed atomics only and freed by C, orders C's free
  before D's allocation but not A's).

The contracts use them like this (a call through a pointer to one of
these functions has its contract, as a direct call does, 7.1.4p1;
dispatch: PR C4c):
- `thrd_create`'s **completion** synchronizes with the start of the new
  thread (7.26.5.1p2). The completion is not the caller-visible return:
  the contract performs it in `envStep`s while the call is pending, the
  write of the identifier through `thr`, the thread-count reservation
  (below) and `spawn t` as separate steps, in that order, with other
  threads free to step between them. Intake refuses a reference to glibc's `__libc_single_threaded` (`<sys/single_threaded.h>`, a GNU extension C17 does not define), whose byte the pinned `pthread_create` clears before allocating the stack, even when the call then fails early: no contract models that write (a foreign component that hands a unit a pointer to the byte is `envBad`, `docs/TRUST.md`). **Failures differ by when they
  happen**: an early failure (no stack) leaves `*thr` untouched, returns
  `thrd_error` (the pinned runtime's status, departure 1.2.34)
  and leaves the pinned runtime's `errno` (`ENOMEM`, or `EAGAIN` when the stack cannot be locked under `mlockall`), written by 2.3's rule; a late failure
  (the clone fails) has made the ordinary write to `*thr`, origin
  `prog`, and spawns nothing; C17 says nothing of `*thr` on failure and
  lets the call access it (7.1.4p5), so the corollary keeps this write. **A creation counts in the thread count
  while it is pending**, from its reservation after the handle write
  until the spawn consumes it or a late failure cancels it, so an end in
  that window sees the higher count (2.1's exit-time rule). Two
  environment operations carry this, shared by both machines (C2e):
  `EnvOp.threadReserve r` raises the count and opens `r`; a `spawn` that
  names `r` consumes it, and `EnvOp.threadCancel r` closes it and lowers
  the count. A foreign wrapper's `pthread_create` makes the same
  operations, each its own step; a spawn with no reservation (a foreign
  factory's) raises the count itself.
- **The model's `TId` and the C handle are different things.** `spawn`
  takes a fresh `TId` every time, so no clock record or `thread t`
  release of an old thread is inherited. The contract chooses the
  handle written to `*thr`, and may reuse it once its thread has ended
  and been joined (7.26.5.1p2; units cannot detach, 2.2's refusals). Its history maps each live
  handle to its `TId`, **seeded at startup with the initial thread's
  handle** (so `thrd_current()` resolves before any creation,
  7.26.5.2p2); `thrd_join` and
  `thrd_current` resolve through it, and `thrd_equal` compares the two
  handle values (as the pinned runtime does), which for valid handles
  is the map's identity; a unit's `thrd_create` enters the handle and its `TId` at its `spawn`, so a late failure, which spawns nothing, enters nothing. **A `thrd_join` of a handle the map does not hold** (one that never identified a thread, as a zero-initialised `thrd_t`, or one whose thread a join has consumed and returned; while that join is pending, the restriction below applies instead) is `wrong` (7.26.5.6p2, 7.1.4p1); `thrd_equal` compares the raw values for any operands, defined where 7.1.4p1 allows undefined, which refinement permits. A thread a foreign component created enters the map at a unit's first `thrd_current` on it; a unit's `thrd_join` of such a thread, and a foreign join or detach of a thread a unit created, is `envBad` by the foreign-state premise (2), which comes before both join rules: foreign code hands a unit no foreign-created thread's handle other than through `thrd_current` (`docs/TRUST.md`), so the unheld-handle rule meets one only after its thread's `threadEnd` has retired the entry, and the history keeps such a retired handle's foreign mark until a unit's `thrd_create` or `thrd_current` maps the handle afresh, so a unit's `thrd_join` of it before then is `envBad` too (POSIX.1-2017 2.9.2 keeps a joinable thread's ID valid until it is joined), and a unit's join of a mapped foreign-created thread is `envBad` even when it is the caller's own, before the self-join check. **A `thrd_join` of a thread that another join is
  already waiting on is a stated restriction** (waiting: entered and
  not yet returned, ready or not; a join consumes the handle and
  captures the result at its completing step, its `syncAcq`, before its
  `*res` store and return, so a handle reused in between resolves to
  the new thread while the old join still delivers the old result, and of two joins of an ended thread the second to
  enter is this case until the first returns, and the unheld-handle case above only after that unless the handle now names a new thread): C17 forbids only a join
  after a completed join (7.26.5.6p2), and the
  pinned runtime's outcome is not one the contract fixes, so the call goes
  `wrong`, less defined than C17, and an execution that reaches it is
  outside the C17 corollary (6.2). **The self-join check comes first**:
  a `thrd_join` of the calling thread's own handle fails as a self-join
  does (below), whether or not another join is waiting on it (a pending
  join is no completed one, 7.26.5.6p2, and the pinned runtime checks
  self-join first). An entry
  retires, and its handle may be reused, only when its thread has ended
  **and** been joined; an entry that a unit's `thrd_current` made for a
  foreign-created thread, which no unit may join, retires at that
  thread's `threadEnd` instead, so a later foreign thread that the
  runtime gives the same handle enters the map afresh, with its own
  `TId`. **The last thread's entry outlives
  its `threadEnd` until `Event.exit`**: its `atexit` handlers run on it
  (2.1), so `thrd_current()` in a handler resolves to it, but its
  `threadEnd` release is not offered to joins during that exit
  processing (1.2.25), so a join of it by another thread blocks; a join by the thread itself is checked first and fails as a self-join does (below).
- **`spawn t` gives the new thread the creating thread's snapshot at
  that point as its initial clock and views**, so everything that
  happens before the completion happens before the child's first
  action, a `callIn` or foreign work by `envTop` (2.1). On the target,
  `spawn` drains the creating thread's buffer first (5.2), a premise
  about thread creation recorded in `docs/TRUST.md`. The child's first
  `callIn` may come before or after the parent's `extRet`, which has no
  memory operations. A thread handle passed by value is a handle, not an access to the caller's storage. **`thrd_create` uses the process-wide default thread attributes, glibc's initial ones** (the separate-link scan refuses a foreign object that references `pthread_setattr_default_np`; a `dlsym` call is a `docs/TRUST.md` premise). Tests: deferred to PR C4c.
- `threadEnd` performs `syncRel` on `thread t`, and `thrd_join` performs
  `syncAcq` on it, including that release, before a successful return.
  **A failed join** (`thrd_error`, as for a self-join, 7.26.5.6p3; two threads that join each other may both block, since C17 requires no cycle detection) acquires nothing
  and does not wait for the thread; the pinned C wrapper still stores
  through a non-null `res` before it checks the status (`thrd_join` at
  `0x9408d`), so that path has an ordinary write to `*res` with origin
  `prog` and an unspecified value, which the corollary keeps, as it does
  `thrd_create`'s late-failure write. A successful join with a non-null
  `res` then writes the joined thread's result code to `*res`
  (7.26.5.6p2), an ordinary write with origin `prog`, after the acquire;
  with `res` null it writes nothing. The saved result is the latest
  termination request's value (the start routine's return or `thrd_exit`; a nested one from a
  destructor replaces it, 1.2.30); it is distinct from the join's own status. Tests: deferred to PR C4c.
- `mtx_unlock` and `mtx_lock` use the mutex's current `obj` key, the lock acquiring every release so far. **An unlock makes its `objAcc` update before its `syncRel`**, and so does a condition wait's first step, so a locker that acquires the release is ordered after the update (7.26.4.3p2). **A successful lock, and a wait's
  relock, makes its race-checked `objAcc` after its `syncAcq`**, so an
  initialisation that reaches the locker only through an earlier unlock
  (7.26.4.3p2) is ordered before the access; a waiting attempt's
  internal reads are retries with no race check. **A `mtx_trylock` that
  returns `thrd_busy` is a completed call**: a race-checked whole-object
  read of the mutex (held, or free on a spurious failure, below), with
  no acquire and no drain. The generation
  records the mutex's **type** from `mtx_init`; any other `type` value
  is `wrong` (7.26.4.2p2, 4p2), although the pinned glibc accepts it.
  `mtx_destroy` while a
  thread is blocked on the mutex is undefined (7.26.4.1p2). **Ownership is
  contract state** of the generation: its owner (a `TId`, or none); no
  mutex is recursive (2.2's refusals). A lock succeeds only when the
  mutex has no owner; otherwise it blocks, and `mtx_trylock` returns
  `thrd_busy`. An unlock by a non-owner is undefined (7.26.4.6p2), and
  an unlock clears the owner. A mutex relocked by its owner with
  `mtx_lock` is undefined (7.26.4.3p2); `mtx_trylock` by its owner
  returns `thrd_busy` without acquiring (7.26.4.5p2–3). `mtx_trylock`
  may also return `thrd_busy` **spuriously** on a free mutex
  (7.26.4.5p3), with no acquire and no change of owner.
  The unlock and relock of a condition wait are such transitions, so a
  wait on a mutex the caller does not own is undefined (7.26.3.6p2).
  Once-initialisation (`call_once`, 7.26.2.1p2) uses the flag's `obj`
  key. **One call claims the flag**: a call that finds the generation
  unclaimed claims it in one indivisible contract step (an `objAcc`
  update, with no drain), before its `callIn` of the function, and is
  the effective call; every other call, whatever bytes it reads, sees
  the claim or the completion. **The effective call completes** when its function returns: an `objAcc` update marks the generation complete and a `syncRel` on the flag's key publishes it, after which waiters may proceed and acquire it. **A call that finds the flag set acquires the completion first**:
  `syncAcq` on the flag's key, then the race-checked `objAcc` read, with
  no drain (the flag's `ONCE_FLAG_INIT` is startup memory, with no
  writer to race with, 3.2). A call
  that arrives **while the effective call is running** makes an
  unchecked read that finds the generation claimed, waits, then
  `syncAcq` on the flag's key and its race-checked `objAcc`. **An
  initialiser that ends its thread** (by `thrd_exit`, or by a foreign
  call that ends the thread) does not complete
  the flag, which is reset and can be initialised again: a **runtime
  departure** (1.2.29), recorded in `docs/C-SEMANTICS.md` (`c17-125`).
  Following the pinned glibc, that termination makes an `objAcc` update of
  the flag, with no `syncRel` on its key, during phase 1 of 2.1, before
  the TSS destructors and before the retirement of every automatic
  block of the frames that enclose the `call_once`; a waiter retries
  from the start, possibly as the effective caller, with no completion
  acquire. **Nested effective calls reset innermost first**, while the
  outer initialiser's frame is still live.
  Tests: deferred to PR C4c.
- **`cnd_broadcast` wakes every waiter still registered when it takes effect**
  (7.26.3.1p2: it "unblocks all of the threads that are blocked on the
  condition variable"): the contract's history marks every waiter registered at that point woken. Tests: deferred to PR C4c.
- **condition variables do not synchronise by themselves.** C17 gives
  `cnd_signal` and `cnd_broadcast` no synchronizes-with edge; `cnd_wait`
  unlocks the mutex, blocks until woken (or "unblocked due to an
  unspecified reason"), and relocks the mutex before it returns
  (7.26.3.6p2). The unlock and entry into the wait are one atomic action
  (7.26.3.6p2), so `cnd_wait` has two steps. The first is one `envStep`:
  the waiter's whole-object `objAcc` of the condition variable,
  **then** the mutex's `syncRel`, and the waiter's registration in the contract's history. **A woken
  waiter's use of the condition variable ends at its wake-up**: the
  waking call (`cnd_signal`, `cnd_broadcast`, or the environment for a
  spurious wake-up) removes the registration within its own
  `objAcc` update, and the waiter's later steps access only the mutex.
  **`cnd_destroy` acquires every waiter's accesses** through its `obj g`
  channel: a waiter's initial `objAcc` and an independent wake-up's
  `objAcc` each end with a `syncRel` on that key, and the destroy waits
  for those still due and makes its `objAcc` after the matching
  `syncAcq`, as the pinned glibc's destroy waits for the waiters'
  references (decision 72; not a C17 witness, 6.2). So a thread that
  holds the mutex can destroy and free the condition variable after a
  broadcast (7.26.3.2p2) without a race or a dead-object access. The
  second step, after a wake-up, is the relock: the mutex's `syncAcq`.
  Both steps make `objAcc`
  updates of the mutex. A `cnd_signal` that takes effect while the
  waiter is still registered wakes it or another registered waiter
  (membership is tested at the signal step, as for broadcast,
  7.26.3.4p2), so a signaler that takes the
  mutex just released cannot lose the wake-up; the wake-up is a
  scheduling fact with no channel, and a predicate written without the
  mutex gives the waiter no ordering, so its conflicting unordered accesses race if one is non-atomic, as in C17.
  Tests: deferred to PR C4c;
- **every deallocation releases, every allocation acquires, byte by
  byte.** An allocator can split a freed region and return part of it at
  another base, so the allocator's channels are keyed by byte address.
  `free`, and `realloc` when it deallocates the old object (7.22.3.5p2),
  perform `syncRel` on the channel of every byte of the old region;
  `malloc`, `calloc`, `realloc` and `aligned_alloc`, when they return a
  region, perform `syncAcq` on the channel of every byte of it. **The
  acquire is, for each byte, the releases of that byte's
  deallocations not yet consumed by an allocation, if any** (their
  generations' keys, above; empty when there are none): a reuse that omits an outstanding release, or
  one that acquires an older generation as well, is the environment's
  violation. A `realloc` both releases the old region and acquires the
  new one, in place or not. **`calloc`'s extent is the checked
  product**: on `size_t` overflow it returns null with `errno` = `ENOMEM`, no allocation and no acquire; a zero factor, such as `calloc(SIZE_MAX, 0)`, takes the zero-size path. **The allocation contracts
  check alignment** (7.22.3p1): `malloc`, `calloc` and `realloc` must
  return a multiple of `_Alignof(max_align_t)` (16 on the profile), and
  `aligned_alloc` also a multiple of a power-of-two `alignment`; a
  misaligned result is the environment's violation. **The size need not
  be a multiple of the alignment** (7.22.3.1p2 after DR 460).
  **An unsupported `aligned_alloc` alignment is a runtime departure**
  (1.2.35, 6.2): C17 requires null for it
  (7.22.3.1p2, 6.2.8p4), but the pinned glibc accepts an alignment of zero or
  one that is not a power of two, no greater than `SIZE_MAX / 2 + 1` (one up to 16 is served by `malloc`, whose storage is 16-byte aligned; a larger one is rounded up to the next power of two), and attempts the allocation, and the contract follows glibc
  (on success, a base that is a multiple of 16 and, above 16, of that power; the allocation may still fail with `ENOMEM`). An execution in
  which such a call succeeds is outside the C17 corollary (6.2); one in
  which it fails is covered as a memory-model execution, and its result
  is not certified (3.1).
  **The deallocation arguments are the program's obligation**
  (7.22.3.3p2, 7.22.3.5p3). The contracts check the argument before
  their operation list against the **ledger of live `malloc`-compatible
  allocations**: those the named contracts returned, and those a foreign
  component registers (`EnvOp.mallocBlock b`); which foreign storage a
  unit may deallocate is `docs/TRUST.md`'s foreign-allocation premise.
  Any other argument (static storage, an interior pointer, a dead allocation) is not a live ledger block, and a unit's `free` or `realloc` of it is `wrong`, so the model needs no allocator provenance beyond the ledger; except that an argument whose ledger block ended unordered with the call (no end happens before it) is the call's attempted lifetime end on that block, the ended-block candidate, and takes 3.3's lifetime verdict (`envWrong` against a foreign end on its own account). **The ordering of a wrapped allocation is the underlying call's**: each allocation that a foreign call of `malloc`, `calloc`, `realloc` or `aligned_alloc` makes carries the acquire, and each deallocation a foreign `free` or `realloc` makes the release (none for `free(NULL)` or a failed `realloc`), on the same `byte a g` keys as the named contracts (7.22.3p2), **whether or not the block is a ledger block or is ever exposed** (a foreign routine that allocates and frees a private chunk still hands its bytes on to the next allocation, by a unit or not); this is part of the foreign component's contract obligation, a missing one is `envBad`, and ledger registration still governs only which blocks units may deallocate. A generic
  `EnvOp.alloc` block is not in the ledger unless so registered; a unit's `free` or `realloc` of a live block that a foreign call of `malloc`, `calloc`, `realloc` or `aligned_alloc` returned, which a foreign component lent it without registering (`EnvOp.mallocBlock`), is therefore `wrong` where C17 permits it, a decision-72 blocker (#482).
  `free(NULL)` is a no-op with no release; an argument that is neither
  null nor the base of a live ledger block takes the ledger rule above
  (`wrong`, or 3.3's lifetime verdict for a block ended unordered with
  the call; never `Mem.EnvBadOps.freeBad`); only a valid argument reaches the
  lifetime end and the release. **A successful non-null `free` reads and
  restores `errno`**, the read before its release and the restore after it, as the pinned `__libc_free` does (it restores after `_int_free` or `munmap_chunk`) and 7.5p3
  permits: accesses of the calling thread's own `errno` (7.5p2), sequenced
  within the call, by 2.3's rule (`tlsPriv` before `errno` is shared,
  ordinary accesses after), with origin `prog` like the call's other
  accesses; a race with a compiled peer's unordered access of a published `errno`
  is the program's, and one with a foreign peer's access on its own account takes 3.3's attribution, as with any library call that may set `errno`.
  C17 leaves every `errno` access of an allocator call out of race determination (7.22.3p2: the call behaves as though it accesses only locations reachable through its arguments), these and any a `malloc`, `calloc`, `realloc` or `aligned_alloc` call makes (a failed `mremap`, arena or cache-setup attempt's, `tcache_init`'s, a completed failure's `ENOMEM` included), whether or not the call acquires or reuses storage; the model keeps them, so a race on a published `errno` slot with one is *less defined than C17 (7.22.3p2): blocking* #428 (`docs/C-SEMANTICS.md`'s less-defined table).
  Tests: deferred to PR C4c.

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
  1. `syncAcq` on every byte of the new region on the keys of its
     deallocations **that no allocation since has acquired**: each
     deallocation's release is acquired by the next allocation of the
     byte only, once. So an in-place `realloc` of a block that `malloc`
     returned acquires nothing for the shared bytes, and one of a block
     that an earlier in-place `realloc` returned acquires that call's
     release (step 6, never the current call's own). Tests: deferred to PR C4c.
  2. when the new block moves, `EnvOp.readRep old n`: a
     **representation-preserving read** of
     the `n` = least of the two sizes bytes of the old block, with
     origin `prog`, into the acting thread's **copy register** (registers are numbered; one is used here);
     in place, the `n` retained bytes are instead carried into the new
     block as bookkeeping at step 4, with no access, since the pinned
     glibc leaves them untouched;
  3. the end of the old block's lifetime (1.2.10), as bookkeeping;
  4. the allocation of the new block, at the old address or elsewhere,
     as bookkeeping;
  5. when the new block moves, `EnvOp.writeRep new n`: a
     **representation-preserving write** of
     the copy register into the new block, with origin `prog`;
  6. `syncRel` on every byte of the old region. So in a chain where A
     frees X, B moves Y into X with `realloc`, and C obtains Y from
     `malloc`, C's acquire includes what B acquired from A's free.
     **The bytes are not in the trace**: labels carry only the address
     and length, so `Refines` applies unchanged. The copy register is
     state of each side, holding abstract bytes (`List AByte`, as
     `Red.memcpy` reads them) in the source and concrete bytes on the
     target, where steps 2 and 5 are a byte copy. Race records are kept
     per block (3.2), and a new allocation is a new block, so two
     objects at one address never race with each other; the channel
     supplies the edges 7.22.3p2 gives to *other* memory.

  **`realloc(p, 0)`** for a non-null `p` is implementation-defined
  (7.22.3p1, 7.22.3.5p3); as glibc does, the contract frees `p` and
  returns null: the old block's lifetime end and `syncRel` on every byte
  of it, with no `syncAcq`, `readRep` or `writeRep`, and `free`'s
  `errno` read and write (as `free`'s). `realloc(NULL, n)` is `malloc(n)` for every `n`
  (7.22.3.5p3); `malloc(0)` on glibc returns a unique non-null pointer on the
  allocation path. **A successful zero-size request reserves a block of
  one byte**, for identity and for the allocator's channels, since
  `EnvOps.alloc` requires a positive size. An access through it is then
  defined, where 7.22.3p1 forbids it: a strengthening (1.2 item 19) that
  restricts only the environment, which must back the byte with memory
  it does not hand out elsewhere while the block lives; the C17
  corollary (3.1) excludes such executions. **A zero-size request may
  also fail**, returning null with no block and no acquire; a failed `realloc(p, n)` with `n > 0` leaves the old block, its contents and its ledger entry as they were, with no acquire or release. **A failed
  allocation writes `errno`**: `ENOMEM`, or `EINVAL` when
  `aligned_alloc` rejects an alignment above `SIZE_MAX / 2 + 1` (the
  pinned glibc, observed); the contract distinguishes the two, and every allocation failure path, `calloc` and `aligned_alloc` included, performs the `errno` write by 2.3's rule. These go into `docs/PROFILE.md` (PR C1).
  Tests: deferred to PR C4c.

**`Intake` refuses unit references to `pthread_*`** (the 2026-12-17
pthread ruling): a unit that calls, takes the address of or otherwise
references an identifier beginning with `pthread_` is refused, a
completeness gap (`docs/COMPLETENESS.md`; lifting it is #371). The
pinned glibc's `<threads.h>` names none, so the C11 types and calls are
unaffected. Units reach the thread library only through the C11 calls
of this section; the runtime's `pthread_create` and `pthread_exit`
appear in 2.1 and here only as what those calls and foreign threads
run, with no unit-callable contract.

**The round-124 refusals** (and round 133's). `Intake` refuses a unit that does any of
the following, each a completeness gap (`docs/COMPLETENESS.md`); taking
the address of a refused function is refused with it, and a function is
identified by the symbol its declaration resolves to (an `__asm__` label
naming a refused function or a `pthread_` symbol is refused with it):
- **`mtx_timedlock`**: a unit that calls it or takes its address (the
  round-124 ruling);
- **`cnd_timedwait`**: a unit that calls it or takes its address (the
  round-124 ruling);
- **`thrd_sleep`**: a unit that calls it or takes its address (the
  round-124 ruling);
- **`mtx_recursive`**: an `mtx_init` call whose type argument is not an
  integer constant expression equal to `mtx_plain` or `mtx_timed`, and
  any use of `mtx_init` other than as the callee of a direct call (the
  round-124 ruling), so no mutex is recursive;
- **`thrd_detach`**: a unit that calls it or takes its address (the
  round-124 ruling);
- **`tss_delete`**: a unit that calls it or takes its address (the
  round-133 ruling: on the pinned glibc a deletion and a
  `tss_create` that reuses the slot during another thread's
  destructor pass can run the new destructor on the old value, which
  7.26.6.2 does not allow; a reuse of a slot a foreign `pthread_key_delete` freed that way is `envBad`, `docs/TRUST.md`);
- **`call_once` on any flag but a static one**: a direct `call_once`
  call whose first argument is not the expression `&f` for a
  `once_flag` object `f` with static storage duration whose definition,
  with initialiser `ONCE_FLAG_INIT`, is in the same unit (so an `extern`
  flag another unit defines is refused; a pointer to such an `f` is refused too) and is the definition the link resolves `f` to (a link-time check, 6.2: a weak flag that another unit's or a foreign component's strong definition overrides is refused), or whose
  second argument is not an identifier naming a function whose external
  definition (6.9p5, not an inline one, 6.7.4p7) is in one
  of the linked units (a link-time check, as 1.2.13's is, 6.2; so
  `c ? init_a : init_b` and a function-pointer object are refused,
  though 7.26.2.1 accepts them); any use of
  `call_once` other than as the callee of a direct call; and any use of
  a `once_flag` object other than as that `&f`, `f` being a declared
  object, not a member or element (the round-124 ruling; so a type with
  a `once_flag` subobject is refused too). So a unit uses a flag's
  address only as that argument and never accesses its bytes; a foreign component that exposes or writes a unit's
  flag touches thread-library state, `envBad` (`docs/TRUST.md`'s
  thread-library premise), and a unit's write through such a pointer
  follows from that `envBad`.
- **a by-value use of an `mtx_t` or `cnd_t`** (the round-129 ruling):
  an lvalue conversion of such an object, an assignment to one,
  initialising one from another, and copying any structure, union or
  array member that contains one, by assignment, initialiser, argument
  or return (a standalone array converts to a pointer, 6.3.2.1p3, so
  `use(a)` for `mtx_t a[2]` is accepted). Pointers to them are not
  restricted, so a wrapper such as `void lock(mtx_t *m) { mtx_lock(m); }`
  is accepted; a byte write intake cannot see retires the generation
  (above).

PR C6, which enables the profile with its `Intake` gates, adds one
positive test, one negative test and one mutant for each line, and for each independent predicate of a line its own
negative test and mutant: for `mtx_init` and `call_once`, the argument
check and the indirect use; for `call_once`, also the function argument
and the other use of a flag; for the by-value line, each of its four
forms.

Tests for this section: deferred to PR C4c.

### 2.3 Per-thread TLS instances

6.2.4p4: "There is a distinct object per thread, and use of the declared
name in an expression refers to the object associated with the thread
evaluating the expression", and its value "is initialized when the
thread is started". So:

- each thread has a **TLS instance map** from each thread-local symbol
  of the linked units (and each thread-local symbol of the environment
  that a unit declares) to a block. The startup memory has the instances
  for the initial thread. `EnvOp.spawn t base` allocates fresh blocks
  for `t`, **sharing those of exported symbols, and of environment-defined ones a unit declares,** at once, at their known
  addresses `base + off` (6.2's template), as the initial
  thread's are (a separately compiled component can name an exported
  `_Thread_local` symbol and reach the new thread's instance with no
  pointer from compiled code; the sequential `ThreadStart` helper leaves
  new instances unshared, `VerifiedCCSpec/C/Tls.lean`, and `Mem.EnvOps`
  reaches only shared blocks, so without this a valid foreign access
  would be an environment violation), initialised from the symbol's initialiser, the units'
  or the environment's bytes, as static objects are (`InitMem`). **The
  initialisation is recorded as non-atomic writes of the new thread**,
  with **the spawn's origin**: `prog` for a thread the units create
  (`thrd_create`), `env` for a thread a
  foreign component starts on its own account, at the start of its clock
  (just after the creator's snapshot, 2.2): unlike the initial process
  memory, a new thread's TLS is initialised while other threads run. If
  the new thread publishes a pointer to one of its thread-local objects
  with a relaxed store, another thread that reads the object with no
  happens-before path from the initialisation (no acquire, and no
  creation or other edge) races with it. Tests: deferred to PR C4a.
- **the environment's own thread-local objects** that a call hands to
  the program, which no unit declares: `__errno_location` returns a
  pointer into the acting thread's static TLS (glibc's `errno` is
  `(*__errno_location ())`). A new operation `EnvOp.tlsShare a n`
  registers, on the acting thread, a block of `n` bytes at `a` inside
  that thread's own TLS area, shared with the program. It is the one
  allocation allowed inside a reserved TLS area, and only the owning
  thread's (2.4). **No other foreign thread-local object is
  program-visible**: a foreign component that hands a unit a pointer
  into or just past a thread-local object that no unit declares (a function returning
  `&x` or `&x + 1` for its own `_Thread_local int x`, or either as an integer that the unit, or a contract on its behalf, converts back and uses, `docs/TRUST.md`) is outside the model, the
  environment's (`envBad`), an environment restriction (`errno` excepted,
  by `tlsShare`) (a foreign `.tdata` initialiser's pointer to or just past a foreign private object is instead integer bytes with no provenance at startup and at each `spawn` (the bytes of the relocated in-memory template), as a foreign data pointer's are; a later load rebuilds them from the candidate blocks live and exposed then (`Mem.IntToPtr`), which need not include the original object, and an execution in which a unit's use of one has another outcome than C17 gives the original pointer (such as an access through it, arithmetic on it, a same-object comparison or a library contract's read through it, or, once the block it normalises to has died, an equality or null test, a truth test, a conversion to an integer or passing or returning it; docs/C-SEMANTICS.md, `c17-154`), is outside the C17 guarantee by `docs/TRUST.md`'s premise, 6.2). So intake refuses a reference to any pinned-libc function whose result points into libc's own TLS, `__errno_location` excepted: the `<ctype.h>` macros' table accessors `__ctype_b_loc`, `__ctype_tolower_loc` and `__ctype_toupper_loc` (an `isdigit(c)` macro expansion), `__h_errno_location`, `__res_state` (the `_res` macro) and `inet_ntoa`, and, whatever the arguments, `dlinfo` and `dl_iterate_phdr`, which can hand out such a pointer through an output or callback argument (`RTLD_DI_TLS_DATA`, `dlpi_tls_data`); the function forms (`(isdigit)(c)`) stay admitted where the call resolves, after preprocessing and elaboration, to the external libc function, their table access the library's (the checked unit never enables the header's extern inlines, `docs/DRIVER.md`; one that did, `(tolower)(c)` with `__USE_EXTERN_INLINES`, would reference the accessor and be refused). Intake also refuses a reference to any pinned-libc function whose result can point into storage the pinned glibc frees when the calling thread ends: `strerror`, `strerror_l`, `strsignal` and `dlerror` (a foreign component that hands a unit a pointer to one, or into its thread-owned result, is `envBad`, `docs/TRUST.md`): for an unknown error number, a real-time or unknown signal number or a formatted `dlerror` message the pinned glibc returns such a buffer (POSIX.1-2017 allows this for all four; C17 7.24.6.2p4 does not for `strerror`), so a use after a join would be `wrong`. The block is created with the bytes the slot holds at
  that point as the acting thread sees them, its own still-buffered
  writes included (sharing needs no drain), so a value the library wrote
  there before (an `ERANGE` from an earlier `strtol`) is what the
  program reads first. It lives until the thread ends, and a later call
  returns the same block; at the last thread's end its bytes return to
  the private slot, written by `tlsPriv` (5.2). **Once the slot is shared, a library call made
  on the program's behalf writes it with origin `prog`**, by the same
  origin rule as before sharing (2.6; a foreign worker's call on its own
  account writes it with origin `env`): `errno` is the program's object
  (7.5p2: a modifiable lvalue with thread storage duration, "set to a
  positive error number by several library functions"), and a call that
  sets it acts on the program's object on the program's behalf, as with
  an argument buffer (2.6). So if thread A publishes `&errno` and thread
  B reads it without synchronisation while A's `strtol` overflows, the
  race is the program's (`wrong`), not the environment's. **Writes made
  before the slot is shared keep their race records**: sharing the
  address supplies no happens-before edge. **The library's accesses to a
  private slot are recorded where they happen**, by an operation of
  their own, `EnvOp.tlsPriv a n rw` (C2e). **The slot has one checked identity on both machines**: the `sizeof(int)` bytes at the thread-pointer-relative offset of glibc's TLS `errno`, which the loaded image fixes; startup and `spawn` seed that span, and `tlsPriv` and `tlsShare` accept only it: a read or write of a private
  slot of the acting thread, **with its bytes** (for a write, the bytes
  written, so `rw` is `.read bs` or `.write bs`, a read carrying the bytes
  it returned, so that a later response that depends on `errno` is constrained by it). **The operation itself fixes the
  payload**: a read's `bs` must equal the slot's current bytes as the
  acting thread sees them (its own buffered stores first, on the
  target), and a write updates them; the contract checks only the rest. So after an overflowing `strtol` a target write of the wrong value has a different label from the source's write of `ERANGE`. The operation is placed in the
  contract's operation list at the point the library makes it, which
  takes no part in race detection while the slot is private but leaves a
  record with the acting thread's clock at that point (contracts cannot
  read clocks, so the record cannot be made afterwards). The position
  matters: a read before a mutex release in the same call path is
  ordered before a peer that acquires the mutex, and the same read after
  the release is not. The slot also has a record **seeded at thread
  start**, its initialisation as a write of the new thread at the start
  of its clock (as for the units' TLS, above). **The initial thread's slot starts at zero** (7.5p3): the source seeds it with zero bytes, and `Tso.MainTls` checks that the target's slot lies inside the TLS area, is aligned for `int` and holds zero at startup (the spawn layout rule of 2.4 checks the same for every thread). Another thread's slot starts indeterminate in C17 (7.5p3); the pinned glibc gives a
  new thread's slot zero, in its freshly zeroed TLS block, so the source
  seeds it with zero too (fixing a choice C17 leaves open), with the
  same seeded record, and the `spawn` check (2.4) requires the child's
  slot to hold zero. `tlsShare` creates the block with the slot's bytes
  and with those records, **each with the origin it was made with**:
  each `tlsPriv` access records its origin (`prog` for a library call
  made on the program's behalf, `env` for a foreign worker's call on its
  own account), and sharing keeps it. So a foreign worker that overflows
  `strtol` in `envTop` and then publishes `&errno` through a compiled
  callback with a relaxed store gives a compiled peer's unordered read
  `envWrong`. So if A overflows `strtol`
  before it first takes `&errno`, and then publishes the pointer with a
  relaxed store, B's read races with the library's write when no
  happens-before path orders them (with a release/acquire hand-off, or
  when A created B afterwards, it does not). The read records matter in the
  other direction: if A's earlier `errno` write is ordered before B by a
  release flag, A's `free` then reads the still-private slot (2.2), and A
  finally publishes `&errno` with a relaxed store, B's write through the
  pointer races with `free`'s read. And a new worker that publishes
  `&errno` at once with a relaxed store, before any library call, races
  with another thread's write through it (the seeded record). Tests:
  deferred to PR C4a.
- a use of a thread-local name resolves through the current thread's
  map (`Linked.resolveIn`, from the TLS PR; section 4.3 says how
  milestone 10 completes it);
- a TLS block's address is not a link-time constant, and it is not among
  the image's pinned symbol addresses (`Main.pins`). On the target it
  lies at a fixed offset from the thread pointer (`%fs` base). **The
  source pins it to the same place.** Each thread's TLS base is part of
  its `spawn` label (`EnvOp.spawn t base`, below), or of `Tso.MainTls`
  for the initial thread. A TLS block of thread `t` is revealed only at
  `base + off`, where `off` is its symbol's offset in the TLS template.
  So an event that carries an address identifies which thread's instance
  of which object was accessed. A trace in which the compiled code reads
  an equally sized, identically initialised TLS object `b` in place of
  `a` cannot be matched by revealing `a` at `b`'s address. Tests:
  deferred to PR C4a.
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
models reach a module's block through `__tls_get_addr`, which also
allocates it on a thread's first use when the module was loaded after
the thread started. Modelling them needs a TLS map that the environment
extends lazily, through that call's contract. That is decision D11. The
environment provides the stack and the TLS area at spawn:
the runtime's `pthread_create` maps them. **Both sides emit the same label,
`EnvOp.spawn t base`**, with the optional reservation `r` that 2.2's rule consumes (none for a foreign spawn that consumed none), since 2.5 and 6.2 compare traces exactly (a return's snapshot excepted, 6.2). Its
`base` is the new thread's thread pointer (`fsBase`): the source chooses
it, and the target's layout must use the same value, which pins the
source's TLS addresses (2.3). The rest of the layout is a **target-only
witness** of the `spawn` transition: the stack region, the initial
`rsp`, and the TLS area, laid out as the psABI's TLS supplement
specifies (variant II: the TLS blocks below the thread pointer). That
witness is chosen by the environment and checked by the spawn rule, not
part of the event. The loader assumption (`Open.LinkLoaded`) still
describes only the initial thread. For later threads, these facts are
**premises of the target's `spawn` step**: the target has a `spawn`
transition only for a layout that satisfies them. They cannot be the
source's `envBad`, since the source event `EnvOp.spawn t base` does not
carry the target's stack and the TLS area's mapping, so a source
contract could not tell a good layout from a bad one. An environment
that lays a thread out otherwise is outside the theorem, as a loader
that breaks `Open.LinkLoaded` is, and `docs/TRUST.md` lists them with
the loader assumption:
- the stack region and the TLS area are mapped and writable, are
  disjoint from each other, and are disjoint from the image's footprint,
  from every live allocation of the environment, and from every other
  live thread's stack and TLS area; **the target thread record keeps
  the checked TLS extent** from `spawn` (or startup) to `threadEnd`, and
  through last-thread exit processing for the last thread, and the later
  allocation and scribble rules use that kept extent. Tests: deferred to PR C5.
- the TLS area holds, at each thread-local symbol's offset from
  `fsBase`, that symbol's initial image (its `.tdata` bytes, or zeros
  for `.tbss`), zero in the private `errno` slot (2.3), which lies inside
  the area and is aligned for `int` (6.2.8p1, 7.5p2), and **each such address `fsBase + offset` satisfies the
  symbol's alignment**: the source reveals a TLS block's address only
  at an aligned position (`C/Mem.lean`, the placement rules), so a
  misaligned instance would give the target an address the source
  cannot have;
- **the stack region and the TLS area lie inside the source's address
  space**: every byte of each is below `Mem.addrBound`, which
  `Mem.ValidAddr` requires of every source block with its bounds and
  alignment (it excludes address zero only; keeping the regions above
  the null page is a separate target layout requirement of the same
  `spawn` premise) (`VerifiedCCSpec/C/Mem.lean`, the placement rules),
  so every address of a thread's automatic or thread-local object that
  the target can reveal is one the source can have. Tests: deferred to
  PR C5.
- the guard page is unmapped (a `PROT_NONE` page counts as unmapped, the pinned glibc's guard
  and arena reservations included, `docs/TRUST.md`), **non-empty** (at least one page, the
  probes' stride, so `guardLo < stackLo`), **lies directly below the stack region** and, like the stack and TLS area, above the null page, and the initial `rsp` lies inside the stack region: for a spawned
  thread the spawn predicate states the `rsp` condition itself, beside
  `Open.LinkLoaded`'s stack layout and mappedness (reused for spawned
  threads); for the initial thread `Open.LinkLoaded` constrains no
  `rsp`, and each `callIn` checks the stack pointer it supplies, so a compiled stack probe past the
  stack's end hits the guard. Tests: deferred to PR C5.
- `rsp` is aligned as the psABI requires at a call;
- **no thread's buffer holds a store to the new stack, guard or TLS
  area.** A thread can free a still-mapped region while its stores to it
  are buffered (5.2), and another thread's `spawn` could otherwise place
  a new thread's TLS there, where the old store would later drain over
  the initialiser. The source sees two fresh blocks with no conflict, so
  nothing would excuse it. On real systems thread areas are new mappings
  or come from the thread library's cache of ended threads' areas,
  reused under a lock after the end has drained (5.2), so the premise
  holds. Tests: deferred to PR C5.

While the thread lives, its stack, its guard page and its TLS area are
**reserved**: the target's allocation and `spawn` steps exist only for
regions that miss them, a premise of the same kind. **The last thread's
regions stay reserved through exit processing** (2.1), until
`Event.exit`, although that thread no longer counts as live: on the
target its `atexit` handlers run on its stack region (the source's fresh
empty stack, 2.1, is a new frame there), and the runtime's own use of
its TLS area continues, so a worker a handler spawns (1.2.24) must miss
them too. **The same regions stay reserved and protected from the environment's scribbling** (outside `Tso.Private`, below, except the scratch-stack and TLS exceptions listed there) until `Event.exit`. The exception is `EnvOp.tlsShare` (2.3), which registers a
block inside the acting thread's own TLS area. Tests: deferred to PR C5.

**The environment may not touch another thread's regions silently.**
`Open.Step` lets the environment scribble on the bytes that `Private`
allows (`Target/X64/Open.lean`), which per thread would let a foreign
call on one thread overwrite or unmap another thread's live stack or TLS
area with no `EnvOp` for the source to match. So the concurrent target's
`Tso.Private` also excludes every live thread's stack (except the free
part below the acting thread's own bound, as now), **and, until
`Event.exit`, the stack of the last thread whose end began exit
processing** (its `atexit` handlers' frames live there) except, while
that retained thread is the acting one, the free part below its
current bound, as for a live thread (a foreign routine a handler calls
uses scratch stack there), its guard page,
which the environment may not map, and the program-visible part of its
TLS area (the units' thread-local instances and the `tlsShare` blocks).
**No environment step may map, unmap or change the protection of any
reserved guard page**, the acting thread's own included, so every
live thread's next stack probe still faults.
**Every live thread's program-visible TLS** (the units'
thread-local instances and the `tlsShare` blocks) **is excluded too, on
every thread, its owner included**, and the retained exit thread's
stays excluded until `Event.exit` (6.2.4p4 gives each thread its own
initialised object, which only source operations change). The rest of
a thread's TLS area belongs to the library and is private to the
environment **acting on that thread**, which may write it silently; no
other thread's environment step may touch the library's part, except a thread-library contract's (2.2) access to the thread's descriptor at and above `fsBase` (the pinned glibc's `struct pthread`: a joiner waits on its thread-id futex), and a foreign POSIX call's on any thread whose ID foreign code holds (`pthread_getschedparam`), or on every thread (the `setuid` family), and the loader's copy of a foreign `dlopen`ed module's initial-exec TLS initialiser into each thread's static TLS (the foreign contract's; never unit-visible TLS, a tracked slot, the self-word, or a foreign join or detach of a thread a unit created, `docs/TRUST.md`), while a
foreign component's own thread-local objects, which no unit declares,
are foreign storage any thread's environment step may access (6.2.4p4);
which bytes are which is the loaded image's static TLS layout (6.2's
loader premise). **The word at `fsBase` is the exception**: TLS address
sequences load the thread pointer from `%fs:0`, so it holds `fsBase` at
startup and from `spawn` on, and no environment step changes it (a
premise, `docs/TRUST.md`).
**Tracked
slots are the exception from the start**: the bytes of a slot the
contracts model, `errno`'s among them, are never `Scribble`-able, even
before any `tlsShare`; every write to them is a contract's checked
operation (`tlsPriv` while private, the shared block's write once
shared, 2.3), so a later foreign call cannot silently overwrite a
recorded value. **On the target, the environment's silent writes go
through the acting thread's buffer**, never directly to `mem`, so a
user store still buffered drains before them. **A `free`'s metadata
writes come before its release** in its operation list, so they drain
before **another** thread that acquires the markers can reuse the chunk;
a reuse by the same thread may find them still buffered, and its own
buffer forwards them (5.2).
**Unallocated heap bytes are the allocator's**, not any one thread's:
an environment step on any thread may write them silently, including
after the user-level `free`, as glibc's housekeeping does. **The reuse
check is target bookkeeping, not a source acquire**: an allocation of
the byte by any thread requires, on the target, that **no other
thread's** buffer holds a store to it **at the hand-off** (the
allocation's first environment step that takes the byte, before any of
its own writes to it, `calloc`'s zeroing among them), and that no other
thread's step writes it between the hand-off and the return; otherwise
the allocation has no target transition, a target premise recorded in
`docs/TRUST.md` as the spawn layout is, so the execution is outside the
theorem from that point, with no source `envBad` to match. The allocating thread's own buffer
is not constrained, since its stores drain in order (the same-thread
reuse of 5.2). On the source the allocation acquires only what 7.22.3p2
gives, the releases of the byte's deallocations not yet consumed
by an allocation, if there are any; a
first allocation acquires nothing (an acquire of a preparing thread's
whole clock would have no C17 witness, 3.1). So a stack probe on any thread still hits an unmapped guard and gives the exhaustion fault. Tests: deferred to PR C5.

**The thread pointer is a boundary invariant.** `Open.Step.extRet` and
`callIn` choose the new `MachineData` freely apart from the registers
they constrain, and `fsBase` is not among them. The concurrent rules add
`d'.fsBase = th.fsBase`: the environment returns to, and calls in on, a
thread with the thread pointer that `spawn` registered for it. A foreign
call that changed it would redirect `%fs`-relative accesses to another
thread's TLS while the source keeps the old map. When the thread ends
they are released, except the last thread's, which stay reserved through
exit processing until `Event.exit` (above). The source's TLS blocks for
the thread correspond to these addresses: the simulation reveals them
there, as `Main.pins` does for static objects. Tests: deferred to PR C5.

Stack exhaustion is witnessed per thread, at that thread's guard page,
and it is the same permitted fault (`Beh.fault`) for the whole process.

### 2.5 Trace events carry the thread, and contracts see it

The concurrent semantics' events are `TEvent := TId × Event`. The `Event` constructors keep their shape, with one addition, `Event.threadEnd ops`; the call events also gain the fields 6.2 uses to select a contract, the recorded site and the direct-call bit, kept in the pending-call state too, which C2e adds with the shared interface (section 9). A return's memory snapshot (main's `retOut`, #493) stays in the event, but the concurrency statements do not compare it until C6's concurrent snapshot relation (6.2). `EnvOp` gains `spawn`, `syncRel`, `syncAcq` and the atomic
operations of 2.6. Calls between our units remain internal and have no
event. Atomic accesses are not events (a unit's `volatile` atomic is refused, N1, and an access to a foreign `volatile` atomic object, whose bytes the source does not mark, makes no `Event.vol`; a helper call is a call event, distinct from the object access it makes; the sequential semantics' hit events, A5-1c, are on marked storage, which N1 and 3.1's premises, which leave out an atomic action whose span is not exactly one C17 atomic object or whose access type the object's effective type does not permit (6.5p6–7), keep out of the concurrent fragment): they are internal steps, just as
ordinary memory accesses are (5.1.2.3p6 lists `volatile` accesses, file
output and interactive devices as the observable behaviour; atomic
accesses are not on that list).

**A concurrent state is final only as a process**: when every thread
has ended and no exit processing is pending (after the last thread's
`threadEnd`, 2.1's actor still runs the `atexit` handlers and emits
`Event.exit`, 7.26.5.5p5, 7.22.4.4p3-5), or after a terminal process
event (`Event.exit`, `_Exit`, an abort); a thread waiting for the environment with nothing pending
(the sequential `.wait _ [] _` final test) is not final while another
thread can step, on either machine. Tests: deferred to PRs C4a (source) and C5 (target).

Tagging the trace is not enough for contracts that depend on the thread:
`thrd_current`, `errno`, the owner of a mutex. Today's
`Contract.allowed` and `EnvSpec.topLevel` take untagged `Event`s. The
concurrent semantics therefore takes a **thread-aware environment
specification**, `C.Conc.EnvSpec`. **A blocked call waits silently**: a
call that cannot proceed (a lock on a held mutex, a join of a running
thread, a condition wait not yet woken, a `call_once` waiting for
completion) takes silent waiting steps on both machines. These are the
unguarded idle rules of 2.1 (`Step.envIdle` for a pending call, and its
`Tso.lts` counterpart; by Part A 5.2 `Tso.lts` takes no `E`, so no target step consults a contract, and 6.2's three statements rely on that), and they consult
neither `contract` nor `diverge`. `diverge` stays an obligation on the
environment, as now: it says which silent runs the documented
environment may take, and it does not gate the machines' steps. So an
execution in which every thread is blocked (two threads each holding one
mutex and locking the other's, while the main thread waits in
`thrd_join`) diverges silently instead of being `.stuck`, and `ConcNoStuckStatement` matches it with the source's divergence. Its `contract`, `allowed`, `diverge`, `pre` and `topLevel` take the trace so far as `List TEvent` and the acting thread `t`, and its `imageArea` is as now. A sequential `C.EnvSpec` lifts to it (`C.EnvSpec.toConc`) **only for a one-thread execution with no concurrent-only operation** (the r144 ruling: there is no projection of a concurrent history): there each event is the sequential one with the thread and concurrency fields dropped, and the lifted contract sees that history; a prefix with an address-only call (6.2), which has no sequential form, is outside the lift, and that call takes the environment's thread-aware contract. The lifted specification forbids `spawn`, labelled `envTop` operations (a silent
`envTop` idle step consults no predicate and stays, 2.1), `threadEnd`
and every concurrent-only operation (`syncRel`, `syncAcq`, the atomic
`EnvOp`s), so an execution that has one leaves the lift's domain, and in every other execution `E`'s contracts are thread-aware: C4c's for the library functions the profile admits (section 9), the environment's own for foreign functions, and only those permit the forbidden operations. **The lift reuses a
sequential contract only where the call needs none of those
operations**: a function whose concurrent contract must perform one
(`free`'s release, `malloc`'s acquire, `__errno_location`'s `tlsShare`, an `errno`-setting call's `tlsPriv`, 2.3)
takes its C4c contract in place of the lifted one, even in a one-thread
run. **A lifted access takes 2.6's
origin**, which a sequential label does not carry: `C.EnvSpec.toConc`
takes as input each lifted memory operation's origin by 2.6's rule
(`prog` for an access through the arguments of a call made on the
program's behalf and for the state
2.6 gives the program in a call made for it, `tmpnam(NULL)`'s buffer,
`strtok`'s saved position, a shared `errno`; `env` for the rest), and
6.2's reuse statement assumes that classification. **Exit entry is never lifted**: an
`exitEnter` (2.1) with nothing pending (a foreign `main`'s return) takes the
concurrent top-level contract of C4c, and one inside a pending call (a
foreign `finish()` that calls `exit`) the concurrent contract of that call, not its lift, beside any lifted function
contracts, and 6.2's reuse statement assumes it. The `asm` selector and
`AsmContract` are not lifted before the assembly-covered form lands
(7.2; until then the statements assume no `asm`, 6.2). That lets the sequential contracts be reused. It does
not make the sequential theorems instances of the concurrent ones: the
concurrent machine has undefined behaviour the sequential one lacks,
even with one thread (6.1). Tests: deferred to PR C4c.

### 2.6 Environment memory operations with orders

`EnvOp.read a v` and `EnvOp.write a v` are byte operations today. They
become **non-atomic** byte accesses of the thread that performs them,
on its clock, and they take part in race detection. Atomic
operations of the environment are new operations, each indivisible on
its whole location:
- `EnvOp.aload a n bs o` and `EnvOp.astore a n bs o`;
- `EnvOp.armw a n old new o`, for exchange, fetch-and-op and a
  successful compare-exchange;
- `EnvOp.afence o`;
- `EnvOp.objAcc a n k`, the synchronisation-object access of 2.2, over
  the whole object, a read or an update;
- **copy-register forms for the `libatomic` helpers**: `EnvOp.aloadR a n
  r o`, `EnvOp.astoreR a n r o` and `EnvOp.armwR a n rOld rNew o (ret :
  Option Addr)`, whose labels carry the address, the length, the
  register numbers, the order and the result buffer, and no bytes;
  `rNew` comes from the register. For a fetch-and-op helper the label
  also carries the operation, `rNew` holds its operand, and the value
  installed is the operation on the chosen old entry and that operand
  (7.17.7.5p3); the return is the old value, or the installed one for
  the GNU `__atomic_op_fetch` forms. With `ret = some r` the RMW writes
  the old value to `*r` (an ordinary write, origin `prog`) **inside the
  operation, after its release snapshot** (5.2). The
  call is one step (the `docs/TRUST.md` premise of the 2026-12-17 scope
  ruling: each `libatomic` helper call is one atomic step for
  C-observable effects, and an `_Exit` inside a helper is outside the
  model); the order of its accesses still decides which clock each is
  checked with: the locked instruction reads and installs, and the
  `*ret` copy follows, outside its release snapshot. The atomic part of
  a helper reads into or writes from a copy register, as its buffer
  accesses do (`readRep`, `writeRep`), so the label exposes nothing and
  a pointer stored through the helper keeps its fragments; a sized
  helper's integer return is the register's bytes decoded as an integer
  load decodes them, exposing a pointee as that does, and `extRet`
  consumes that result (deferred to PR C4c). The
  byte-valued `aload`, `astore` and `armw` remain for foreign code,
  which observes the representation. **Every foreign operation that
  returns old bytes shares the pointees of the entry it read**: `aload`,
  and also `armw` (an exchange or a fetch-and-op) and a foreign
  compare-exchange, whose old entry may no longer be the latest. So a
  foreign worker that exchanges a released pointer to an unexposed
  object for null, with acquire ordering, can dereference it without
  `envBad`. The helper forms expose nothing. `acas` is already
  register-based. Tests: deferred to PR C4c.

Here `o` is one of the C orders, and, for the atomic memory operations
(the object-access forms above other than `objAcc`; `afence` has
no object), `n` is the size of the object: 1,
2, 4 or 8, as for the units' atomics (N5). **`objAcc` is not one of
them**: its `n` is the synchronisation object's whole size (40 bytes
for the pinned `mtx_t`), and it has the representation history of 2.2,
not a modification order. The location is the
whole object, with one modification order (3.2), so a `libatomic`
operation never tears. **The sized test-and-set is a byte operation**:
every accepted `__atomic_test_and_set_N` accesses only the byte at its
address (as the pinned helper's byte `xchg` does, and as 5.2 models
it), with that byte's location, alignment, result and history key; only
its intake check, of the symbol family, is the symbol's (7.17.8.1p2–3). **The generic compare-exchange is one
operation**, `EnvOp.acas a n pe pd s f ok`, which keeps both inputs and
**carries its outcome `ok`**. It reads `*pe` (an ordinary access with origin `prog`) into a copy register and chooses a history entry of `a` by the rules of 3.4, in the order and with the clocks the path fixes (*Which buffers are read*, below), and compares its bytes with that register **by the
bits they represent** (NOTE 1 of 7.17.7.4: `memcmp`), not as abstract
bytes, so a null pointer stored as pointer fragments and a zeroed
`expected` compare equal; a pointer fragment's bits are its pointer's
address bits, revealed as any representation read reveals them. The
write-back on failure copies the abstract bytes, so provenance is kept.
**Bytes with no bits**: the comparison **resolves** each `AByte.undef`
byte it meets, on either side (6.2.6.1p6: an unspecified value): the
source chooses concrete bits, which replace the `AByte.undef` in the
history entry and in `*pe` from then on (for `*pe`, both in `m` and, for
ordinary storage with an atomic history, in that location's latest
entry; for `a`, in `m` too when the entry is `a`'s latest, so 3.2's
invariant holds, and not when it is an older one). The replacement adds no history entry, no modification-order
position and no access for race detection; unselected entries keep their
`AByte.undef`. **Only the comparison resolves**: a load or an RMW's read
copies such bytes as they are, as `Red.memcpy` does, so an uninitialised
`_Atomic int` read by a generic load keeps the sequential
indeterminate-value rule. For value bytes this makes later uses of the
entry defined where the resolved bits are a valid representation of the type (a `_Bool` byte resolved to 2 is not), a strengthening of the same kind as 1.2.12 that binds
only the compiler. A consequence: after a generic load copies undefined
bytes into `expected`, the next strong compare-exchange **may fail
once**, which the pinned helper never does; that over-approximation
keeps refinement and only weakens what a program may rely on. After it
the bits are resolved and written back, so a second strong compare-exchange that reads the same entry with the unchanged, written-back `expected` succeeds. `ok` is true exactly
when the resolved bits are equal, and the call's `extRet` must return it
(7.17.7.4p8), which `Contract.allowed` checks. **The generic helper is
strong**: its ABI has no `weak` argument and the pinned helper does not
fail spuriously, so the contract rejects a failure on equal bits;
spurious failure (7.17.7.4p5) stays with the inline weak operation.
**The frontend's normalisation of the GNU `weak` argument** (`weakOf`)
evaluates a non-constant `weak` at sizes 1, 2, 4, 8 and 16 at the
pinned revision, but drops a side-effecting `weak` of the generic
`__atomic_compare_exchange` at other sizes (a miscompile, 6.5.2.2p4,
kim-em/lean-c-frontend#160), a frontend departure recorded in
`docs/TRUST.md`. **The intake refuses both, not only the departure**
(decision 72; at the evaluating sizes the refusal is the profile's choice): a non-constant or side-effecting `weak` argument of
`__atomic_compare_exchange` or `__atomic_compare_exchange_n` is refused
before elaboration, where it is still visible, whatever path the call
lowers to, until the frontend preserves or rejects the read; fixing
#160 alone does not lift it (1.4), and the generic compare-exchange
stays refused at intake until 6.2's site checks land (1.2.13).
**Which buffers are read**: accepted programs reach only the word
path (N5, 5.2), which loads `*pe` and then `*pd` before the locked
instruction whatever the outcome, and does not retry. On success the call
writes the `*pd` register as an RMW with order `s`; on failure it reads
with order `f` and writes the entry's bytes to `*pe` with `writeRep`.
Copy registers are numbered, so reading `*pd` does not overwrite the
saved `*pe`. The call is one step (the `docs/TRUST.md` one-step premise
of the 2026-12-17 scope ruling; a helper a foreign component calls itself is part of that contract's effects, outside the one-step premise, 5.2), so the write-back is part of it; the
access order decides only which clock each access is checked with. A
lock-free failed compare-exchange is `EnvOp.acasFail a n old o`: in the
source a read with the failure order, on the target a locked
instruction, which needs the buffer empty (5.2, 7.1), so failed
compare-exchanges cannot both read zero in a store-buffering test.
**The sized `__atomic_compare_exchange_N`** takes the desired value by
value, so its one step reads `*pe` into a copy register, compares it
with the entry it reads, and on success installs the argument through
`acas`'s **by-value form**, whose desired input is the argument's bytes
in a copy register (`pd = .val bs`), not an address, so no desired
buffer is read or recorded; the generic form's `pd` is `.addr p`,
on failure performs `acasFail` with the failure order and writes that
entry's bytes to `*pe` (`writeRep`, origin `prog`), all bound to the one
operation (7.17.7.4p2–5).
The contracts of `libatomic`'s entry points say that the call performs
exactly the corresponding operation on the object it was given, **and
that its result comes from that operation**: a load returns the entry
it read, an exchange and an old-value fetch the entry the RMW replaced,
a new-value fetch (`__atomic_add_fetch_N` and the like) the value it
installed, and a test-and-set the byte its own exchange read, a compare-exchange its `ok`
(7.17.7.2p3, 7.17.7.3p3, 7.17.7.5p3, 7.17.8.1p3, 7.17.7.4p8; a store returns nothing, 7.17.7.1p3), never a value read
separately. **The response check does not choose that result**: a
sized helper's grouped step performs every memory effect and fills
the pending call's copy register `r` (the entry read, the old value,
the installed one or a compare-exchange's `ok`); its `extRet` applies no operations (5.2) and its
return value is derived from `r` (`EnvOp.retReg r` names that binding), and the
contract's response predicate sees only the call and its labels. **Their
preconditions check the orders** that the frontend could not check: a
load's order is not `release` or `acq_rel` (7.17.7.2p2), a store's not
`consume`, `acquire` or `acq_rel` (7.17.7.1p2), and a compare-exchange's
failure order is neither `release` nor `acq_rel` and no stronger than
its success order (7.17.7.4p2); an argument that is no memory order is
the same. A failed precondition is the program's undefined behaviour
(`wrong`, `Contract.pre`). **A compare-exchange through the helper needs
a writable object**, whatever the outcome, as 1.2.7 requires of the
inline one; the check is the step's, and 3.3's attribution rule orders it with
the step's buffer-access verdicts. **The caller's buffers are checked as they are accessed**, with the
program charged: a `writeRep` to a non-writable `*pe`
after a mismatch is `wrong` (6.7.3p7), not `EnvBadOps.writeBad`, and so
is a read of `*pe`, `*pd` or `*val` through an invalid pointer; a match
writes nothing to `*pe` and needs no write permission there. **For the
public C17 functions this is a strengthening** (1.2 item 23): 7.1.4p1
makes such a pointer undefined whatever the comparison gives, but GCC
11's `<stdatomic.h>` expands to the GNU builtin, so the semantics gives
both the GNU helper's reading.
On the target a compare-exchange helper is a locked instruction, which drains
the buffer (5.2), a premise about the pinned `libatomic`. The sized entry points require natural alignment at
the width they access (one byte for `__atomic_test_and_set_N`, 5.2), and a misaligned sized call by the units is `wrong`; it is
a GNU entry point outside C17. The inline `__atomic_test_and_set`, and a sized `__atomic_test_and_set_N` declared with any result type but `unsigned char`, are
refused at intake (1.4): the helper returns the raw old byte, which may exceed 1, and the profile's `_Bool` row makes such a result `envBad`. Non-atomic accesses
are constrained only by 3.2's rules. A lock-free object may be reached
both inline and through the helper at the same width (1.2.9), sharing
one modification order. Tests: deferred to PR C4c.

**What a foreign atomic load shares.** The environment may follow a
pointer only into shared memory (`SharedAt`, the sharing closure of
`docs/C-SEMANTICS.md`). A foreign `aload` can read an older history
entry, holding a pointer other than the one in `m`'s current bytes. So
the sharing closure is extended from **the bytes the load read**, the
selected entry's, not from `m`: a release store of a pointer and a
foreign acquire load of it let the foreign code follow the pointer, even
if a later store changed `m`. The helper-copy case (`writeRep` into a
caller's buffer) is different: there the environment copies the
representation for the program and follows nothing, so it shares and
exposes nothing (1.2.9). Tests: deferred to PR C4c.

**Which races are the environment's.** 7.1.4p5 requires a library
function not to access objects that other threads can reach "unless the
objects are accessed directly or indirectly via the function's
arguments", and to protect its internal objects against data races. So
each environment operation carries an origin (3.2), which the contract
gives:
- in a call made on the program's behalf (by a unit, or by the library
  for one, nested native calls included; a foreign component's call on
  its own account has origin `env`, except an access it makes later under authority a unit's call granted, `prog` below), an access **through the
  call's arguments** (`memcpy`'s copy, `free`'s
  deallocation, a `thrd_t` result written through its pointer argument),
  **or through a pointer the program gave an earlier call that the
  function's specification lets it keep** (7.1.4p5's "directly or
  indirectly": `strtok(NULL, …)` writing into the buffer of an earlier
  call, 7.24.5.8), has
  origin `prog` (except the object accesses of a call through an environment-supplied `libatomic` pointer, `env`, 6.2). **A write needs write authority**: 7.1.4p5 lets a
  function modify an object reachable by another thread only through a
  non-`const` argument, so a write through an argument the specification
  only reads through (`memcpy`'s source, `strlen`'s string, a pointer to `const` of a standard-library function) has origin `env`, and a race with it is attributed by 3.3's
  rule, never to the program alone; reads through such an argument are `prog` as above. A foreign function's own contract states its write authority over caller-supplied storage (an argument, or an object the caller designated through one), and a write it authorises there is `prog`, **classified by the authority it is made under**, even when the storage is one of the foreign component's own objects (a `set(int *p)` writing `*p` where the caller passed `&x` for the component's global `x`); its accesses to its own objects on its own account (not through a caller-designated argument) stay `env`, as below. The contract marks each operation's
  origin, and a contract that keeps a caller's pointer marks the later
  accesses through it `prog`. Each is the access of the thread that performs it, on that thread's clock (a foreign worker's later write through a kept pointer is the worker's, 5.1.2.4p35); the authority rule gives only its origin. A race between it and a unit's access, or another
  `prog` access, is the program's data race: `wrong`, as in C17, where
  `memset(p, …)` on one thread and an unsynchronised read of `*p` on
  another race. A race with a foreign thread's access on its own
  account (origin `env`), and any step with several findings, take
  3.3's attribution rule's verdict. Tests:
  deferred to PR C4c;
- **streams.** **Under the concurrency profile, `Intake` refuses every
  stream operation of a unit** (the round-139 ruling), a completeness
  gap: a call to, or the address of, any function, wherever declared,
  with a parameter or result of type pointer to `FILE` (glibc's `struct
  _IO_FILE`, however qualified: the 7.21 stream functions, `fwide` and
  the 7.29 wide-stream functions, `tmpfile`, and the POSIX and GNU ones
  such as `fileno`, `flockfile`, `getline`, `fmemopen`,
  `open_memstream` and `__fsetlocking`); a call to, or the address of,
  any function that reads or writes a standard stream it is not passed
  (the rule, process termination excepted: `exit`'s flush is 2.1's exit contract; C6 enumerates the pinned libc's), among them `printf`, `scanf`, `vprintf`, `vscanf`, `getchar`, `putchar`, `puts`,
  `perror`, `wprintf`, `wscanf`, `vwprintf`, `vwscanf`, `getwchar`,
  `putwchar`, POSIX `getchar_unlocked`, `putchar_unlocked`, `psignal`
  and `psiginfo`, `getpass`, GNU `getwchar_unlocked`, `putwchar_unlocked` and the `argp` functions, GNU `fcloseall`, `_flushlbf`, `error` and
  `error_at_line`, and the `<err.h>` family, each with its `__builtin_`
  spelling, fortified `__*_chk` form and the symbol its pinned header
  declaration resolves to (`__isoc99_scanf`, `__isoc99_vscanf`,
  `__isoc99_wscanf`, `__isoc99_vwscanf` and the like), the rules applying to the resolved symbol of every function and object declaration, an `__asm__` label included (`__asm__("puts")`, `__asm__("stdout")`); any use of `stdin`, `stdout`
  or `stderr` (glibc's `_IO_2_1_stdin_` and the like included); and an
  lvalue of type `FILE`. With `docs/TRUST.md`'s premise that foreign code
  hands a unit no pointer to a stream function or into a stream's
  storage, a unit makes no stream call and touches no stream's state. A foreign component's stream use is its own (its
  channels are outside the C17 corollary, 3.1), and the exit-time flush
  is 2.1's. `__assert_fail` (assert) is admitted: its stream access is the library's and ends the program (7.2.1.1p2). Neither the exit-time flush nor `__assert_fail`'s diagnostic calls a unit function or reaches a foreign callback that does not return (a returning one's observable effects being ordinary environment operations), a premise of `docs/TRUST.md` (*stdio at exit*), since a foreign `fopencookie` stream's callback can do either. The planned next increment,
  docs/design/CONCURRENCY-STDIO.md (draft PR #430), lifts the refusal with a model of
  the stream locks. Tests: deferred to PR C6.
- **the exceptions of the function descriptions** (7.1.4p5 defers to
  them): `strtok` "is not required to avoid data races with other calls
  to the `strtok` function" (7.24.5.8p6), and likewise `rand` and
  `srand` (7.22.2.1p3, 7.22.2.2p3), `strerror` (7.24.6.2p3; refused, 2.3), `tmpnam`
  with a null argument (7.21.4.4p4: such calls "may introduce a data
  race with each other"; the pinned glibc writes the result into one
  static buffer, so those writes have origin `prog` when the call is made for the program, while `tmpnam` with
  a caller's buffer writes only that buffer), and `getenv` with respect
  to threads that modify the environment list (7.22.4.6p2). **The list
  is not exhaustive**: the rule is that every C17 clause permitting a library race gives the accesses it covers, **in a call made on the program's behalf** (by a unit, or by the library for one), origin `prog`, while the same accesses in a foreign component's call on its own account have origin `env` (so a unit's and a foreign worker's `tmpnam(NULL)` race as `envWrong`, 3.3), and that
  includes `setlocale` with the locale-sensitive functions (7.11.1.1p5),
  the time conversion functions that share static results (7.27.3p1),
  and conversions using the same implicit `mbstate_t` (7.28.1p1); each
  contract that models such shared state names the clause. These clauses
  waive the library's duty to avoid the races; they do not make every
  concurrent pair of calls race. An implementation may still serialise
  its state or keep it per thread. So the contract of such a function
  says what internal state it accesses, and those accesses have origin `prog` in a call made for the program. Then `wrong` comes only from actual unordered conflicting
  accesses: two concurrent calls race exactly when the contract's
  accesses conflict and are not ordered. Marking them `env` would make
  `envBad` of a race that C17 leaves to the program, a stronger library
  contract than C17, and `Safe` would not cover it. Tests: deferred to
  PR C4c.
- **a library access to the caller's `errno`** (2.3) and **the
  initialisation of a program object the call returns** (`calloc`'s
  zeroing, 5.2) have origin `prog` too, being made on the program's
  behalf (7.5p2, 7.22.3.2p2);
- any other access (memory the environment reaches on its own, such as
  a foreign unit's globals, or anything outside 7.1.4p5's allowance) has
  origin `env`, and a race with it takes 3.3's attribution rule's verdict. Foreign code that races with the units in this way is a
  foreign component breaking its contract, which the refinement theorem
  already excuses.

The rule applies in both orders (3.3). Safety (`Sem.Safe`) then covers
the units' races and the races of calls they make with their own
arguments. This is decision D3.

At the pin of kim-em/lean-c-frontend#228 (`f8a2f9da`), the intake's refusal of the generic helpers' generated calls is explicit: `Slice.ExprNode.forbidden?` refuses a `call` whose `generated` flag is set (`slice.atomic`; tests/lean/IntakeTests.lean checks that diagnostic, and tests/intake/reject/atomic-generated-call.c the driver profile's refusal before it), until these contracts and `HelperRefsOK` lift it.

## 3. The source memory model: lifting the sequential semantics

### 3.1 The choice: an operational machine over the sequential semantics

The sequential semantics is a small-step relation over `State`, with one
`Mem` holding blocks, provenance, placements and bytes. Its behaviours
are those of an `LTS` (`Behaves`), with trace prefixes, undefined
behaviour after a prefix, divergence and reactive traces. The concurrent
semantics has to keep all of that. It also has to keep the open
semantics with its environment, the lazy placement of addresses, and
TS 6010 exposure, all of which are global to the process.

An axiomatic presentation (candidate event sets with guessed load
values, filtered by a consistency predicate, as 5.1.2.4 and 7.17.3 are
written) fits badly: a load's result here depends on global state
(exposure, placement constraints, ambiguous provenance picks, block
lifetimes), and `Sem.Behaviour` has no trace, prefix or divergence for
sets of events. An operational machine keeps all of it: an interleaving
machine whose global state is the shared `Mem` plus the bookkeeping
5.1.2.4 and 7.17.3 need (per-thread vector clocks for happens-before, a
modification order per atomic location, per-thread views for
coherence, release-sequence information, and a `seq_cst` frontier for
S). Each step of one thread is a step of the sequential semantics, and
the machine is an `LTS (CState × List TEvent) TEvent`, so `Behaves`,
`Refines` and `Safe` apply unchanged.

**Proposal: the trusted definition is the operational machine**
(`VerifiedCCSpec/C/Conc/`, documented in a new `docs/C-SEMANTICS.md`
section). Its rules cite the paragraphs of 5.1.2.4 and 7.17 they
implement. A **validation theorem** then proves each finite execution of
the machine **that meets the corollary's hypotheses** (stated below and
listed in 6.2; among them, that it reaches no narrowing verdict of 1.4, N2, N3, N4, N6 or N7)
consistent with an axiomatic transcription of C17's 5.1.2.4 and 7.17.3–4
(`C17Exec.Consistent`, written paragraph by paragraph from the C17
wording, outside the trusted base). **Consistency is claimed for the
completed prefix**, the steps the machine takes; a step rejected for a
race is not in it. **An execution whose committed accesses include two
unsequenced conflicting ones (6.5p2) is outside the consistency claim,
whether or not it reaches the verdict**: in `(void)((x = 1) + x)` the
sequential rules commit the write and the read in earlier steps, before
`ExprConflict` rejects a later one, and a peer may step, or end the
process by `_Exit`, between them, so no prefix containing both is
claimed; the verdict, when reached, is the program's `wrong`, which the
sequential rules already justify. The regression (PR C4e) cuts the
execution after the read and before the verdict. It also proves that the machine detects every race of
that prefix extended by the **attempted access**, where it occurs as an access (PR C4e;
a prevented one, such as a store to a `const` object, is the step's own
failure, 6.7.3p7, and no C17 action): the replay
records every access the rejected step attempts, and every earlier
access that step makes irrevocable (a held read it commits, 4.1),
with its footprint, identity and original clock but no new value, so it certifies no visible side effect for it (5.1.2.4p20), only
the race pair (p35). **The C17 race correspondence is over actual
accesses only**: an attempted access that its own failure prevents (a
store through a cast to a `const` object, which fails its permission
check before modifying anything) is a C17 action only where it would
be valid; the replay keeps its footprint for 3.3's attribution, not as
a C17 conflicting action, and its undefinedness is its own clause
(6.7.3p7 for that store). **Pair-level
claims are over the complete access execution**: the machine's per-byte
records keep only what its runtime check needs (the existence of a
violation and 3.3's attribution), so the validation proof works over
a replay record of every access of the execution, not over the
compressed records, and proves separately that the compressed check
finds a violation exactly when the replay has one and gives the same
verdict. The edge-removal comparison below is over that replay.
**Channels are in scope only where they implement a C17 edge.** An
arbitrary contract can perform `syncRel` and `syncAcq` on any key, and
so order a plain write and read that no C17 synchronisation orders. The
theorem is therefore stated for executions in which **the unwitnessed
channel edges, taken together, are redundant** (the channels of foreign
components' contracts are outside the corollary categorically, below,
and are not tested for redundancy): with every unwitnessed
edge removed at once, and happens-before recomputed from the witnessed
edges only, every read has the same eligible entries, and **every
violating pair is the same, with the same classification** (race or lifetime, and its origins), not only every step's verdict:
with A and B reading `x` and C writing it, A unordered with C and B
ordered before C only by an unwitnessed channel, C's step is `wrong`
either way, but removing the channel adds the pair (B, C), so the
execution relies on the channel. That holds for every race pair and every **lifetime verdict**
(1.2.10: an access ordered before its object's end only through an
unwitnessed edge is a lifetime violation without it). That is what
"relies on" means below: an execution is outside the corollary exactly
when removing all its unwitnessed edges together changes a read's
eligible entries or the set of violating pairs (race or lifetime) or any pair's classification. Edges are removed all at once,
not one at a time: two unwitnessed edges that both order one payload
write before one read are each redundant alone, but removing both
exposes the race. A witnessed edge is one where the release and the
acquire are performed by contracts of C4c for C17 library functions, and
the pair is one of the edges C17 gives (7.26.5.1p2, 7.26.5.6p2,
7.26.4.3p2–7.26.4.5p2, 7.26.2.1p2, 7.22.3p2; units make no stream call,
Part B 2.6). **The witness is over the
releases the acquire selects**: `syncAcq k R` takes only the releases in
`R` (2.2), and the rule is stated over that set. **It may be
transitive**: only the latest selected release need be a direct C17
edge; each earlier one in `R` must happen before it (in C17's
happens-before), so taking it adds nothing C17 does not already order. A
contract whose acquire selects all releases on the key so far, such as a
mutex lock, whose unlocks are ordered by the lock chain, or a once
flag's single completion, meets this with `R` the whole key; a contract
that selects one of two unordered releases to a key does not import the
other. **`spawn` needs the same witness**, since
it copies the creator's snapshot into the child (2.2): it must be
performed by C4c's `thrd_create` contract, which is C17's thread-start
edge (7.26.5.1p2). Units make no `pthread_*` call (Part B 2.2's intake refusal), so
every edge a unit's call contributes is a C11 one; a condition wait
contributes only its mutex edges. A `spawn` by a foreign
component's or a top-level contract is outside the C17 corollary. The
channel-free core is the special case with no channels and no `spawn`
but those. Channels of foreign components' contracts are outside it:
they model synchronisation that the foreign code implements, whose C17
justification is that code's own. The validation theorem plays the role
the interpreter-soundness theorem plays for `LeanCFrontend.Interp`: it ties
the trusted definition to the standard's own formulation. Decision D1.

The machine allows a subset of C17's executions (section 1.2). **Under
the hypotheses below and in 6.2**, every execution it allows is one
C17's **memory model** allows, and it detects every race in every
execution it allows, extended by the attempted access where it occurs as an access, as above; an execution outside them (one with a narrowing verdict of 1.4, say) is covered by the refinement theorems only, under their own hypotheses (Part B 6.2's `AsmFree units` leaves N7's executions to the assembly-covered form). The
internal transcription `C17Exec.Consistent` uses byte-level locations
(below); the C17 corollary adds the hypotheses that tie it to C17's own
conflict relation. These are claims of memory-model consistency, not of
the library's conformance. Some documented runtime departures change
only a call's **result**: the address-sensitive and under-aligned-aggregate
lock-free query answers (6.2). These are the environment's
and outside the transcription. An execution that uses such a result is
still covered as a memory-model execution, but the corollary does not
certify that the result conforms. Departures that change a call's
**memory accesses** take the execution outside the corollary altogether
(6.2's hypotheses); one that adds **ordering** (1.2.27's handler
channel) is an unwitnessed edge, under the redundancy rule above. The `aligned_alloc` success for an
unsupported alignment (2.2) is of both kinds. Its result is not
certified, and when it reuses freed storage its allocator acquire has no
C17 witness, because C17 makes the call fail (7.22.3.1p2 requires a
null result). Its live block has no C17 counterpart either, so every
execution in which such a call succeeds is outside the corollary, even
one that discards the result (Part B 1.2.35, 6.2). Both claims are about the program
**after the normalisations of 1.2**: `consume` read as `acquire`
(1.2.1), the atomic operators sequenced like calls (1.2.8),
`atomic_init` as a relaxed store (1.2.12), and the runtime orders the
frontend makes `seq_cst` (1.2.14); and they exclude
executions that access a zero-size allocation's result (1.2.19),
executions in which a read, atomic or ordinary, takes a value no C17
side effect supplies (5.1.2.4p20, p23; an uninitialised automatic's, 6.3.2.1p2): an automatic atomic's (1.2.12,
7.17.2.1p2; 6.3.2.1p2 makes the read undefined when the address is never
taken), or untouched bytes of a `malloc`, `aligned_alloc` or `realloc`
(7.22.3.4p2, 7.22.3.5p2; `calloc`'s zeros are in scope), executions with an atomic history action, a foreign contract's included, whose span is not exactly one C17 atomic object, or whose access type 6.5p7 does not permit for that object's effective type (a foreign GNU atomic on a declared plain `int`, an `_Atomic float` load of an `_Atomic unsigned int`, or `__atomic_test_and_set_4`'s one byte of an `_Atomic unsigned int`; 5.1.2.4p7, p23, 6.5p6–7; D14's opaque records are not history actions), executions in which the program reads a `mtx_t`'s or `cnd_t`'s bytes where Part B 2.2's representation rule makes them unspecified, executions that reach a **narrowing verdict** of 1.4 (N2, N3, N4, N6 or N7: among them, any atomic access to an `_Atomic` member of a foreign union), executions that make an atomic access to an object defined `volatile` in a foreign component (1.4's imprecision, N1), whose volatile event the trace drops (an observable access, 5.1.2.3p6, 6.7.3p8), and executions with **any
compare-exchange whose comparison covers padding or other undefined
bytes**, successful or failing (the settled exclusion, with
`AByte.undef` unchanged in this PR), among them those in which a strong
generic compare-exchange fails only because the comparison resolved
undefined bytes of a representation copy independently (2.6: the
over-approximation that lets the first such attempt fail, which
7.17.7.4p3 does not; *less defined than C17 (7.17.7.4p3, 6.2.6.1p4–p5, 7.22.3.4p2), blocking* [#504](https://github.com/kim-em/lean-verified-c-compiler/issues/504): an inline or sequential compare-exchange whose comparison covers such bytes goes `wrong` where C17 gives an unspecified result, as with an untouched `malloc` byte as `*expected` (a `libatomic` helper's comparison instead resolves the bytes, Part B 2.6, and is not `wrong`; this exclusion still covers it, successful or failing), until docs/design/C17-PROFILE.md 5.2's cas-padding comparison lifts it). They take 7.17.3p13 in its acyclicity reading
(1.2.2, D15), not its literal one. And they use **byte-level memory
locations** (1.2.11): the transcription `C17Exec.Consistent` takes as
memory locations the bytes, and the runs of adjacent bit-fields (3.14's
second case), not C17's scalar objects. **Lifetime ends are not C17
races**: the synthetic writes of 1.2.10 at an object's lifetime end
(`MemAccess.kill`) are the machine's way of checking 6.2.4p2, and C17
5.1.2.4p4 does not count a scope exit as a conflicting modification, so
the transcription separates them. A verdict caused by such a write (a
worker's read of another thread's automatic object, its completion
signalled by a relaxed atomic, before the owner leaves the scope) is a
**lifetime violation**, stated apart from the race verdicts; the
validation theorem's race-exactness claim is over the other accesses
only, and its lifetime claim says that each lifetime-end verdict is an
access, or a liveness-only check (3.3, outside the race correspondence), not happening before the end of its object's lifetime (1.2.10's
restriction). The validation theorem states them for the normalised
program under that transcription. It agrees with C17's own conflict
relation on executions in which no two accesses of different threads
touch disjoint sets of bytes of one scalar object, **or disjoint bytes of one
run of adjacent bit-fields through representation accesses** (1.2.11), or conflict only on a padding byte that a typed aggregate load, store or initialisation spans (`Mem.LoadAgg`, `StoreAgg`, `InitAgg`; 6.2.6.1p6 and footnote 51 let it not access padding; an explicit `memcpy` does, 7.24.2.1p2), which a hypothesis of the C17 corollary states. Accesses through distinct overlapping members of a union (an `int`
and a `float`) conflict under 1.2.11's reading, and
`C17Exec.Consistent`'s conflict relation is transcribed with that
reading, so the corollary covers those executions as races. Outside
those cases the two conflict relations agree. For the original C17 program the machine
can miss a race that only the weaker ordering exposes: a `consume` load
that reads a release store, followed by an ordinary read that carries no
dependency from it, is ordered after the release here and not in C17
(5.1.2.4p14–18). Such a race is not undefined behaviour of the
normalised program. The compiler is held to the normalised program, so
this is a strengthening (it defines more), never an unsoundness. Missing
some of C17's executions only removes behaviours, and with them possibly
some undefined behaviour. That is "more defined than C", which restricts
only the compiler.

Tests for this section: deferred to PR C4e.

### 3.2 Global state

The shape below is a sketch for the PR, not final Lean:

```lean
namespace VerifiedCC.C.Conc

abbrev TId := Nat
/-- A vector clock: for each thread, how many of its steps are known to
happen before. -/
abbrev Clock := TId → Nat

/-- An atomic location: a block, an offset and a width (1.2.6), with
no type. The width is 1, 2, 4 or 8 (1.4, N5). Every
atomic access to a span uses that span's history: a typed access, a
`libatomic` call (`__atomic_load_4` and the like, which carries only
an address and a width), and the
byte access through `derefAs p ucharT` (4.5) that lowers
`atomic_flag_test_and_set` and `atomic_flag_clear`. Tests that mix these forms: deferred to PR
C4a. -/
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
four access kinds per thread (and lifetime ends apart, in `kill`) is what makes the check exact: a later atomic
access by a thread cannot hide its earlier non-atomic one. -/
structure Access where
  naRead  : TId → Origin → Option Nat
  naWrite : TId → Origin → Option Nat
  atRead  : TId → Origin → Option Nat
  atWrite : TId → Origin → Option Nat
  kill    : TId → Origin → Option Nat  -- lifetime end, kept apart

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
read and write `m` directly: a non-atomic read takes its bytes from
`m`. Under the C17 corollary's conflict hypothesis (3.1), a non-atomic
read of a non-atomic scalar in an execution without races or
unsequenced conflicts sees the unique visible side effect
(5.1.2.4p20 and NOTE 9), which for a location without a history is the
last write in the interleaving. That rule does not select a write for a
representation read of an atomic object, such as a `memcpy` of it,
whose writes need not be ordered with each other. **The model's rule
for such a read is the last entry of the object's modification
order**, which `m` holds, and which need not be the last
write executed: in 5.3's middle-insertion schedule, A's store of `1`
executes before B's exchange installs `2`, but A's store is last in the
order, so a race-free `memcpy` of the object after joining both
writers reads `1` (a litmus test deferred to PR C4d). The rule applies to a
representation read that races with no write of the object; one that
races is a race, which the machine detects, and one that N3 excludes
(another thread still live) is outside the fragment.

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
  `__c11_atomic_init` to a relaxed `atomicStore` for a lock-free object (`CFrontend/Elab/Body.lean` at `82abe900d`, the revision this design
  was reviewed against; `lake-manifest.json` has the current pin), and GCC 11's
  `<stdatomic.h>` defines the `atomic_init` macro as a relaxed
  `atomic_store_explicit`, which no elaborator can tell apart from an
  explicit relaxed store after expansion. The machine reads it as what
  it receives, a relaxed store. That is strengthening 1.2.12.

The race check makes these non-atomic writes happen before the first
atomic access, or the access is a race (5.1.2.4p4 and p35 for a
non-atomic initialising write; 7.17.2.1p3 for a declaration initialised
with `ATOMIC_VAR_INIT`: "concurrent access to the variable being
initialized, even via an atomic operation, constitutes a data race";
7.17.2.2p3 says the same of the public `atomic_init`, 1.2.12). A
non-atomic write to bytes of a location with a history is made only
while no other thread is live (1.4, N3). It removes the history
(`mo ℓ := none`). The race check has shown that every earlier access
to the location happens before the write, so the write is last in the
modification order (5.1.2.4p25), and by write-read coherence every
later read must read it or a later store (5.1.2.4p31). The implicit
initial entry is exactly that, with no writer and no head: no other
thread is live to read it, and a thread created later is ordered after
it by its creation (2.2). Views that name a removed entry are then
void. **In the validation replay (3.1)** the removed history is kept:
its modifications keep their order, the non-atomic write is the last
modification of each byte it writes, and the fresh initial entry stands
for those writes, each byte the write leaves unchanged standing for
that byte's latest earlier modification (the transcription's locations
are bytes, 3.1). A later atomic read of the entry reads those
modifications (5.1.2.4p7, p23, p25, p31); for the atomic object the
validation obligation reconstructs from them one whole-object
modification, the object's current bytes, last in its modification
order, and proves coherence across the reset (p23 needs a side effect
supplying the whole object's value).

Tests for this section: deferred to PR C4a.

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
   non-atomic. **The checking clock depends on the access and its place
   in the step.** For the step's ordinary accesses that come before its
   atomic access (the journal, 4.1, such as a helper's buffer read before
   its atomic access, 2.6), it is `t`'s clock before the step, joined
   with every acquire earlier in its operation list (a channel `syncAcq`
   included), since the list's operations apply in order. For those
   that come after an acquire in the same step (a `libatomic`
   compare-exchange's write-back of `*expected` after a failure read with
   acquire order, one step by premise, 5.2), it is the joined clock. An
   inline compare-exchange is phased instead (4.1): each phase is its own
   step, checked with `t`'s clock at that phase, so its expected-buffer
   write-back is a later step, absent from a prefix that ends before it. For the step's
   atomic access itself, when it is an acquire (an acquire or `seq_cst`
   load, or an RMW whose order includes acquire), it is `t`'s clock
   joined with the snapshot that the access synchronizes with (3.5). An
   acquire load that reads a release store is ordered after everything
   that happens before the store, including a non-atomic initialisation
   of the same object by the storing thread (5.1.2.4p11, p18, p35), so
   that pair does not race. The attribution rule (below) gives a race's
   verdict. The granularity is the byte (strengthening
   1.2.11), except that a bit-field access's footprint is the bytes that
   its run of bit-fields occupies (3.14; 4.4, R9). The access is then
   recorded under its thread and kind;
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
   before the end, the last entry is not the new one. In a grouped
   helper step the restoration covers the atomic operation alone: its
   ordinary buffer writes (1.2.9, `*expected` on failure) are applied
   after it, to the restored memory, and reset histories there (3.2);
3. **updates `t`'s clock, view, `relFence` and `acqPend`** (3.5, 3.6).

   **Ticks.** A thread's own clock entry starts at 0, and it is
   incremented **before** each access or operation the thread makes,
   so every access is recorded with a fresh tick of at least 1. A
   thread that has seen nothing of `t` has 0 for `t`, so the strict
   comparison of step 1 sees even `t`'s first access, the
   initialisation of a new thread's TLS among them (2.3). A release
   snapshot is taken after the release operation's tick, so it
   includes the operation itself.

   **For an RMW, the acquire comes before the release.** The new entry's
   `head` (3.5) is taken from `t`'s state after the RMW's acquire join,
   so an `acq_rel` or `seq_cst` RMW passes on what it acquired. In the
   relay where A writes a payload and release-stores `x`, B reads that
   store with an `acq_rel` RMW and then relaxed-stores `x`, and C
   acquires B's store, C's acquire finds B's RMW at the head of the
   release sequence through B's store, with A's snapshot joined in, so C
   reads the payload without a race. The step builds the entry after
   step 3's join and installs it in step 2's position.

Steps that make an event (external calls, returns, `volatile` accesses)
are taken by one thread and are tagged with it. **Every step that
applies an operation list goes through the concurrent checks.** These
are `extRet`, `envStep`, `callIn` and `threadEnd`, and also `exit`,
`abort`, `asmStep` and `asmRet`, which apply operation lists in
`VerifiedCCSpec/C/Step.lean` already, and every other rule that applies
or inspects one (`callInVol`, `callInUB`, `extRetNoreturnUB`,
`asmStoreUB`, `asmRetVolUB`, and the `EnvViolation` cases): the
operations before the failing point are applied with the race checks,
and the attribution rule (below) combines them with the failure. Each applies its operations as
now, one after another, with the race checks, the history updates for
the atomic operations of 2.6 and the channel updates of 2.2. So the
operations an `exit` lists are race-checked against live workers before
the machine halts (stream flushing is not among them: it is a premise in
`docs/TRUST.md`), and an
assembly `armw` (7.2) updates
the object's history before `asmRet` returns. Each event permits the
operations the sequential rule permits, plus `spawn` where 3.3 allows
it. **Each operation of the list is a point of its own in the thread's
clock**: the thread's entry is incremented before each one, as for
any access (below), so each operation has a fresh tick of at least 1. An event
`write p; syncRel k; write q` releases the write of `p` and not that
of `q`. A thread that acquires `k` and reads both races on `q` only,
a litmus test deferred to PR C4d.

**Steps with several events.** The C semantics has a pending-events
state (on `origin/main` since `33f6e0af`), whose event sequencing the
concurrent wrapper reuses, **but not its memory transition**: a step
that makes several events (the uses on `origin/main`, such as a
`volatile` `+=` or `++`; `volatile` atomics are refused, 1.4, N1) takes one
silent step to `State.emit evs s'`, with its whole memory effect
applied, and `Step.emitCons` then emits the events one per step. In the
concurrent machine, **other threads may step between those events**, so
the wrapper keeps the step's accesses with their events: it holds a
**pending write** for each write the step makes, applies none at the
silent step, and applies each access, with its race record and history
update, when its own event is emitted (below). **Values are produced at
their own phase**: the silent step carries a continuation, not
precomputed values; each read takes its value at its own event, and what
depends on it (the arithmetic of `++v`, its undefined behaviour, the
value the write event carries) is computed after that event. So for
`++v` with `volatile int v = INT_MAX`, a peer can call `_Exit` before
the read event (no read, no `wrong`), and a run that goes on emits the
read event and then goes `wrong` at the overflow. **The checks run at
each event, against the memory then**: an event's own validity checks
and provenance effects (`VolAbi.ptr` for a pointer value written, the
access's liveness and permissions) are made when it is emitted, not
precomputed at the silent step, so a later event that fails them gets
the attribution rule's verdict (below) at that event. That fits a `volatile` read-modify-write of a non-atomic object,
which the target performs as two instructions, a read and a write, each
with its own event (5.2), with other threads free to run between them.
**The accesses are split with the events**: the wrapper applies and
race-checks each access when its own event is emitted, not all at the
silent step. For a `volatile` `v++` the read and its race check come
with the read's event, and the write, with its race check and its effect
on memory, with the write's event, deferred like `Red.defer`'s store
(4.1). So if one thread reads `v`, another makes the load of `v++`, and
the first then calls `_Exit` before the store, no write is recorded and
there is no race, as in the target trace, which has two reads.

**The attribution rule.** This is the one place a verdict's side is
decided; every other section only journals. Each mechanism journals the
accesses its step makes or attempts, on a live block or a dead one,
each with its **origin** (`Origin`, 3.2), footprint, clock and **kind**:
an access, a lifetime end (`Access.kill`, 1.2.10), or the access's **own
failure** (it resolves to no block, live or dead; it is outside the object, misaligned or
not permitted by the block's recorded extent and permissions, live or
dead; it follows an end that happens before it, 6.2.4p2; it reaches a
narrowing verdict, 1.4; its operation is undefined). An access, or a
**liveness check** with no access (a pointer calculation, an
address-only designator, a call's argument or return check, the
external ABI path's included, and an atomic pointer update's
`ptrAdd`, R12), on a
block whose end is unordered with it, and that the block would have
permitted while live, is not an own failure (the block is the one the
access would have resolved to before that end, so an ambiguous pointer
at the boundary of two blocks keeps its candidate when one of them
ends): it is journalled against
that end, and the pair below decides, a liveness check as a
**lifetime-only** record with no footprint, which conflicts only with
that end (5.1.2.4p4: it reads or modifies no object); one outside the object,
misaligned or not permitted even then is its own failure as well. Then:
- a **pair** is an access of the step and another thread's record that
  conflict (one writes or is a lifetime end) and are not ordered by
  happens-before, at least one non-atomic unless one is a lifetime end:
  a **lifetime violation** if one is a lifetime end, otherwise a
  **race** (5.1.2.4p4, p35; with an attempted access that does not occur,
  an attribution conflict only, not a C17 race, 3.1). It is the program's when both have origin
  `prog` and the environment's when either has origin `env`, whichever
  comes second;
- an **own failure** is charged to its access's or operation's origin,
  except that one that **depends on what** a raced read obtained (it
  would not occur had the raced bytes been other bytes, the read's other
  bytes and the step's other inputs and checks held fixed) is not
  independent of that race, whose charge decides (`g += 1` after an
  unordered foreign write of `INT_MAX` is `envWrong`, and so is a decode
  failure of a `_Bool` read after an unordered foreign write of byte
  `2`); one that occurs whatever the raced bytes are is independent
  (`g /= zero` with `zero` already 0 is `wrong`). A liveness check's lifetime-only pair (a pointer calculation's, R12's `ptrAdd` included) whose block the raced bytes selected in the same step is dependent too, and takes the race's charge;
- the step goes `wrong` if any of its pairs or failures is the
  program's (an independent violation of the program is not excused by
  the environment's), otherwise `envWrong` if any is the environment's.

The verdict is **per step**: the machine collects every pair and failure
of every access the one indivisible step makes (a `memcpy`'s reads and
writes, a list's operations) before it chooses. Races do not stop the
checks (5.1.2.4p35, 7.1.4p5); only a failure that prevents a later
access (an operand that resolves to no block, an undefined evaluation) stops
the step, and the accesses after it are not made. A separately
scheduled phase (a pending write, a later event, an inline
compare-exchange's phases, 4.1) is its own step, so a prefix that stops
before it does not count it.
2.6 says which environment accesses have which origin. The
interleaving is free: any thread that can step may step. There is no
fairness assumption, and **no eventual visibility either**: 7.17.3p16
recommends that atomic stores become visible to atomic loads within a
reasonable time, but 3.4 lets a reader that keeps executing relaxed
loads read the initial entry for ever after a writer stored `1`, even
when it keeps stepping, and the finite-prefix validation theorem (3.1)
does not establish otherwise. That is a recommendation (a "should"), so
the model's executions stay C17's. An execution in which one thread
starves is a source behaviour. `Refines` asks a source witness for every
target behaviour, and does not ask a target witness for every source
behaviour, so extra source behaviours (starvation, stale reads) cost the
refinement nothing; `Safe` separately excludes every source execution
that reaches `wrong`, starving ones included.

Tests for this section: deferred to PR C4a, among them the three-thread attribution test of the settled precedence ruling (a unit read and a foreign read of a plain object, then an unordered unit write, expecting `wrong`).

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
  read an entry at or before the view; p29's B is a modification, as
  p30 names the rule read-write coherence, and two reads are p27's).
  Insertion before entries that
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
  The `head` of an atomic modification that is not a release is the
  writer's last release-fence snapshot, which is the hypothetical release
  sequence of 7.17.4p2–3. This applies to relaxed stores and to RMWs
  with relaxed or acquire order alike. The snapshot is computed from the
  current order when the read happens. **The synchronisation it gives is
  stable**, though the computed snapshot itself can change in one case:
  if A release-stores `1`, relaxed-stores `2` and acquire-loads its own
  `2`, B can still insert a relaxed store between the two, which removes
  A's release from the sequence; that loses no ordering, since A has its
  own snapshot (below). If the reader is not `e`'s writer, `e` is now
  published, and no store can be inserted before it (3.4). If the reader
  is `e`'s writer, the heads it can gain anything from are other
  threads': its own heads give it nothing it does not have. For a head
  `h` of another thread, `e` is not by `h`'s writer, so it is in `h`'s
  sequence only if `e` is an RMW, and then so is every entry between `h`
  and `e` that is not by `h`'s writer. Each RMW sits immediately after
  the entry it read, and nothing can be inserted there (3.4).
  **Adjacency alone is not enough**: an insertion further back, between
  `h` and a later store by `h`'s writer, would also end the sequence. It
  is excluded because each such RMW's read published the entry it read,
  when the RMW's thread did not write that entry, and no store can be
  inserted before a published entry (3.4); when the RMW's thread did
  write it, that entry is neither by `h`'s writer nor (unless it is an
  RMW, the same argument again) in `h`'s sequence. For example, A
  release-stores `x = 1` and relaxed-stores `x = 2`, and B's RMW reads
  `2` and B acquires from it; C's plain store cannot then be placed
  between `1` and `2`, since B's read published `2`. So no later
  insertion breaks a release sequence that a read has already
  synchronized through. In particular, if A release-stores `x = 1`, B
  does a relaxed RMW on `x` and then a plain relaxed store `x = 3`, and
  B acquire-loads its own `3`, then B's plain store ends A's sequence
  (it is neither A's nor an RMW), the acquire gains nothing from A, and
  B's later read of A's payload races, before and after any insertion by
  C between B's two entries.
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
  (7.17.4p3–4); the litmus test is deferred to PR C4d.
- **Happens-before** is the order the clocks track: (sequenced-before
  ∪ synchronizes-with)⁺. Without consume, 5.1.2.4p16 and p18 reduce to
  that, and the order is acyclic (p18) because every edge goes forward
  in the interleaving. The race check is exact for it.

Tests for this section: deferred to PR C4b.

### 3.6 `seq_cst` (7.17.3p6, p9–11)

S is the order of the `seq_cst` **operation occurrences**: the
interleaving order of their steps, and, inside one step's operation
list (3.3), the list's order. Its read forms are a `seq_cst` load, a
`seq_cst` RMW's read, and a failed compare-exchange's read when its
failure order is `seq_cst` (4.1's history load). The machine executes
each operation within one step, so S is total and consistent with
happens-before. `scF` is a global view, the `seq_cst` frontier:
- a `seq_cst` store or RMW to `ℓ` is inserted after `scF ℓ` (as well as
  after `t`'s view and every published entry), and sets `scF ℓ` to
  itself. This makes S consistent with the modification orders (p6),
  and gives the first two cases of p11 (a modification after a fence in
  S is later in the modification order than the stores sequenced before
  the fence; a modification sequenced after a fence is later than the
  `seq_cst` modifications before the fence in S);
- a `seq_cst` load, a `seq_cst` RMW's read, and a failed
  compare-exchange's read with `seq_cst` failure order, read at or after
  `max (view ℓ) (scF ℓ)`: the last `seq_cst` modification preceding in
  S, or later (p6; strengthening 1.2.4);
- a `seq_cst` fence, which is also an acquire and a release fence, first
  joins `acqPend` and sets `relFence` from the joined state (3.5),
  then joins `t`'s view into `scF`, then `scF` into `t`'s view, so the
  release snapshot does not include the frontier import, which
  constrains `t`'s later reads and the coherence checks of its later
  modifications (7.17.4p2, 7.17.3p9–11). This gives p9 (a read after a fence reads the last `seq_cst`
  modification before the fence in S, or later), p10 (a read in S after
  a fence reads the stores sequenced before the fence, or later), and
  the third case of p11 (fence to fence). It also gives strengthening
  1.2.5. A `seq_cst` fence is also an acquire and a release fence
  (7.17.4.1p2). These are thread fences: a `signalFence`, whatever its
  order, is in no S position and updates no frontier or view (7.17.4.2p2,
  1.1, 4.1), so relaxed store buffering with `seq_cst` signal fences
  keeps its two-zero outcome.

### 3.7 What the machine forbids and allows, in litmus terms

A compact summary of the expectations; each follows from the rules
above and the paragraphs cited.

| Shape | Orders | Machine | Reason |
|---|---|---|---|
| message passing | release / acquire | no stale read, and no race on the payload, when the acquire reads the publication | 5.1.2.4p11, p20, p35 |
| message passing | relaxed | the payload read races | 5.1.2.4p35 |
| store buffering (SB) | release / acquire | `r1 == r2 == 0` allowed | no rule forbids it |
| SB | `seq_cst`, or relaxed with `seq_cst` fences | `r1 == r2 == 0` forbidden | 7.17.3p6; strengthening 1.2.5 |
| load buffering, out-of-thin-air (7.17.3p15) | relaxed | forbidden | strengthening 1.2.2 |
| violations of coherence (CoRR, CoWW, CoRW, CoWR) | relaxed | forbidden | 5.1.2.4p25–p31 |
| IRIW | `acquire` readers, or `seq_cst` readers with relaxed writers / `seq_cst` readers and writers | allowed / forbidden | 7.17.3p6 |
| dependent IRIW with a fifth thread storing `a + b` | relaxed or acquire | `a + b == 2` allowed by the machine, forbidden by TSO | 7.17.3p13 (D15) |
| two modifying RMWs reading one store | any | forbidden | 7.17.3p12 |
| release sequence through another thread's RMW / plain store | release, relaxed | synchronizes / does not | 5.1.2.4p10 |
| fence-to-fence, and release-store to acquire fence | fences, relaxed | synchronizes | 7.17.4p2–4 |
| `ready = (data = 1)` / `(data = 1) + (ready = 1)` against an acquiring reader | `seq_cst` operator | race-free (C17: a race) / race | strengthening 1.2.8 |
| a library call between a plain payload and a relaxed flag | `mtx_lock`, relaxed | race on the payload | a library barrier is not a fence (2.2) |

The remaining shapes (middle insertion, relays through fences and
RMWs, the two-producer acquire fence, per-kind race records,
reallocation, atomic initialisation, generic-helper orders, lifetime
violations) are deferred to PR C4d.

## 4. How the sequential atomics and TLS PRs fit

The milestone-9 slices give atomics and TLS their sequential meaning
first (PLAN.md, milestone 9: "atomics under the sequential semantics").
The concurrent machine reuses their rules unchanged, except where
4.1–4.3 say otherwise: R14 reorders the compare-exchange's loads (4.2),
the inline compare-exchange runs in phases (4.1), C3 changes what
`Red.compoundRead` returns (4.1), and TLS lookup is per thread (4.3), and a thread's end retires its whole
instance map, the initial thread's and foreign-defined instances
included, journalled with 1.2.10's lifetime records, where the
sequential `TlsExit` takes only a later thread's unit-owned blocks. For that, they must
have the shape below. **Both have since merged**: the sequential
atomics as #165 (`e53fc60b7`) and TLS as #156 (`0f69aad87`), so 4.2
and 4.3 were written against those branches and now refer to the
merged definitions on `origin/main` (where a merged definition differs
from what they describe, the requirement applies to the merged one), and their
remaining requirements (R1 to R14, less those 4.2 and 4.5 mark met or
subsumed) are follow-ups on those definitions, queued
with the coordinator and taken up by the PRs of section 9 that need
them.

### 4.1 Atomic accesses are labelled; ordinary accesses are journalled

The concurrent machine has to know which accesses a sequential step
made: which bytes, read or written, atomic or not, and with which order.

**Atomic accesses** come with their label. The sequential atomics PR
(slug `atomics`, `VerifiedCCSpec/C/Atomic.lean`) gives every atomic
operation and fence one step of a labelled relation,
`AtomicStep X r m acc r' m'`, which `Step.atomic` (a silent step),
`Step.atomicVol` (a hit, `AtomicVolStep.hitLoad` and the other `hit`
rules, with `HitEv`'s event), `Step.atomicUB` and `Step.atomicHitUB` (a
hit outcome with no event) consume (`Step.atomicUB` without a label
today; R12 below). The label `acc : AtomicAcc` is one of:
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
  the `*expected` read comes first, checked with the pre-step clock, as
  GCC's `mov` of `*expected` comes before the `lock cmpxchg`. A failure
  acquire therefore orders the write-back, but not the earlier read of
  `*expected`. **The phases reuse
  the sequential subrules, not the whole `AtomicStep`**, because the
  `*expected` read must be able to run where no `AtomicStep` exists:
  with a readable `expected` and a null atomic operand, a peer can call
  `_Exit` after the `mov` and before the `lock cmpxchg`. The
  expected-read phase is `AtomicStep`'s `*expected` premise alone
  (`Mem.Load (casChunk c) al'` at `pe`), with its own undefined
  behaviour (below); the comparison phase is the atomic premises
  (`Mem.ARmw` with its load and store for a success, `Mem.ACasFail` for
  a failure, `VerifiedCCSpec/C/Atomic.lean`) on the **current** shared
  memory at the comparison (the view memory for the entry it chooses),
  not on a snapshot the first phase left. **The first phase's memory
  effects are committed to the shared memory at that phase** (an address
  that `Mem.Load` commits, revealed pointer fragments, a fresh ambiguity
  identifier), so they are in the current memory, and the phase **saves
  its decoded operand beside its representation**, so the comparison
  never decodes `*expected` again after another thread has changed
  memory; it carries forward those, and the phase's journal record and
  race check. Since the comparison runs on the current memory, a peer's
  free of the atomic operand's allocation between the phases is seen,
  with its lifetime verdict (3.3, R12), at the comparison. **The
  comparison is `AtomicSame`**, with its checks and its effects (the
  placement constraint it records for live pointers), exactly as the
  sequential rule makes it. A compared pointer, saved `*expected` or
  the atomic entry, whose pointee's lifetime has ended by the comparison
  (`Mem.PtrEq` has no answer) is excluded (1.4, N6).
  So every single-thread execution of a **defined, completed**
  compare-exchange composes to `AtomicStep`, R14's reordering included;
  one that goes `wrong` at its comparison or write-back corresponds to
  the sequential undefined-behaviour rule for that operand, not to an
  `AtomicStep`. **The sequential
  rules are reordered to match** (R14): `AtomicStep.casOk` and
  `AtomicStep.casFail` make the `*expected` load first, as their
  docstrings allow, since the order of the two reads is not observable
  with one thread and C17 does not fix it. The load order matters beyond
  the bytes (`Mem.Load` can assign fresh ambiguity identifiers to
  decoded pointers in load order, `Mem.Decode.ptrInts`, so swapping the
  loads would rename them), and with the reordering the phases compose
  to `AtomicStep`'s memory transition exactly, so no commuting lemma is
  needed.
- `fence o`;
- `signalFence o`.

The concurrent machine refines `Step.atomic` by reading the label.
**A phased operation keeps `Step.atomic`'s enclosing rule**: its first
phase starts only where `Step.atomic`'s **enclosing guards** hold
(`ExprConflict`, the operands' `NoConflict`, `rmwOpen`), not where the
whole rule could fire: each operand is checked at its own phase (a null
atomic operand faults at the comparison, after the expected read), and
its last phase completes the
expression as `Step.atomic` does, through `PlugRet` (so
`i += (i = 1, __c11_atomic_compare_exchange_strong(&x, &e, 2, 5, 5))`
keeps the comma's sequencing, 6.5.2.2p10, 1.2.8).
- **A compare-exchange is phased by the machine, and its first phase
  does not depend on the outcome.** The phases are its target
  instructions: the read of `*expected` (the `mov`), the comparison (the
  `lock cmpxchg`) and, on failure, **the write-back, a pending phase**.
  **Only peers interleave between the phases** (separate steps only
  inline; a `libatomic` call is one, 5.2), so `atomic_compare_exchange_strong(&a,
  &e, 2) + f()` has only 6.5.2.2p10's two orders.
  (1) **The expected-read phase**, common to `casOk` and `casFail`: the
  ordinary read of `*expected`, race-checked with `t`'s clock before the
  step, whose bytes the machine saves as the operand. Its undefined
  behaviour is checked here, before any atomic access: the access
  failures of `*expected`, and `AtomicUBSome.volExpected` (origin/main,
  `VerifiedCCSpec/C/Atomic.lean`), a `*expected` that touches an object
  defined `volatile` through the non-volatile `C *` lvalue (6.7.3p7,
  7.17.7.4p1), which needs no history entry (R12); a union with a
  `volatile` member is refused (1.4, N2). (2) **The comparison
  phase** selects the history entry (3.4) and compares it with the saved
  operand, which decides the outcome: on success it is the atomic RMW,
  with its acquire, if any, joined before its head is taken (3.3), and
  the operation ends; on failure it is the atomic read, a load from the
  history with the failure order, whose acquire, if any, joins as for a
  load, and **it saves the entry's bytes** for (3). (3) On failure,
  **the write-back phase**: the ordinary write of `*expected`,
  race-checked with the joined clock and recorded as a non-atomic write
  (origin `prog`), with no modification order and no synchronisation
  effect. Each phase is checked and recorded in the concurrency layer's
  order, not the sequential rule's (above). So a peer can write
  `*expected` and call `_Exit` after the `mov` and before the `lock
  cmpxchg`, leaving a prefix with the racing ordinary read and no
  comparison, which the source matches with the first phase alone. **The
  pending write is built from the comparison**, not from
  `Mem.CasWriteBack`: the failed comparison gives the destination
  (`expected`) and the bytes (the entry read), so the wrapper has them
  even when `*expected` is read-only and `AtomicStep.casFail`'s
  `Mem.CasWriteBack` premise fails. **The pending phase writes the saved
  bytes**, not `Mem.CasWriteBack`, which rereads the object from the
  memory it is given: by then a peer may have stored to the object, and
  7.17.7.4p3 copies the value the comparison read. The phase **resolves
  the saved destination again** against the current memory, requires it
  live and writable (the premise of `Mem.CasWriteBack` checks only
  `isWritable`, which is not enough once the phases are apart), and
  writes the saved bytes there; when the destination is not writable it
  goes to `wrong` (`AtomicUBSome.casFailBack`'s case, R12) only then. A
  peer's free of `expected` between the comparison and the write-back
  conflicts with the first phase's read of `*expected`, which no edge
  can order before the free while the call is inside its phases, so the
  free's step already has that lifetime pair (1.2.10, 3.3's attribution
  rule); the revalidation is the fail-closed check that no store
  reaches a dead block or a reused address. **The `desired`-value guard
  holds on both outcomes**: the sequential rule requires `d ≠ .void`
  even on failure (a `desired` from a non-void function that falls off
  its end, 6.9.1p12), so the expected-read phase checks it first, before
  reading `*expected`: the argument is evaluated before the operation
  (6.5.2.2p10), and R14's expected-first order binds only the two memory
  operands. **The write-back is an ordinary write in every respect**, so
  it goes through 3.2's ordinary-write rule and N3 (1.4) when
  `*expected` overlaps an atomic history, even for a spurious weak
  failure that writes back the same bits. Other interleavings commute as before:
  an access by another thread in between either touches other memory or
  conflicts with the write-back, and is then a race in either order.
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
exists (a readable `expected` and a null atomic operand). (Until R14 lands the sequential rule reads atomic first; the phases
use R14's expected-first order.) This replaces requirements R1
and R4 of the first draft, and makes milestone 10 simpler: the label
identifies the atomic entries, and the journal supplies only the access
identities used to subtract them (below). The history stores the entry's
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
too, so they journal their whole ranges. PR C3 therefore routes every
direct use of a block's contents in `Expr.lean` and `Step.lean` through
two journalled operations, `Mem.ReadBytes` and `Mem.WriteBytes`, or
journals the range in the rule. A check in its tests allows no other use of
the block contents, except listed bookkeeping reads that are not
accesses of the program: the
pointer scan of `Mem.Reachable` that `Mem.ExposeClosure` runs at an
external call reads no object on the program's behalf, so it is exempt
and not journalled; so is `Step.initAgg`'s zero prefill of an automatic aggregate before its initialiser's steps, a store C17 does not have (6.7.9p19, p21: the journalled member steps are the initialisation, each with its own footprint, which includes a member's padding where the step writes it: `Step.initZero` for an omitted member, 6.7.9p10, and `Step.initAggV` for a whole-value one, 6.2.6.1p6), so a peer's access to a member or padding byte published before that member's step is no race with it. On the target the prefill is a bookkeeping write of the simulation, the first of 7.3's two exceptions to its no-invented-stores rule: program-ordered before every store and external call that can publish the object (a C6 lowering obligation, proved in C7), it is in memory, through 7.1's drain after it, before the object's address can reach a peer by any route, on every path N8's prefill invariant admits. `Mem.CasWriteBack`'s extraction of the bytes
of a failed compare-exchange's read (`VerifiedCCSpec/C/Atomic.lean`) is exempt too:
the read is the atomic one already recorded, and only the ordinary write
of those bytes to `*expected` is a new access. **A read that fails in
decoding is journalled**: C3 records a load's resolved span before it
decodes the bytes, so a load with no successful `Mem.Load.mk` (a `_Bool`
byte `2`, which `Mem.Decode.bool` rejects) still leaves its read. **A designator that fails on an ended block is
journalled too**: `Red.member` and subscripting check liveness
(`Mem.PtrAdd`) before any load, so C3 journals, on the block the
pointer would have resolved to before its end, the designator or
pointer operation, which itself accesses no object, as 3.3's
lifetime-only record (a later load or store is journalled when reached); a null, bounds or alignment failure
stays its own failure. **A
`volatile` load goes through `Step.volUB`**, which returns `wrong` with
no output memory, so C3 carries the resolved span through that rule as
well. **The undefined-behaviour rules keep the accesses made before the
failure**: `Step.exprUB` and `Step.exprUBSome` go to `wrong` with no
output memory, so C3 gives them the journal of the accesses the
expression made before it failed, and the concurrent step race-checks
those first, as R12 does for atomics (4.2), under 3.3's attribution rule
(its `g += 1` case). **`Step.volRMWUB` is
covered too**: it derives the `volatile` compound's read separately
(`VolRMWReadEvs`), emits the read's event and discards the memory, so C3
gives it the journal of that read, and the concurrent step race-checks
it before the `wrong`. The sequential semantics ignores the journal, and
its rules do not change, with one exception. `Red.compoundRead` requires
the early read to leave the memory as it is (`m₁ = m`), and a journalled
`Mem.Load` changes the journal. It also returns `m`, not `m₁`, so the
read's entry would be lost. C3 states the premise without the journal,
comparing the memories with their journals cleared, and makes the rule
return `m₁`, which differs from `m` only by that entry, marked held. The
concurrent step clears the journal before the step and reads it after.
**Held reads are tentative until the compound commits them.** A compound
assignment's early read (`compoundRead`) is given up by `compoundDrop`
when a call in its right operand becomes ready, and then made again
after the call (6.5.16.2p3, 6.5.2.2p10). C17 has no read at the early
point in that case, so the journal marks the early read as **held**. The
concurrent wrapper records it at once in the race records, with the
thread's clock at the read, but as tentative, **in a slot of its own,
one per held read, identified by the compound that holds it** (two
compounds of one expression can both hold reads, and commit or drop
them separately; a commit keeps the newest original tick among the
byte's committed reads),
beside the thread's latest committed read of the byte and not in place
of it. Otherwise a held read that replaces an earlier committed read and
is then dropped would drop that read's conflicts too. A conflict that
the held read takes part in, whether against an earlier write or a later
one, is noted against it and is not yet a verdict, and so is the held
read's own failure (an N3 verdict, judged on the state at the read):
it joins the notes and applies only if the read commits. Each note keeps the
conflicting access's identity, origin and kind, and at the commit the
notes join that step's journal (3.3's attribution rule). **A held read becomes irrevocable as soon
as it can no longer be dropped.** If its right operand has no call left
to make, no `compoundDrop` can follow, so the read is committed at once
and its notes join that step's journal. **The step that makes that
so is a commit point**, whatever it is: in `g += c ? f() : y * 2`, the
step that resolves the conditional to the call-free branch commits the
read, not the later `compoundHeld`. A read whose operand still has a
call stays tentative. If the process ends before that call becomes
ready, the read is discarded, because in C17 it is sequenced after a
call that was never made. A prefix that stops before the branch is
resolved (`g += c ? f() : 1`, `c` zero) discards it too, matched to the
C17 execution that reads `g` after the unsequenced right operand
(6.5.16p3); the early, racing read is not explored, so the machine is
more defined there, and the target's early read is not observable. **The replayed load is not a second read.**
`Red.compoundHeld` runs the ordinary compound rule on memory patched
with the held bytes, so a journalled `Mem.Load` would record a read at
the compound step. The wrapper keeps the original record from
`compoundRead`, with its tick, and filters out that replayed load.
Otherwise, the read is committed at the first commit point (the branch
resolution above, or `compoundHeld` if none comes earlier), and its
notes join that step's journal (3.3's attribution rule). `compoundDrop` discards the
read and its notes. Deferred stores are likewise committed when the
store is made, not when it is deferred. `Red.defer` derives a store step
and then restores the original bytes, so the wrapper drops only the
write records of that step's journal and records the write at
`pendFire`. If `pendFire` fails because the block is dead, the
wrapper journals the attempted write from the saved block, offset and
width, with its origin (3.3's attribution rule). The step's reads stay where
they happened: `g++` loads `g`
for the expression's value before the store is deferred (`Red.incDec`).
So an unordered write of `g` by a peer unit made after the read goes `wrong` at
that write, and one made before the read goes `wrong` at the read (a
foreign peer's gives `envWrong`, by 3.3's attribution rule), even
if the compound's store never executes. And `g += join_worker()`, where
the worker writes `g` and the early read is dropped before the join, has
no race. In `g; g += join_worker(y * 2)`, the worker's unordered write
still races with the first, committed read of `g`, and the run goes
`wrong` even though the held read is dropped. **Lifetime ends are
journalled too.** A block exit or a function return can end a block's
lifetime without touching its contents, so the journal also records an
entry `MemAccess.kill blk` for every block a step frees (`Mem.free`,
which the scope exits, the return rule and `free`'s contract all go
through), and the concurrent wrapper checks it as a conflicting write on
the whole block (1.2.10). It is recorded in `Access.kill`, not
`naWrite`, so it neither replaces an earlier ordinary write's record
nor is later classified as one: a conflict with it is a lifetime pair
(3.3's attribution rule).

**Atomic accesses are also in the journal**, since `AtomicStep`
implements them with `Mem.Load` and `Mem.Store`. The machine does not
drop the journal of an atomic step: a compare-exchange also reads
`*expected`, an ordinary access. It **subtracts the label's access**,
**by entry identity, not by span**: the atomic access is the journal
entry at the label's position in the step's access order (R14: the
`*expected` load first, then the atomic access), and in the phased
compare-exchange each phase has its own journal, so an `expected` that
aliases the atomic object exactly, with the same `(block, offset,
size)`, cannot have its ordinary read removed in place of the atomic
one. For `access o b off size read written`, it removes that read entry
if `read` is `some`, and that write entry if `written` is `some`. Every
other entry is an ordinary access. PR C4a proves, by cases on
`AtomicStep`, that the journal of an atomic step is the label's entries
plus the step's ordinary accesses (`AtomicStep.journal_split`), so the
subtraction removes exactly the atomic access. Two race cases go with
it. A producer that **writes** `expected`'s object and then
release-stores the compare-exchange's object races with the consumer's
read of `*expected` (checked before the acquire), which ends the
execution. A producer that only **reads** `expected`'s object before its
release store lets both reads complete: the consumer's write-back
after a failing acquire comparison is ordered after the producer's read,
and after a failing relaxed one it races (5.1.2.4p11, p35).

**Preconditions read no mutable shared bytes directly.** A
`Contract.pre` is a logical obligation over state no peer can change
during the call (the arguments, the thread's own state and the
bookkeeping); a contract that depends on the contents of shared memory
reads them by a modelled access (an `EnvOp` read, race-checked and
ordered like any other), since the shared view it is given
(`Mem.sharedView`) projects the current backing bytes of the shared objects wherever they have an integer value (`intByte`), which is not what a peer on TSO may read (its store buffers can hold other values)
(5.1.2.4p23, p31; 7.1.4p5). The concurrent theorems enforce this by a
hypothesis on the environment, `PreLocal`, beside `LibatomicOK`: each
`Contract.pre` gives the same answer on two memories that differ only
in state another thread can change (the bytes of locations it can
access, and the liveness and bookkeeping of blocks it can free or
allocate). `AsmContract.pre` needs no such premise: no thread but the
`asm` frame's own is live during the frame's lifetime (1.4, N7). The three Part B statements
bind `PreLocal` with `LibatomicOK`. **The journal is hidden from contracts.** `Contract.pre` and
`Contract.allowed` see memory as the shared view (`Mem.sharedView`;
`allowed` also sees the shared view captured at the last handoff,
`Mem.lastView`, #699, so an erasure argument must cover that view
from its capture to its use;
`pre` takes the arguments as `Mem.argView` presents them, `allowed` the
pending call's ABI arguments and the response event), which has no block identifiers, `extCalls`, `next`,
`clock` or placement constraints (`docs/C-SEMANTICS.md`, *The shared
view*). It does show some bookkeeping: the variadic records of shared
areas (`SharedView.vaSlot`, the promoted type and unit of a slot, and
`SharedView.vaLive`), so two memories with the same bytes can differ
there, and a locality proof must account for those records. It must
also hold the raw argument values fixed and compute each memory's
`ArgView` separately (`Mem.argView`): a peer that ends an argument's
allocation changes its projection (`PtrView.blocks`) without changing
the argument, and a peer's revealing or sharing changes projections
through unchanged bytes (a shared byte holding a fragment of a pointer
to an unrevealed static gets a `SharedView.byte` value once a peer
converts that static's address to an integer, 6.3.2.3p6), as does a
peer's commitment of a pointer ambiguity (an unresolved pointer
argument with two candidates projects to one block once a peer's use
commits the choice, `Mem.norm` reading `ambChoice` and `ambRep`).
`AsmContract.pre` sees `Mem.envView`, which erases the ghost fields `extCalls`, `handoffViews` and `retMasks`, and each
block's `ty` and `eff`.
PR C3 keeps `journal` out of both, with lemmas that each ignores it
(`env_view_ignores_journal` for `envView`). Otherwise a contract could distinguish two
byte-identical memories by a silent load. The alternative is to change `Step`'s signature to return the
accesses, which would touch every rule. Decision D6. The journal is a
change to a shared definition (`Mem`), so it has its own small PR, C3,
and needs the coordinator's approval before it starts. The non-atomic
read and store that a failed compare-exchange makes to `expected` (in
the atomics PR's `casFail` step) are journalled like any other access.

Tests for this section: deferred to PR C3 and C4a.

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
  step): the atomic read, the non-atomic read of `expected`, and the non-atomic store of `expected` after them (in the current rule
  the atomic read comes first; R14 makes the sequential rule read
  `*expected` first, the order the concurrent machine's phases use,
  4.1), as
  7.17.7.4p3 describes the update of `expected`. The concurrent machine splits the
  label into its accesses (4.1).
- **R6** (`consume`): the labels record `consume` as `acquire` (1.2.1).
  The validity checks of constant orders are the frontend's, and an
  order whose constant fold overflows is refused (1.4); runtime
  orders that reach a named helper are checked by its precondition
  (2.6), and inline operations' runtime orders are normalised by the
  frontend (1.2.14).
- **R8** (`volatile _Atomic`): the atomics PR makes a `volatile`
  atomic load or store one step with both effects, the atomic access
  and the `Event.vol` (`Step.atomicVol`; an exchange makes one
  `Event.volRMW`), and refuses a `volatile` RMW or compare-exchange
  through a volatile lvalue (since A5-1c one through a non-volatile
  lvalue that hits a volatile bit makes one `Event.volRMW`,
  docs/design/ATOMICS.md). The concurrent fragment refuses every
  `volatile` atomic (1.4, N1), and 3.1's premises leave out a hit's
  access through another type (its span not exactly one C17 atomic
  object, or its type one the object's effective type does not permit,
  6.5p6–7), so the concurrent machine has no rule for
  `Step.atomicVol`.

One requirement is new:
- **R12. Undefined behaviour of an atomic operation is checked against
  the history entry the operation reads.** `Step.atomicUB` (no defined `AtomicStep`
  from the given memory) and `Step.atomicUBSome` (a defined step exists
  but an alternative outcome is undefined: a weak compare-exchange's
  spurious failure into a read-only `expected`,
  `AtomicUBSome.casFailBack`; a floating write-back that does not
  convert, `AtomicUBSome.farithBack`, 6.3.1.4p1) have no `AtomicAcc`
  label today; the concurrent machine labels both, with the same
  eligible-entry and access evidence below. `Step.atomicUB`
  holds when the operation has no defined `AtomicStep` from the given
  memory (`x += 1` on an `_Atomic int` that holds
  `INT_MAX`, 6.5.16.2p3). In the concurrent machine the memory is the
  view memory, and the value an atomic read sees is chosen from the
  history (3.4), not taken from the latest bytes. **Two kinds of
  undefined behaviour are kept apart.** (i) *Access failures*, which do
  not depend on any value read: a null, dead or misaligned operand, an
  access outside its object, a store or compare-exchange on an object
  that is not writable (1.2.7), and an inline compare-exchange's
  `*expected` that touches an object defined `volatile`
  (`AtomicUBSome.volExpected`), checked at its expected-read phase
  (4.1), not at the comparison or the write-back; and a missing value
  operand (`.void`, a function that fell off its end, 6.9.1p12), checked
  before any access, which it stops with nothing journalled, whether or
  not the operation reads an entry. These need no history
  entry; the label names only the operation and its address
  (`AtomicUB.access o a n`), and the concurrent rule checks them against
  the view memory's blocks and permissions, as the sequential rule does
  today. **A dead operand is still journalled**, for an atomic access here and
  equally for an ordinary or `volatile` one (4.1: when `Mem.Resolve`
  fails on a pointer to a dead block, C3 journals the span the pointer
  would have named, from its block, offset and the access's size, with
  the dead block's recorded extent, placement and permissions), and 3.3's
  attribution rule gives the verdict: against the block's lifetime-end
  record (1.2.10) and the range's other records, an access that was
  outside the object, misaligned or not writable while it was live is
  its own failure, which a foreign end does not mask. **The accesses
  that precede the failure are still made and journalled first**, in
  4.1's order, and a separately scheduled phase is its own step: an
  inline compare-exchange reads `*expected` in its expected-read phase,
  so a foreign thread's unordered write of `*expected` makes that step
  `envWrong` and the comparison, where a read-only atomic operand would
  fail, never runs. Within one step both are collected: a `libatomic`
  compare-exchange (one step, 5.2) with that race and a read-only
  operand is `wrong`, the operand failure being the program's own. (ii) *Value-dependent* undefined behaviour:
  an overflow in the update of an RMW, entry bytes that do not decode at
  the access's type (an invalid representation), and **a
  compare-exchange's write-back to `*expected` when that object is not
  writable**, checked **in the write-back's pending phase** (4.1), when
  the write is attempted, not at the comparison: a peer that calls
  `_Exit` between the comparison and the write leaves the prefix
  defined, for the GNU form, whose `expected` need be writable only if
  it is written. Such an `expected` points, through a cast, to an object
  defined `const`. The write happens only on a mismatch or a spurious
  weak failure, so for a strong compare-exchange it is undefined only
  for the entries that mismatch, while a weak one may also take the
  undefined write-back on a matching entry, as the sequential
  `AtomicUBSome.casFailBack` already treats it (with `weak = true`). A
  strong match with the same operands is defined. The label carries the
  location, the order and the **entry's bytes**, not a decoded value
  (`AtomicUB.value o loc bs`), so a decode failure is expressible. The
  concurrent rule chooses the location and a history entry first,
  **eligible by the same predicate as the defined rule for that
  operation and outcome** (3.4–3.6: for an RMW, an entry its write can be
  inserted after, with the `seq_cst` constraints; for a load, one it may
  read), plugs the entry's bytes into the view memory as for a load
  (R3), **race-checks the accesses that precede the failure first**, in
  the order 4.1 gives them (on the inline compare-exchange path the
  ordinary read of `*expected`, then the atomic read), each journalled
  with its footprint and origin, and only then journals the operation's
  undefined behaviour for that entry as a value-dependent own failure
  (a pointer update whose `ptrAdd` fails only because its pointee's
  block ended unordered with it is 3.3's lifetime-only record instead),
  which 3.3's attribution rule charges (an entry a foreign atomic store
  supplied, `INT_MIN` for a `/= -1`, gives `wrong`: atomic accesses do
  not race, 5.1.2.4p35, so no environment pair excuses it). Since
  undefined behaviour of one execution is enough (4p2), the source takes
  that verdict if any eligible entry makes the operation undefined. This goes to the coordinator for the `atomics`
  PR.
- **R13. `_Atomic` aggregates reach the helper contracts.** On the
  `atomics` branch the sequential layer refuses atomic objects that are
  not scalars (`atomicScalarOk`), so `objSize` cannot size their
  storage. GCC's public `atomic_flag` is an atomic structure
  too. So object layout and intake for `_Atomic` structures and unions
  (sized as their non-atomic type; allocated, laid out and accessed at
  the recorded **atomic** type's alignment, which C17 6.2.5p27 lets
  differ from the ordinary type's: the pinned two-`short` structure has
  ordinary alignment 2 and atomic alignment 4) are a prerequisite of the
  aggregate tests and of the `atomic_flag` tests through the public
  macros. R13 admits `atomic_flag` only with a lowering that gives an
  ordinary flag's operations a non-volatile atomic byte access: the
  pinned frontend synthesises a volatile byte lvalue for both
  (`atomic_flag_test_and_set`, `atomic_flag_clear`), which reaches
  `Step.atomicVol`, a step the concurrent machine does not take (R8). The public
  `atomic_flag_test_and_set` macros expand to `__atomic_test_and_set`
  (GCC 11.5), so they stay under 1.4's refusal of that builtin until
  R13 also lifts it for an `atomic_flag` operand, which the pinned
  frontend distinguishes by type; the wider old-byte case stays refused. **Lock-free aggregates are inline where the
  frontend selects an inline lowering.** R13 is the interim form of
  `docs/design/C17-PROFILE.md` 7 (PRs 5 and 5b), which supersedes it
  where they differ: there every size and order keeps a typed atomic
  node, and a `libatomic` call is a private, silent target transition,
  not an external call. For an `_Atomic struct` or `union` of size 1, 2, 4 or 8 that
  GCC makes lock-free (a two-`short` structure, aligned to 4, say), the
  frontend emits the inline `atomicLoad` and `atomicStore` nodes, as GCC
  does (`movl s, %eax` for the load and `xchgl` for a `seq_cst` store,
  GCC 11.5.0 `-O2`, observed), but the sequential atomic rules take
  their chunk through the scalar `accessOf`, so those nodes would not
  step. R13 therefore also covers them: the inline atomic rules take the
  chunk from the object's size when its type is such an aggregate (an
  access of that many bytes, copied as abstract bytes, as `Red.memcpy`
  copies), so they step as the integer access of the same width would,
  and the lowering is the integer one of that width. That gives the load
  and store; an aggregate exchange's result and a compare-exchange's
  ordinary `expected` access, representation comparison and write-back
  are R13's obligations too, and until it states them those operations
  stay refused. **Until R13 lands,
  `Intake` refuses** an inline atomic operation on an aggregate type, so
  no such program is in the fragment (recorded in 1.4, *Known
  restrictions*). This goes to the coordinator for the `atomics` PR.
- **R14. The sequential compare-exchange reads `*expected` first.**
  `AtomicStep.casOk` and `AtomicStep.casFail` make the ordinary load of
  `*expected` before the atomic access, so that the concurrent phases of
  4.1 compose to their memory transition, fresh ambiguity identifiers
  included. Their single-thread results are unchanged up to that order,
  which C17 does not fix. This goes to the coordinator for a follow-up
  to the `atomics` PR. **Ruled** (coordinator, 2026-12-17): the
  sequential order changes, and no commuting lemma is added. C17
  7.17.7.4 leaves the order open, and under decision 43 GCC 11 settles
  it: it loads `*expected` into `rax` before `lock cmpxchg`, so the new
  order is GCC's. Definedness does not narrow (decision 72): with one
  thread the order is not observable, an invalid operand makes the step
  `wrong` in either order, and 3.3's attribution rule gives the
  verdict. The same follow-up updates
  `docs/C-SEMANTICS.md`'s access-order entry for the compare-exchange
  labels (*Atomics*, the `casFail` and `casOk` orders), which now reads
  atomic first.
  Test (named by the ruling), deferred to the R-item follow-ups of the
  atomics PR: a single-threaded `atomic_compare_exchange_strong` with an
  invalid `*expected` and a valid object is `wrong` under both the old
  and the new order. That checks definedness only; the order itself is
  checked by the phase-composition check (PR C4a), a journal assertion
  that distinguishes the two accesses.

Tests for this section: deferred to the R-item follow-ups of the atomics PR.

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
   `resolveIn_main`, the sequential semantics is unchanged;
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
  ordinary member that is a separate memory location. C3 adds a layout
  function giving, for a bit-field member, the bytes of its run (the
  maximal sequence of adjacent non-zero-width bit-field members, ended
  by a zero-width bit-field or a member that is not a bit-field): **the
  union of its fields' byte spans** (`bfBytes`), not the contiguous
  range from the first to the last, which can include padding bytes that
  no field occupies (`struct { unsigned a : 1; unsigned b : 32; }` puts
  `a` in byte 0 and `b` in bytes 4 to 7). The bit-field rules journal
  those bytes in the race footprint (as a read for a read, and as a read
  and a write for a store; `Mem.BFWrite` itself reads only the field's
  covering bytes). It does not include the whole
  declared storage unit when that unit also covers other memory
  locations (3.14's example). The compiler must not widen a bit-field
  store over another memory location (5.1.2.4 NOTE 19, p37). Section 7.3
  lists this obligation.

Tests for this section: deferred to PR C4a.

### 4.5 Requirements on the frontend

- **R10** (only under decision D13 (b)). `atomic_init(obj, v)`, through
  the public macro of `<stdatomic.h>` as the driver sees it, reaches the
  semantics as an ordinary, non-atomic store of `v` to `*obj` through
  the object's non-atomic type, for every object size. That needs the
  frontend to own the header's definition of the macro (or to keep the
  distinction at preprocessing), not only the `__c11_atomic_init`
  builtin, since GCC 11's header expands `atomic_init` to a relaxed
  store.
- **R11** (subsumed by N1, 1.4). An atomic operation on a `volatile`
  object, or with a `volatile` buffer argument (`out`, `val`, `ret`,
  `expected`, `desired`), judged before conversion to a parameter type
  (N1), is refused whatever path it lowers to, so the
  `libatomic` lowering's loss of the qualifier (`genLoad` passes the
  address as `void *`) is never reached. What intake cannot see, any
  atomic object defined `volatile` only in a foreign component and
  reached through a `void *` (a foreign `volatile _Atomic int` loaded
  inline, a foreign `volatile atomic_flag` by the out-of-line calls), is
  accessed as non-`volatile` with no volatile event, as N1 states (1.4's
  imprecisions).

Tests for this section: deferred to PR C4d.

## 5. The target side: x86-TSO over Kraken

### 5.1 What the SDM says

**On the AMD bench host these are a platform premise.** The source for
the ordering rules below, the locked instructions' total order and
drain, and `mfence` is Intel's SDM, and the bench machine is an AMD
host, for which no recorded source states them (the design's sources
are C17, the SDM, the GCC manual, POSIX and observed behaviour). So
`docs/TRUST.md` records "the host implements the guaranteed atomic
operations and locked-operation atomicity of SDM 11.1.1–11.1.2 and the
x86-TSO properties of SDM 11.2.2–11.2.4 that 5.2 and 5.4 rely on" as a
hardware premise, sourced for Intel and unsourced for AMD, and
the hardware litmus runs (8) check its forbidden outcomes on the bench.
Kraken is sequential: a locked instruction means the same as its
unlocked form (`Instr.regular … lock`, "a single thread cannot observe"
it), and `mfence` is a no-op. For write-back memory, SDM 11.2.2 states, for one
processor: reads are not reordered with other reads; writes are not
reordered with older reads; writes are not reordered with other writes,
except non-temporal moves and string operations (11.2.4.1); reads may
be reordered with older writes to different locations, but not to the
same location; reads and writes are not reordered with I/O, locked or
serializing instructions; reads cannot pass earlier `lfence` and
`mfence`, writes cannot pass earlier `lfence`, `sfence` and `mfence`,
and `mfence` cannot pass earlier reads or writes. For several
processors: each uses the same principles; writes by one processor are
observed in the same order by all; writes from different processors
are not ordered with each other; memory ordering obeys causality
(transitive visibility); any two stores are seen in a consistent order
by processors other than those performing them; and locked
instructions have a total order.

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
  (`Target/Lift.lean`: `Out`, permissions checked, faults kept
  apart from unsupported instructions, all choices quantified). It
  collects every granted data access in order, through the overlay, as
  `Target.OutA` lists them (a hook the step refused contributes no
  span): the read spans from the `require_read_access` hooks and the write spans from the
  `require_write_access` hooks that Kraken's loads and
  `MachineData.store` issue (`Target.OutA`), and reconstructs their
  bytes as the sequential lifting does (`Abi.liftAccesses`), with the
  overlaid memory as the step's input: a read's bytes are those the
  memory holds at that access, after the instruction's own earlier
  writes (a forward two-iteration `rep movsb` from `a` to `a + 1` reads
  at `a + 1` the byte its first iteration wrote), a write's those it
  left, and a byte the lifting cannot determine, on a fault path say,
  stays undetermined, which makes the whole access's payload `none`, its
  address and width kept (a forward `rep movsw` from `a - 2` to `a + 1`
  whose third write faults). So a load forwarded from the buffer is still a
  read access, with the buffered bytes, and a volatile load so forwarded
  makes its event.
  Then:
  - if the instruction is **locked** (`lock` is set, or it is `xchg`
    with a memory operand) or is **`mfence`**, the step is possible only
    with `t`'s buffer empty, and the writes go straight to `mem`. Locked
    instructions are therefore atomic and totally ordered, and nothing
    passes them;
  - otherwise the writes are appended to `t`'s buffer as one group, and
    `mem` is unchanged.

  **Volatile accesses make their events here.** The sequential lifting
  matches `Event.vol` against the memory accesses each machine step
  labels (`Open.memLabel`: those of `Open.Step.exec`, and the accesses an
  instruction made before it faulted, `Open.Step.hwFault`, `guard`,
  `trap`, `unimpl`), instruction by instruction (`Abi.AccsMatch`,
  PLAN.md, *Volatile accesses*): an access is the next volatile event, of
  the same kind, address and bytes (`vol`; a locked `xchg`'s read and
  write match one volatile write, `xchg`), or touches no volatile range
  of the boundary's context (`skip`), or touches one and ends the block
  with `C.Event.forbidden` (`forbidden`). The TSO instruction rule labels
  its accesses the same way, and the concurrent matcher (6.2) extends
  these rules: with the live TLS ranges, below, and with the checked
  exception for recorded inline atomic instructions, which `skip` alone
  would refuse. **The volatile ranges include every live TLS
  instance**: the context's volatile ranges (`Abi.Ctx.volRanges`, from
  `Open.volRangesOf`) are fixed image ranges only, while a
  spawned thread's `volatile _Thread_local` object lives at its `fsBase`
  plus the symbol's offset. The concurrent state keeps, for each live
  thread, the volatile ranges of its TLS instance, added at `spawn` (and
  for the initial thread from `Tso.MainTls`) and removed at `threadEnd`,
  and the check covers them too. **An access that the source treats as
  non-volatile is the exception** (1.4, decision 72): a foreign volatile flag or `_Atomic` object reached through `void *` (1.4, N1) gets no `Event.vol`, though
  its target access touches a volatile range, fixed or live TLS. The
  image records the instructions that lower inline atomic operations,
  the inline flag operations among them, in a table. Such an
  instruction may touch a volatile range with no volatile event. The
  trace matcher erases that access only as the table's entry for its
  PC allows (6.2), not as an ordinary access and not as a volatile event,
  and that a committing instruction's erased accesses are to the span of
  the source step's atomic access (the inline flag lowering's too, an
  atomic store or exchange of the flag's byte; the instruction's own
  accesses, such as the read of an `xchg` implementing a `seq_cst`
  store, are 7.1's) is a simulation obligation of the per-thread
  proof (7.2), not something the matcher sees. **Each entry is
  tied to checked lowering evidence**: the lowering emits the table from
  the atomic node it lowers, with that node's site, and the image
  checker verifies that every entry is the instruction of an inline
  atomic node's lowering (an `AtomicAcc` site) and never of a volatile
  access; the per-thread simulation (7.2), not the matcher, relates the
  committing instruction to that node's step, and a retry loop's sample
  load and a failed internal attempt are 7.1's uncommitted retry
  instructions (the span the RMW would access, checked,
  with no label). A mistaken entry could otherwise erase a genuine
  volatile access and let the trace match another source execution (a
  relaxed flag that decides whether a genuine volatile load runs, with
  the skipped branch as the alternative). Unrecorded instructions keep
  the check. When thread `t`
  executes an instruction whose access matches a volatile event (`vol`),
  the step's access carries the address, width and value that
  `(t, Event.vol …)` is matched by, the value read (through the buffer)
  or written (as it enters the buffer). The source emits the event when the access executes too
  (3.3), and the simulation of 5.3 places a buffered store in the
  source's order at the instruction, not at the drain. So the events
  line up, and a single-threaded race-free volatile load has the same
  trace on both sides.
- **the boundary's own memory accesses go through the buffer.**
  `Open.Step.callOut` reads the return address from the stack, and
  `callIn`, which on `origin/main` runs `EnvMem` and then checks that
  the return slot holds the foreign return address, becomes in the
  concurrent version an explicit buffered write of that slot, checked
  through the calling thread's overlay. Neither is a Kraken instruction or an `EnvOp`. In the
  TSO model they are accesses of the acting thread like any other.
  `callOut` reads through the thread's view memory, so it sees the
  return address that the `call` just pushed, still in the buffer.
  `callIn`'s write of the return slot, and any argument bytes it places
  on the stack, are appended to the thread's buffer, after any older
  write to the same slot. FIFO order then makes the newer value the one
  that survives, and the thread reads it by forwarding. No target step consults the environment's contract: `Tso.lts` is independent of `E` (Part B 2.5 and 6.2's three statements rely on it), and a peer's view of an aggregate's prefill rests on 7.1's drain, not on a guard.
- **drain** (silent). For any thread with a non-empty buffer, an entry
  of its **oldest group** is written to `mem` and removed. A group is
  the writes of one instruction (5.4). Groups drain in FIFO order; an
  ordinary store is a group of one entry, so for it this is "the oldest
  entry". Inside the oldest group, any entry may go first, which is the
  latitude 11.2.4.1 gives a fast-string operation's stores. Buffers are
  FIFO and `mem` is single, so every processor sees one thread's writes
  in one order, and any two stores in one order to every processor other
than their writers (a writer reads its own store by forwarding, 5.1;
SDM 11.2.2).
- **environment.** As in `Open.Step`, per thread, with the operations of
  2.6 interpreted by the mapping of 7.1. An event's `ops` list is
  applied in order, one operation after another, within the one step.
  **An operation that needs an empty buffer first drains the acting
  thread's buffer into `mem`, oldest first, as part of the step.** The
  library code it stands for does the same: its locked instruction or
  `mfence` waits for the buffer to drain. Other threads take no steps
  inside the list. **So a list must be linearisable as one step**: a
  contract groups operations into one list only where no peer can
  observe an interleaving inside it, that is, one locked instruction
  with its drains, a whole-object access (D14), or accesses of the
  acting thread's private storage around one shared access. A
  `libatomic` helper call is one step by premise (below), its
  caller-buffer copies included. Operations that a peer could observe in
  between, such as a foreign call's store of `x` followed by its load of
  `y`, are separate `envStep`s while the call is pending (2.2), so a
  peer can run between them, on both sides alike. A foreign component's
  contract therefore issues each shared access as its own step, except
  a `libatomic` helper reached through an environment-supplied pointer,
  one step by the same premise; a helper a foreign component calls itself is part of that contract's effects (Part B 2.6), outside this premise. C5c
  proves that each grouped list whose instructions the design models
  (a locked instruction and private accesses) linearises to one step
  from the prestate after the drains that precede it, which a peer may
  observe one by one and which are the separate drain transitions; the `libatomic` helpers' one-step shape,
  D14's whole-object accesses and Part B's runtime-internal library
  premises are premises instead (`docs/TRUST.md`).
  - a read reads through the thread's buffer;
  - a non-atomic, relaxed or release write is buffered;
  - a `seq_cst` store, an RMW, a failed compare-exchange
    (`acasFail`) and a `seq_cst` fence need an empty buffer and act on
    `mem`;
  - **`libatomic` operations follow the path the helper takes**, by size
    and alignment, under a premise recorded in `docs/TRUST.md`: **each
    `libatomic` helper call is one atomic step for its C-observable
    effects**, its applicable effects together (for an object-access
    helper, its access to the object and its copies to and from the
    caller's buffers; for a fence or a lock-free query, its fence or its
    answer), applied by one `envStep` of the calling
    thread while the call is pending (as the condition wait's first step
    is, 2.2), with the call's `extRet` applying none; **a process-wide termination
    by another thread (`_Exit`, `abort`, a trap, the final `exit`) inside a
    helper, cutting its grouped effects, is outside the model**. The step keeps the
    store order below and the buffering it permits; the helpers' code is
    not modelled. **The runtime is pinned on its own**, not through the
    compiler, by package and hash in `docs/TRUST.md`, checked by the
    hardware tests. For a named call, intake refuses a statically
    misaligned or wrongly sized operand and a runtime misalignment goes
    `wrong` at a check at the call's entry, before any helper effect and
    before 1.2.9's buffer reads (1.4, N5), so
    every object access a helper makes is on a naturally aligned object
    of 1, 2, 4 or 8 bytes; for a call through an
    environment-supplied pointer that is an execution premise (`docs/TRUST.md`).
    The width and alignment are the **atomic object's** only, at the
    width the helper accesses (one byte for `__atomic_test_and_set_N`,
    below, whatever `N`): the
    caller's buffers (`*val`, `*ret`, `*out`, `*expected`) are copied by
    ordinary accesses under their own requirements. Lock-free queries and
    fences access no object and take neither condition, only the one-step
    premise.
    Such an object takes the **word path**, which C5's
    validation checks. **The sized
    symbols act on their full width `N`**, except
    `__atomic_test_and_set_N`, which reads and writes one byte for every
    `N`, so its footprint and history key are the byte at its address.
    Where the store order matters, the note says so in one sentence per
    helper:
    - **the 1-, 2-, 4- and 8-byte store, exchange, RMW and
      compare-exchange are locked whatever the order**
      (`__atomic_store_4` is an `xchg` even for a relaxed store), so
      they drain, unlike the units' inline relaxed and release stores
      (7.1). A load is a plain `mov` with no drain;
    - **the generic exact-width exchange (`__atomic_exchange` on a
      1-, 2-, 4- or 8-byte object) writes `*ret` after its locked
      operation**, whatever the C order, so the result can still be
      buffered at return (the sized `__atomic_exchange_4` returns it in
      `%eax`);
    - **a failed compare-exchange (generic or sized) reads `*expected`
      before its locked comparison and writes it back after**, so the
      write-back is checked with the post-comparison clock (3.3) and can
      still be buffered at return.

    **Mappings are page-granular.** `Open.Ops.alloc` does not
    change mappings: it requires the allocation's bytes to be mapped
    already and updates only the heap
    (`VerifiedCCSpec/Target/X64/Open.lean`). What maps or unmaps bytes
    is `Open.Scribble`, which can do so at byte granularity, while the
    kernel maps whole pages. Permissions are not state: write permission
    comes from the fixed image, so a reprotection of bytes that stay
    mapped (`mprotect`) is outside the model. So the target model keeps
    an invariant that mappings are **page-granular** (the environment
    maps whole pages, as `mmap` does), and the premise that no two virtual bytes the model sees alias the same writable storage (a page mapped twice with `MAP_SHARED` is outside the model, since a store drains to one virtual address; 7.17.5p2's multiple mappings are not modelled); all are recorded in
    `docs/TRUST.md` with the kernel premises. The invariant holds initially by the
    statements' premise `Tso.PageMapped s₀` (6.2), and the preservation
    obligation falls on `Open.Scribble` steps, the only environment
    transitions that change mappings; allocation bookkeeping leaves them
    alone;
    - the primitive `afence` does nothing for `relaxed`, `acquire`,
    `release` and `acq_rel` (the out-of-line `atomic_thread_fence` drains for every
    order, as the pinned `libatomic` does, `docs/SOURCES.md`, and its
    Part B contract says so);
  - **`syncRel k` is buffered**: it appends a release marker to the
    thread's buffer, and the release becomes acquirable on the target
    when the marker drains. `syncAcq k R` needs every release in `R`
    made by **another** thread to have drained, and does not drain the
    acting thread's buffer. The acting thread's own releases in `R` need
    not have drained: they add nothing that program order does not
    already give, and its own buffer is forwarded to it. An in-place
    `realloc` acquires, per byte of its new region, every release not
    yet consumed by an allocation (2.2), retained bytes included, so it
    acquires an earlier in-place `realloc`'s release; it publishes its
    own releases last, so it never acquires its own new markers. When
    such a release was the same thread's, its markers may still be
    pending, and the rule above lets the acquire proceed
    without a drain. Since buffers are FIFO, the stores a thread made
    before a release are in `mem` by the time any thread acquires it.
    The source's `R` is the target's, so the two agree. A library
    operation that is a barrier says so with `drain` (2.2), which drains
    the buffer and does nothing else;
  - a deallocation or allocation is ordinary bookkeeping plus the
    allocator's channels, with no drain (glibc's `free` can be plain
    stores). A thread's own pending stores to a region it frees stay in
    its buffer in FIFO order. A later reuse of the region by the same
    thread sees them first and overwrites them. **`calloc`'s zeroing is
    ordinary stores of the acting thread through its buffer**, queued
    behind those pending stores (glibc zeroes a reused chunk with
    `memset`), not part of the allocation's bookkeeping, so the old
    stores drain first and the zeros win (7.22.3.2p2). **On the source
    the zeroing of a unit's `calloc` is journalled with origin `prog`**
    (a foreign component's own `calloc` zeroes with origin `env`): it is the
    initialisation of the program's new object that 7.22.3.2p2 makes
    part of the allocation, not memory the environment reaches on its
    own (3.3's attribution rule charges a race with it).
    A reuse by another thread acquires the free's buffered release
    markers, so it comes after they, and the stores before them, have
    drained;
  - **an operation that removes a mapping** (`munmap`, or a `free` that
    returns memory to the kernel) drains the acting thread's buffer
    first. That is a premise about the kernel, recorded in
    `docs/TRUST.md`: the unmapping call drains the acting thread's whole
    buffer, not only its stores to the page.

  The source's `envTop` (2.1) has a target counterpart: a thread with
  no pending call and the environment in control may take
  `Event.envStep ops`, interpreted as above.

  `spawn` drains the creating thread's buffer (2.2) and adds a thread
  with an empty buffer and the registers the environment gives, checked
  as in 2.4. **`threadEnd` appends its release marker (2.2), then drains
  the ending thread's whole buffer, marker included**, and only then
  removes the thread. So the end release is acquirable when the thread
  is gone, and the stores before it are in `mem`. The SDM does not make
  entering the kernel serializing (11.3 lists `IRET`, which a
  terminating thread need not execute), so this is not derived from the
  SDM. It is a premise about the thread library and the kernel: a
  thread's end drains its buffer before its `threadEnd` (Part B's
  platform premises in `docs/TRUST.md`), which every later reader relies
  on, joined or not. The join protocol (a locked instruction or a futex
  wake) is what gives the join edge of 7.26.5.6p2 on top of that. The thread's state is removed only then, except for the
  last thread (below).

  **Exit processing on the target.** When the last thread ends, the
  state keeps it as an **exiting** thread: its identifier, its stack
  region, an empty buffer, nothing pending, and **only the
  library-private part of its TLS area** (2.4) (its memory-model state,
  the clock, views, `acqPend` and frontier, belongs to the source
  machine, which keeps it across `threadEnd`, 2.1; the simulation
  carries it forward, and the TSO state has none): the C thread-local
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
  that `atexit` handlers run without the last thread's TLS (D2). That is
  the target's counterpart of the source's exit processing (2.1). From
  it, the environment may call in the `atexit` handlers on that thread,
  as `callIn` with a fresh stack pointer in its stack. A handler may end
  the process itself (`_Exit`, `abort`), as on any thread. An `exit`
  call or a return from `main` with other threads live is the same on
  the target: the call stays pending on its thread while the handlers
  run, the other threads keep their steps, and `Event.exit` halts them
  all. Only when every handler has returned, and the runtime's stream
  cleanup has completed (a premise, `docs/TRUST.md`), does the environment
  perform `Event.exit s ops`, which halts, with `s` **the requested
  status**: the argument of `exit`, the value `main` returned
  (5.1.2.2.3, 7.22.4.4p5), or 0 when the last thread ended (7.26.5.5p5:
  as if `exit(EXIT_SUCCESS)`). A race-free program that registers a
  handler and ends its last thread with `thrd_exit` runs the handler on
  both sides. The environment's atomic operations have the mapping's
  effects and ordering on the hardware (GCC's code, section 7.1, is one
  implementation that does); `docs/TRUST.md` records that as a premise.

Each rule corresponds to one or more items of 5.1. The note in
`docs/TARGET-SEMANTICS.md` will give the correspondence item by item.

Tests for this section: deferred to PR C5 and C5b.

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
  records this with the single-copy atomicity premise below. The pinned Kraken (`775e797c4`) steps a `rep` string instruction as
  one instruction (`MachineData.repString` builds the whole repeat in
  one `Effects` tree), so the group is that instruction.
- **Non-temporal stores, `clflush`, write-combining memory and
  `sfence`/`lfence` as ordering devices**: the compiler emits none of
  these on the paths the theorem covers. The model treats non-temporal
  moves as unsupported (`unsupported`, a stuck state that
  `ConcNoStuckStatement` rules out except after a source prefix that goes
  `wrong` or `envBad`).
- **Single-copy atomicity** (decision D7). The model performs every
  access in one step, so it treats every access as indivisible. SDM
  11.1.1 guarantees that for naturally aligned accesses of up to 8
  bytes, unaligned 16-, 32- and 64-bit ones within a cache line, locked instructions
  (11.1.2). An access split across cache lines, or a wider plain access
  (SSE, `rep movs`), may be split on the hardware, and the split is observable only to a
  concurrent conflicting access. Such an access corresponds to a source race,
  which 3.3's attribution rule charges (a library `memcpy` into a
  caller's buffer has origin `prog`, 2.6), so the guarantee does not
  depend on the split. The difference is recorded in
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

Kraken's sequential step already gives everything the TSO wrapper needs:
every data access goes through `MachineData.load`/`store`, which issue
`require_read_access`/`require_write_access` with the exact span before
touching `dmem`; the `lock` flag is on `Instr.regular`; `xchg` and
`mfence` are separate operations. So **the model is defined in this
repository, over the unchanged fork** (D5):
`VerifiedCCSpec/Target/X64/Tso.lean`, beside `Open.lean`, over the
target-neutral lifting `VerifiedCCSpec/Target/Lift.lean`,
documented in `docs/TARGET-SEMANTICS.md`. This fits `lean-verified-asm`'s
PLAN ("a concurrency model such as x86-TSO is out of scope" there), and
PLAN.md's "built on the Kraken fork" is reworded to "built on the Kraken
fork's semantics".

The model's correctness rests on a **footprint theorem** about Kraken's
step, **as the lifting interprets it**. The raw `Effects` tree does not
preserve the mapping (`nonmem_load` and `nonmem_store` take a
replacement `DataMem`); the lifting's `Out` interpreter
(`Target/Lift.lean`) ends those branches in a fault, so the theorem
is stated over the `Out` outcomes, successful and failing, with
`nonmem_*` terminal; the conclusions about final memory are for the
successful ones; a failing one caused by a memory access identifies its
failing attempt by the hook or address it stopped at, distinct from the
completed accesses, and a non-memory fault (`OutA.divide` for an `idiv`
on `INT_MIN / -1`, and the like) keeps its fault kind and the accesses
before it, with no failing attempt.
Kraken's memory is partial, and `MachineData.store` probes its
destination with `Mem.loadInt` after issuing `require_write_access`, so
the outcome depends on which bytes are mapped, in the written spans too.
The theorem says:
- the final `dmem` has the same domain as the initial one, and differs
  from it only at bytes inside the `require_write_access` spans the step
  issued;
- if two memories agree on the domain at the bytes of every read and
  write span, a failing outcome's first rejected span included, and on
  the contents at the bytes of every completed read span, then,
  **for corresponding resolutions of the step's nondeterministic choices**
  (`Effects.undefined`, an undefined flag's value), the step issues the
  same hooks and has the same outcome, up to the memory. The final memories then agree on the bytes of the write spans
  and are unchanged elsewhere;
- every read and every write is announced before it is made, on a
  failing path too, where the reads announced before the failure are the
  ones the simulation uses.

For the view memory of 5.2, the overlay is defined on `mem`'s domain
only (a buffered byte overrides `mem` where `mem` is mapped and is
ignored elsewhere), so the two have the same domain by definition.
Mappings change only through `Open.Scribble` and never alias writable storage (5.2); allocation and
deallocation leave the mapped domain unchanged. **The C lifetime and
the target mapping are kept apart**:
- **a thread's own pending stores** to a region it frees stay in its
  buffer in FIFO order and drain harmlessly while the region stays
  mapped. A reuse on the same thread is later in the same FIFO; a reuse
  on another thread acquires the free's release markers, which drain
  after those stores. An unmapping drains the unmapping thread's buffer
  first (5.2), and **an unmapping by another thread finds the page
  quiet**: `Open.Scribble` unmaps a page only when no live allocation
  or reservation remains on it and no other thread's buffer holds a
  store to it (the allocator's silent writes after a `free`, Part B
  2.4, among them), a target premise on the pinned allocator
  (`docs/TRUST.md`), since the source has no evidence of a silent write
  and so no `envWrong` to give; C17 gives an unmapping no edge
  (7.22.3p2 orders only a later allocation). No pending store
  of a race-free program is discarded;
- **another thread's pending stores** to the region do not happen
  before the deallocation: on x86-TSO a store that happens before an
  operation of another thread has reached memory by then (C7a,
  `Tso.hb_drained`). The deallocation is an access to the whole region
  (2.6), so the source already has that pair (1.2.10, 3.3's attribution
  rule).
  The same holds for every end of a lifetime (1.2.10): a return or block
  exit, and `threadEnd`, after which its stack and TLS area may be given
  to a new thread;
- the target model is still total there: a drain of a byte that is no
  longer mapped is discarded, and one into a region mapped again writes
  into it, an arbitrary model continuation. Both happen only after the source has
  gone `wrong` or `envWrong`, or where the premise above fails, so the refinement does not constrain them;
  after `envWrong` the safety proof is excused by the environment's
  violation, not by program undefined behaviour.

The C lifetime change (the block dies, 7.22.3.3p2) is the source's;
whether the environment unmaps the pages is the target's, and the
contract of `free` says the memory may stay mapped.

For the trusted model the footprint theorem is a fact the definition
relies on: if Kraken wrote a byte without announcing it, the model would lose
the write (5.2 builds its writes from the announced spans), so the
theorem shows they are the interpreter's whole memory effect. It should be proved
where Kraken's semantics lives (section 11 drafts the request to
`lean-verified-asm`). Until it lands, PR C5 checks the property per
instruction on the instructions the compiler emits (a proved lemma in
this repository, by cases), and the model does not wait for it.

Tests for this section: deferred to PR C5 and C5b.

## 6. The theorems

### 6.1 The existing statements stay, with their scope stated

`RefinesStatement`, `NoStuckStatement` and `SafeStatement` relate
`Open.lts`, a single machine state, to `C.openLTS`, a single thread.
They remain true and useful for executions in which the process has one
thread, each over its own sequential machine and `C.EnvSpec`; 2.5's
lift governs only the reuse of sequential contracts inside the
concurrent semantics (the r144 ruling). With a `thrd_create` among the external calls, the sequential
semantics treats it as an opaque call under its sequential contract,
and the sequential target model has no second processor. So the
statements say nothing about real executions once a second thread
exists, except a thread the units cannot observe, which
`docs/C-SEMANTICS.md` (*Restrictions*, 16) lets the environment start
unannounced. `docs/TRUST.md` and the module documentation of
`Correctness.lean` say so, with that exception, in PR C6. **Their proved instantiations bind the sequential compiler profile**: a unit compiled under the concurrency profile (a `_Thread_local` object, which only that profile admits) is covered by 6.2's statements only, even in a one-thread execution, since the sequential hypotheses lack 6.2's TLS placement check and `fsBase` call-boundary invariant (a sequential `callIn` may pick any `fsBase`). C6 keeps the concurrency profile out of `Opts`: it is a second compiler entry with its own options, which the sequential `Compiler` (`Opts → Ast.Program → …`) and `Compile.compileObj` cannot select, so the existing statements and their instances (`Main/Theorems.lean`), the totality theorems' included, keep their text and stay true of the sequential entry, which accepts units the concurrency profile's gates refuse (a `puts` call, 2.6). `TotalStatement` quantifies over every `Opts` with `TagOk` alone, so a selector in `Opts` would falsify both totality theorems unless their statements changed. C6 extends the checked compiler-to-driver connection (`scripts/CheckStatementType.lean`, `scripts/main-compiler.txt`) to the driver's dispatch between the two entries, each theorem bound to its entry, and states the split in `Correctness.lean`'s module documentation and `docs/TRUST.md`. **C6 inherits the dispatch obligation** (the round-161 ruling): the driver's dispatch must make it impossible for a unit to be compiled by the concurrency entry yet certified by a sequential statement, or the reverse, and the extension of `scripts/main-compiler.txt` must show that. **Milestones**: milestone 9 supplies the TLS lowering and its sequential checks, while the first verified driver admission of a `_Thread_local` unit, even one-threaded, is the concurrency entry's (C6 for validation, C9 for users); PLAN.md's milestone-9 TLS slice therefore delivers only the lowering and its sequential checks, and the two-thread TLS exit tests run in milestone 10 through the concurrency entry, as PLAN.md's dated milestone-9 note records (#499, Kim's ledger-90 ruling). **The proposal is not to change
their statements in this milestone, and to keep them** (decision D4).
They are not corollaries of the concurrent ones. Forbidding `spawn` does
not make the two source semantics equal: the concurrent machine has
undefined behaviour the sequential one lacks (a named helper call with an invalid runtime order, which the concurrent contract makes `wrong`, 2.6, and the sequential generic contract leaves unchecked), and a `wrong` state excuses the target. The `atexit` handlers
that reach the last thread's TLS (2.1) are a different case: the TLS
PR's sequential semantics already ends the initial thread before
process exit with `EnvOp.threadExit`, which is `envBad`, while
`Open.Ops` cannot emit `threadExit`, so a real last-thread `thrd_exit`
has no sequential target trace at all: that execution is outside the
sequential target model (`docs/C-SEMANTICS.md`), while the concurrent
machine runs the handlers and goes `wrong` only at a handler's access
to the retired TLS. So the sequential theorem says nothing about it,
and the concurrent theorem constrains it. The invalid-order case goes the other way. So for single-threaded programs neither
theorem implies the other.
A corollary would need to relate the two semantics and their contracts on the single-threaded fragment, not only exclude those cases, and
it would be weaker than what is already proved. The two families state
different things about different semantics, so keeping both is not a
compatibility shim. What can be shared is the proof: the sequential
simulation proofs are the per-thread part of 7.2.

### 6.2 The concurrency statements

New file `VerifiedCCSpec/ConcCorrectness.lean`, whose statements inherit the
existing statements' premises, add the concurrency premises listed
below (`AsmFree` among them), and use the concurrent semantics on both
sides:

```lean
namespace VerifiedCC.Main
/-- The initial states of the concurrent source for the loaded image:
one thread (thread 0) in the state `ImageStart` gives for ordinary
symbols, with the initial thread's TLS instances (`Linked.mainTls`)
**placed by the template offset**: a thread-local symbol, a foreign
one included, has its instance at `s₀.fsBase + offset`, holding on
the source the abstract initial value `InitMem` gives it (pointer
fragments included, 6.6p9), whose representation is the template's
initial bytes on the target, in place of `ImageMem`'s
`Open.addrNat` placement, which `Tso.MainTls` checks (6.2.4p4; a foreign
thread-local's initial pointer to or just past a foreign private object is an
integer of no provenance, as `ImageStart` makes a foreign data pointer,
here and at every `spawn`, and an execution in which a unit's use of one has another outcome
than C17 gives the original pointer (such as an access through it, arithmetic on it, a same-object comparison or a library contract's read through it, or, once the block it normalises to has died, an equality or null test; docs/C-SEMANTICS.md, `c17-154`) is outside the C17 guarantee by a premise of `docs/TRUST.md`; the refinement and no-stuck statements keep their meaning for the source model there, in which such a use is `wrong` or has another result, and the safe corollary still asks the source to be safe), **the checked TLS template's
symbol-to-offset map** (`L.tlsTemplate`, kept in the state for every
later `spawn`, 2.3), no histories (every location starts with its
implicit initial entry, 3.2), empty race records and channels, and the
empty trace. -/ def ConcImageStart (T : Target) (units : List (Opts ×
Ast.Program)) (L : Link.Linked) (s₀ : MachineState) (c : C.Conc.CState ×
List C.Conc.TEvent) : Prop := ….

/-- **The concurrency theorem (refinement), its statement.** Every
behaviour of the loaded image under x86-TSO, with any number of threads
the environment creates, is permitted by a behaviour of the concurrent C
semantics of the source units. A data race of the units is undefined
behaviour of the source (5.1.2.4p35), so it is covered by the version
with undefined behaviour: after a prefix at which some source execution
races, the target is unconstrained. -/ def ConcRefinesAt (T : Target)
(compile : Compiler) : Prop := ∀ (E : C.Conc.EnvSpec) (units : List
(Opts × Ast.Program)) (sites : HelperSites) (bases : List (List Nat))
(foreign : List Link.Component) (envRet : Label) (L : Link.Linked) (st :
Link.Linked.Stack) (s₀ : MachineState) (tls : Tso.TlsArea),
LinkedFromSites compile units sites bases foreign envRet L → (srcOf T
units).WF → Conc.LinkLoaded L st (ifaceOf T units) s₀ → Tso.MainTls L st
s₀ tls → Tso.PageMapped L st tls s₀ → E.LibatomicOK units L → E.PreLocal → AsmFree units → HelperRefsOK sites
units L → (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x)
→ ∃ c₀, ConcImageStart T units L s₀ c₀ ∧ Refines (LTS.eraseSnap (Tso.lts (Tso.image
L.tlsTemplate (Open.image L st (ifaceOf T units)) (Tso.sitePCs L
sites)))) (Tso.init s₀ st tls) (LTS.eraseSnap (C.Conc.lts (srcOf T units) sites E)) c₀.

/-- **No unexpected stuck states, concurrent.** As `NoStuckStatement`.
-/ def ConcNoStuckAt (T : Target) (compile : Compiler) : Prop := ∀ E
units sites bases foreign envRet L st s₀ tls, LinkedFromSites compile
units sites bases foreign envRet L → (srcOf T units).WF →
Conc.LinkLoaded L st (ifaceOf T units) s₀ → Tso.MainTls L st s₀ tls →
Tso.PageMapped L st tls s₀ → E.LibatomicOK units L → E.PreLocal → AsmFree units → HelperRefsOK sites units L
→ (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) → (∀ u
∈ units, Intake u.2) → ∃ c₀, ConcImageStart T units L s₀ c₀ ∧ ∀ bt,
Behaves (LTS.eraseSnap (Tso.lts (Tso.image L.tlsTemplate (Open.image L st (ifaceOf T
units)) (Tso.sitePCs L sites)))) (Tso.init s₀ st tls) bt → ∃ bs, Behaves
(LTS.eraseSnap (C.Conc.lts (srcOf T units) sites E)) c₀ bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠
.stuck tr.

/-- **The theorem for data-race-free programs** (PLAN.md,
*Concurrency*). If no source execution from an initial state matching
the image reaches undefined behaviour (`Sem.Safe`: in particular, no
execution has a data race of the program, `C.Conc.RaceFree`), every
machine behaviour is a source behaviour, or extends a prefix after which
the environment broke its contract (a race of the environment's among
them), or is a stack-exhaustion fault after a source trace prefix. -/
def ConcSafeAt (T : Target) (compile : Compiler) : Prop := ∀ E units
sites bases foreign envRet L st s₀ tls, LinkedFromSites compile units
sites bases foreign envRet L → (srcOf T units).WF → Conc.LinkLoaded L st
(ifaceOf T units) s₀ → Tso.MainTls L st s₀ tls → Tso.PageMapped L st tls
s₀ → E.LibatomicOK units L → E.PreLocal → AsmFree units → HelperRefsOK sites units L → (∀ x, Open.footprint L
st (ifaceOf T units) x → E.imageArea x) → (∀ c₀, ConcImageStart T units
L s₀ c₀ → Safe (C.Conc.lts (srcOf T units) sites E) c₀) → ∃ c₀,
ConcImageStart T units L s₀ c₀ ∧ ∀ bt, Behaves (LTS.eraseSnap (Tso.lts (Tso.image
L.tlsTemplate (Open.image L st (ifaceOf T units)) (Tso.sitePCs L
sites)))) (Tso.init s₀ st tls) bt → ∃ bs, Behaves (LTS.eraseSnap (C.Conc.lts (srcOf T
units) sites E)) c₀ bs ∧ (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix
tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr).

/-- The statements for x86-64 Linux, at the C-level target of the x86-64
instance, as `RefinesStatement` is `RefinesAt Target.x86_64_linux`. -/
def ConcRefinesStatement (compile : Compiler) : Prop := ConcRefinesAt Target.x86_64_linux compile
def ConcNoStuckStatement (compile : Compiler) : Prop := ConcNoStuckAt Target.x86_64_linux compile
def ConcSafeStatement (compile : Compiler) : Prop := ConcSafeAt Target.x86_64_linux compile
```

The sketches bind the C-level target `T` once, for `srcOf`, `ifaceOf`
and `ConcImageStart` alike, as the current `RefinesAt` does (`srcOf T`,
`ifaceOf T` and `ImageStart T` on `origin/main`).

`C.Conc.lts L sites E : LTS (CState × List TEvent) TEvent` is the machine of
section 3. Its `ub` states are `wrong`, which includes the units' races;
`envBad` is `envWrong`, which includes the environment's races.
`C.Conc.RaceFree` is defined separately, so that the documentation can
state the DRF reading: no execution reaches a step at which **a race
between two accesses of origin `prog`** is found (3.2, 3.3), that is,
every access 2.6 gives origin `prog`: the units' own, the accesses
calls make through the units' arguments, and its library-state
exceptions (`errno`, by 2.3's origin rule, private or shared;
`tmpnam(NULL)`'s static buffer). Such a step goes to `wrong`.
A race in which either access has origin `env` is not counted; the
step's verdict is 3.3's attribution rule's, so `ConcSafeAt` never
excuses the program's own failure. `Safe` implies
`RaceFree` so defined: `Safe` excludes every execution that reaches
`wrong`. So `ConcSafeStatement` is the theorem for programs whose units
are data-race-free and otherwise free of undefined behaviour, in every
environment that keeps its contracts, including race-freedom on its own
side.

`ConcRefinesAt` and `ConcSafeAt` take no `Intake` hypothesis, as the
sequential refinement does not: `LinkedFromSites` holds only of units
`compile` accepted, and C6 puts 2.2's and 2.6's refusals in the
`Intake` that `compile` decides (the refusals the driver makes before
elaboration, 2.6, are a driver premise of these statements, not
established by them);
`ConcNoStuckAt` takes it for the source's progress, as
`NoStuckStatement` does.

`AsmFree units` (no `asm` statement in any unit) is the pre-support
hypothesis of 7.2, until milestone 9's target assembly transitions land;
then it is dropped from the refinement statements, but the C17 corollary keeps it until an `asm` block's contract effects (`asmStep`, `asmRet`, 7.2) have a replay with C17 witnesses of their own, as a foreign call's has below. **Every unit is compiled under the concurrency profile**: C6 states the three statements with that check on every unit as a hypothesis (each unit compiled by the concurrency entry, 6.1; the sketches above elide it), so each unit passed the concurrency `Intake` (`Intake u.2` in `ConcNoStuckAt` is that variant), and a mixed-profile link, or a direct AST client that has not applied that `Intake`, is outside them. The binding of the named sized helpers, fences,
flag functions and queries to the pinned `libatomic` is `docs/TRUST.md`'s
link premise, which the statements assume and do not check (it is what
makes `Tso.lts`'s helper steps the pinned helpers'; no hypothesis
carries it); only the
four generic helpers' references are checked against their recorded binding (`HelperRefsOK`), while that the recorded address is the pinned `libatomic`'s definition is the same link premise; the premise
is used where 7.2 maps a real execution into `Tso.lts`. Beyond
`LibatomicOK`, no premise fixes `E`'s thread-library contracts: the
refinement statements hold for whatever contracts `E` gives, and only
the C17 corollary needs C4c's (its witnesses, below). The statements also take `C.Conc.EnvSpec.PreLocal E` (Part A 4.1:
each `Contract.pre` answers the same on memories that differ only in
bytes, liveness or bookkeeping another thread can change; a contract
that needs such state uses a checked operation instead) and
`C.Conc.EnvSpec.LibatomicOK E units L`, indexed by the image because
the set of named calls it constrains is computed from the units and
the link: `E`'s contracts
for the `libatomic` entry points **that the linked units can reach by a
named call** are those of PR C4c (an image whose units name none, one
calling only `malloc` say, meets it with any contracts), with their order
and alignment preconditions (2.6). **They include the out-of-line
fences** (7.1.4p1 lets a program suppress the macro): the pinned
`libatomic` exports `atomic_thread_fence` (a drain for every order) and
`atomic_signal_fence` (a bare return), whose contracts are `drain` then
`afence o`, and nothing, so the call keeps the C17 fence edge rather
than falling to `Contract.any`. **The out-of-line `atomic_flag`
functions too** (7.17.8): the test-and-set functions are an `armw` of
the flag byte with the given order (`seq_cst` for the non-explicit
ones), **returning the byte that their own `armw` read** (7.17.8.1p3,
so two concurrent calls on a clear flag cannot both return false), and **the clear functions are an `astore` of `0` marked locked**
(`astore … (locked := true)`, C2e): a store in the modification order on
the source, and on the target the pinned `xchg`, which needs an empty
buffer and writes `mem` directly (5.2), so the clear is not left
buffered (a buffered clear would allow an outcome the pinned runtime
forbids). **The clears check their own order rule** (7.17.8.2p2):
`acquire` and `acq_rel` are `wrong`, and `consume` is taken as
`relaxed`; as a store, the clear does not continue another thread's
release sequence (5.1.2.4p10). **N1 covers them too** (a call whose
argument, before conversion, points to a `volatile`-qualified
`atomic_flag` is refused), and **their address may not be taken** (any use other than as a direct callee is refused).
**Until R13 gives `atomic_flag` objects a layout** (1.4's aggregate
refusal, which `atomic_flag`, an `_Atomic struct` in GCC 11's header,
falls under), a unit has no flag object of its own, so these contracts
apply to a unit's call on a foreign flag reached through a pointer; they
apply unchanged to the units' own flags once that refusal lifts.
**A pointer that the environment supplies** to one of these functions,
or to any other `libatomic` entry point (a foreign factory's return
value, or `dlsym`'s), is outside these checks and contracts: a call
through it is an **ordinary foreign call** at an environment-supplied
address, under the generic foreign-call contract and the one-step premise, never `wrong` for its object accesses, within the execution premise of the atomic object's width and alignment that `docs/TRUST.md` states for this path (5.2), which a generic helper's object of another size is outside. **The
boundary matches by address on both sides**: C4c gives the ordinary
foreign-call boundary an address form, in which the target's call to an
address outside the units' code is a call-out at that address, matched
against the source call's address in place of the name. **This path
needs decision 50:b's switch** (raw registers in `callOut` and
`extRet`), so it lands after ABI-MATCH's PR C (section 9). **The object
accesses of such a call have origin `env`** (the `libatomic` one-step premise, `docs/TRUST.md`); only its copies to and from
the unit's buffers (`*out`, `*val`, `*ret`, `*expected`, `*desired`) have origin
`prog`. So a race between two such calls' object accesses is the
environment's (`envWrong`), never the program's undefined behaviour
(6.2), while a caller buffer's accesses are the program's, attributed
by 3.3's rule. 1.2.13's checks do not apply, since the unit performs no
atomic; a foreign `volatile` flag passed to such a call gets no
`Event.vol` (N1). These are the coordinator's rulings.
Tests: deferred to PR C6.

**Dispatch for generated calls sees the site on both sides**: the call
event carries `site : Option SiteId`, the recorded site (`none` for a
call at no recorded site), and the pending-call state keeps it on both
sides until the return. The source sets it from the elaborated unit,
where the call is at a site in `sites` (6.2), and the target from the
image, where the calling instruction's PC is that recorded site (the
relocation `compile` checked against `sites`); the target records that
PC and the instruction's form in the pending-call state when the `call`
executes, and `callOut`, taken at the external entry (a PLT entry
included), reads them from there; an external tail call (a `jmp` to an
external entry) is disabled in the concurrency profile until carrying
this metadata through one is an obligation. **The call event also records whether
the call is direct**, by **the predicate lowering uses**: the callee is
the decay of a named global function (`.conv .functionDecay (.var
(.global f))`, `Lower.lean`'s `.call` case), emitted as a direct `call`;
any other callee, `(*p)` included (6.5.3.2p4), is an indirect `call`.
The source applies that predicate and the target reads the instruction
form, and `AbiMatch` compares them. Only a direct call to a named entry
point gets that entry point's contract. **A unit cannot take the address
of any of them**: `Intake` extends the flag functions' rule above to the
fences, the sized helpers, the lock-free queries and the generic
helpers, **on the resolved assembler symbol** (as 1.2.13's check is), so
an `__asm__` alias is covered too; otherwise a unit's own indirect call
to `atomic_thread_fence` would lose its fence. It is a completeness gap,
listed in `docs/COMPLETENESS.md`. So an indirect call that reaches one
of them goes through an environment-supplied pointer and is an ordinary
foreign call, even when the resolver returns the address the image binds
for the named form. The one-step `libatomic` premise (`docs/TRUST.md`)
is about the helper, not the call form, so it covers such an indirect
call under the generic contract too. **The site requirement is for the
four generic symbols only** (`__atomic_load`, `__atomic_store`,
`__atomic_exchange`, `__atomic_compare_exchange`): only a call to one of
them with a site gets the helper contract and its `LibatomicOK`
constraint. The sized helpers, the lock-free query, the flag functions
and the fences select their contracts by symbol, at a recorded site or
not, so a direct `(atomic_thread_fence)(memory_order_release)` keeps its
release edge. The site does not choose a history: the key is the span
(block, offset, width; 1.2.6), which the arguments give. `AbiMatch`
compares the site like any other argument. **A `volatile` atomic
object defined only in a foreign component** and reached at a
`libatomic` entry point is an ordinary atomic access with no
`Event.vol` (N1). Tests: deferred to PR C6.
- `(atomic_flag_clear)(&f)` and `(atomic_flag_test_and_set)(&f)` on a
  `volatile atomic_flag f` of a unit are refused by `Intake` (N1);
- the same calls on a foreign `volatile atomic_flag` reached through a
  `void *` are defined, with no `Event.vol`;
- `union { _Atomic int x; int i; }` in a unit is refused by `Intake`
  (N2).

**The lock-free query**, `__atomic_is_lock_free(size, ptr)`, which the
frontend emits when it cannot fold the question, makes no memory
operation and returns the pinned runtime's answer, a function of the
size and of the address (its offset within an aligned helper word, not
only its alignment), so repeated queries agree; it never dereferences
the pointer, so a typed null is a valid argument (7.17.5.1, footnote
260). The query makes no access, so it is not refused, though N5
refuses every atomic operation on an object it reports not lock-free.
**The raw size query is a GNU contract**, recorded in `docs/TRUST.md`
by C6, as the semantics follows the runtime: for sizes 3, 5, 6 and 7
the answer is address-sensitive, which no admitted C17 atomic type
reaches (size 0, which no object type has, gets the
runtime's answer, true on the pinned query, under the raw-builtin rule
below) (above 8 the pinned query
returns false unconditionally). **A departure from 7.17.5.1p3**
("consistent for all pointers of the same type") arises for typed
queries only **once R13 admits atomic
aggregates** (until then they are refused, 1.4), an `_Atomic` aggregate formed
before its base type was complete keeps the base alignment in GCC 11
(and the pinned frontend), size 8 with alignment 4 say,
so it is address-sensitive too. Otherwise, for sizes 1, 2, 4 and
8, GCC raises the `_Atomic` type's alignment to its size and every
object gets the same answer. The raw GNU builtin on a pointer that is
not naturally aligned (the helper width's alignment, not the type's) is address-sensitive as well; such a pointer
cannot point to an `_Atomic` object whose type has that alignment (6.3.2.3p7), so this is a GNU
contract outside C17, and the contract returns the runtime's answer.
Without `LibatomicOK`, `E` could give those entry points
`Contract.any`. Tests: deferred to PR C6.

**`Tso.MainTls L st s₀ tls`** is the initial thread's counterpart of the
`spawn` checks (2.4), which `Open.LinkLoaded` does not give: the initial
thread's TLS area is mapped and writable, disjoint from the image, the
stack and the guard, lies below `Mem.addrBound` and above the null page
(the same address-range check as a spawned thread's, so no thread-local
object is at address zero), holds each thread-local symbol's initial
image at its offset from `s₀`'s `fsBase` with the symbol's alignment, holds zero in the private `errno` slot (2.3), aligned for an `int`,
holds `fsBase` itself in the word at `fsBase` (`%fs:0`, 2.4; the spawn layout check requires the same),
and is reserved for the thread's lifetime. **The TLS area is a concrete
layout, `tls : Tso.TlsArea`**, passed both to the check and to
`Tso.init s₀ st tls`, which also receives the checked stack `st`, so the
initial thread's `stack` field (5.2) is the region `Open.LinkLoaded`
checked; both are reserved for the later operations (2.4). It is a
loader assumption, which C6 lists in `docs/TRUST.md` with `Open.LinkLoaded`.
Tests: deferred to PR C6.

**`Tso.PageMapped L st tls s₀`** (written `Tso.PageMapped s₀` below)
establishes 5.2's page-granularity invariant at the start: every
4096-byte page is wholly unmapped in `s₀` or wholly mapped with one set
of permissions, and **no page holds both a writable byte and a
read-only one**, judged on the original byte permissions **before
rounding**. It takes the linked layout `L` (every piece's extent and
permissions, opaque foreign pieces included, which `Open.image` omits),
and **counts the stack (`st`) and the TLS area (`tls`) as writable
bytes**, since `Open.LinkLoaded` admits a stack top just below `.rodata`
on the same page. It also requires the initial thread's guard to be as 2.4 requires a spawned one's: unmapped, at least one page and directly below the stack (`Open.LinkLoaded` alone admits an empty one). **The concurrent target checks permissions per page**:
`Tso.image` rounds `Open.image`'s byte-exact permissions to pages, a
page being writable only if every mapped byte of it is, as the kernel
maps it, and the three statements run the TSO model on the rounded image
of the same checked image (`Tso.image (Open.image L st (ifaceOf T
units))`). Under the check, rounding removes write permission only from
padding the units do not own, and a writable object never shares a
containing word with a read-only byte. Ordinary linker output, with
page-aligned segments, satisfies it; `Open.LinkLoaded` does not imply it
(`Link.InitMem.mapped` checks only each piece's bytes). The
environment's whole-page mapping changes (`Open.Scribble`, 5.2)
preserve it; a permission change on pages that stay mapped (`mprotect`) is outside the model (5.2), while a `PROT_NONE` transition is a whole-page mapping change: to `PROT_NONE` an unmapping, under the unmapping premise's conditions, and from it a mapping (`docs/TRUST.md`). It is a
loader assumption, which C6 lists in `docs/TRUST.md` with `Open.LinkLoaded`.
Tests: deferred to PR C6.

**The TLS template is passed to the TSO machine.** `Open.image` keeps no
TLS initialiser and no per-symbol TLS offsets or alignments. So the
statements give `Tso.image` the linker's checked template,
`L.tlsTemplate`: each TLS symbol's offset, size, alignment, initialiser
bytes (`.tdata` or zeros for `.tbss`) and volatile ranges. **The check
also covers identity and overlap**: a supported TLS alias names the same
instance as its target, every two distinct instances have disjoint
extents, and none overlaps the reserved `errno` slot; an unsupported
foreign alias is outside the statements. **The loaded TLS offsets
agree with it**: `Conc.LinkLoaded` (the concurrent statements' loader
predicate: `Open.LinkLoaded` plus the checks below, so the sequential
statements' premise is unchanged, 6.1) checks that every
`R_X86_64_TPOFF64` slot the units' initial-exec accesses load holds
the template offset of the symbol it names (and `Tso.Private` excludes those slots' bytes until `Event.exit`, so no silent step changes or unmaps one after the check, and a listed environment write to one is `envBad`), and that every local-exec
access's loaded offset-bearing field (a `%fs` displacement, a `lea`
displacement after a `%fs:0` load, or the immediate of an initial-exec
`mov` a linker relaxation produced) equals its symbol's, so a byte check of the template cannot
be passed by two objects whose offsets are swapped.
`Tso.MainTls`
checks the initial thread against the same template, the `spawn` rule
checks each child's area against it (2.4), and the post-switch matcher
derives a child's volatile ranges from its base and that template
(`live`, below). **The source machine uses the same template**:
`ConcImageStart` keeps `L.tlsTemplate`'s symbol-to-offset map in the
initial source state, and the source `spawn` rule pins each of the new
thread's TLS blocks at `base + off` from that map (2.3), a verified
unit's thread-local initialised from its abstract initialiser, not from
the template's bytes, and a foreign thread-local with integer bytes
matching the template as relocated in the loaded image, at startup and
at each `spawn` (2.3; its initialiser is opaque, and a relocated address
such as a PIE's `&payload` depends on the load bias): those bytes,
captured once from the loaded image (not `L.tlsTemplate`'s file bytes),
are an immutable input of both machines' startup and `spawn` checks
(as the sequential `TlsInstance` rule takes the startup memory `m₀`),
so a parent's overwrite of its own instance does not reach a child; in
the statement sketches, `L.tlsTemplate` is to be read as that captured
template wherever its bytes are compared (`Tso.image`, `Tso.MainTls`,
`ConcImageStart` and both machines' `spawn` checks; the offset map is
the same either way), and
both
machines bind a child's TLS objects to one link-specific layout, and
2.3's wrong-offset regression tests that shared binding. Tests: deferred
to PR C6, among them one that checks a foreign thread-local pointer's
exact relocated address at a nonzero PIE bias, derived independently
of the template under test, on both machines, at startup and in a
child spawned after the parent overwrote its own instance, and the
regressions `docs/TRUST.md`'s premise on a foreign thread-local's
initial pointer to or just past a foreign private object lists, among
them, at startup and at a `spawn`, one that saves the pointer while an
exposed neighbour that begins at its address lives and tests the saved
copy against null after the neighbour has died
(docs/C-SEMANTICS.md, `c17-154`).

`E` is the thread-aware environment specification of 2.5. The
sequential statements' `C.EnvSpec` lifts to it (`C.EnvSpec.toConc`,
given 2.5's origin classification) only on the executions 2.5's
complete eligibility rule admits, provided the lifted specification meets the concurrent
statement's contract premises (`LibatomicOK` among them): a sequential
`Contract.any` for a `libatomic` entry point the units name does not,
so such a unit needs the concurrent contracts supplied alongside the
lifted ones.
**A return's memory snapshot is not compared under the concurrency entry** (the #281 decision-44 ruling of round 170): main's `retOut` carries a snapshot that `Mem.SnapOK` ties to source memory and `AbiMatch` to the target's, but a peer's store the source has already executed can still be in that peer's buffer at the return (worker A stores `x = 1` to an `int x` with external linkage, initially 0, so its bytes are in the snapshot (`SharedAt`), and then makes a `volatile` marker store, whose event is emitted when it enters A's buffer; the source has executed `x = 1` before that event, 5.1.2.3p4, 6.8p4; worker B returns from its start routine after the marker event and before A's buffer drains, so B's target snapshot, even with B's own buffer overlaid, has `x == 0`; B does not access `x`, and taking the snapshot is not an access, so no race excuses it, 5.1.2.4p4, p35). So until C6 defines a concurrent snapshot relation, a C6 obligation proved in C7d, the concurrency statements compare traces with every `retOut`'s snapshot erased: only the comparison changes, and the source still takes the snapshot under `SnapOK`, which contracts still see, so a foreign contract whose response depends on a return snapshot is covered only once C6's relation lands. The candidates, neither chosen, are agreement on the bytes that every thread's buffer overlay leaves fixed, and agreement with the returning thread's view. That schedule, and its variant in which B returns from a callback to a pending foreign caller whose response depends on the snapshot, is the required regression, and C9 does not open the profile before the relation is proved. The sequential statements keep #493's snapshot unchanged.
The `Behaviour.lean` notions (`Refines`, `Improves`, `Safe`) are reused
unchanged, since both sides are `LTS`s over the same event type; until C6's concurrent snapshot relation (above), they are applied to both machines' traces with every `retOut`'s snapshot erased (replaced by one fixed value on both sides): the sketches above write `LTS.eraseSnap`, which relabels each `retOut` so and leaves the steps unchanged, so a source contract still sees the raw snapshot, and `Safe` is the raw source machine's. In `ConcSafeAt` the erasure reaches `bt = bs` and both `HasPrefix` comparisons through the erased behaviours.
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
  `Abi.EvMatch (X.withVols live) x (cs.map Prod.snd)` holds, with two
  exceptions. First, a machine memory event `mem xchg pc accs` of thread
  `t` matches the whole block `cs.map Prod.snd`, as in `Abi.EvMatch`,
  when `Abi.AccsMatch` over `X.withVols live` consumes it with its
  existing constructors (`nil`, which ends it, `vol`, `xchg`, `skip`,
  and `forbidden`, which consumes the `.forbidden` marker; any other C
  event in the block is rejected), with `skip` extended only to the
  accesses that the image's checked table of inline atomic instructions
  names for the instruction at `pc`: those of its memory operand, at the
  address the TSO step reports in `accs` (the matcher has no registers
  to compute it from; the simulation relates it to the source access)
  and the width the table records, of
  the kinds the checked machine instruction makes (the
  write of a `mov` store, the read of a `mov` load, and both the read and
  the write of a memory `xchg`, including one that implements a
  `seq_cst` store or a flag clear; another admitted inline
  read-modify-write instruction by its lowering, its retry obligation
  kept separately) (the checked atomic exception,
  below; the per-thread proof obligation still ties each erased
  committing access to the source step's atomic operation, while the
  separately stated retry obligation, 7.1, covers samples and failed
  attempts with no source step); every other machine event
  matches as in `Abi.EvMatch`. Second, until C6's concurrent snapshot relation a C `retOut v mem` matches a machine `retOut d` by `RetAt v d` alone (the snapshot erased, above; `TEvMatch` is the concurrency statements' relation only, and the sequential statements' `Abi.EvMatch` keeps #493's snapshot comparison), where `X.withVols live` adds `live` to the context's fixed image ranges and does not replace them: a static `volatile` load stays observable (5.1.2.3p6) with no live TLS range and after a child's ranges change, and a control checks both. That is,
  one machine event of thread `t` matches the C events of the same
  thread, as in the sequential relation;
- **`live` is the set of volatile ranges of every TLS instance live at
  that point of the machine trace**, not only the acting thread's,
  computed from the trace prefix: the `spawn t base` operations (in
  whichever event applies them: `envStep`, `extRet`, `callIn`,
  `threadEnd`, `asmStep` or `asmRet`, folding over every admitted
  carrier's operation list, 3.3; `AbiMatch` already matches the base), the
  `threadEnd` events that end instances, the initial thread's area
  (`Tso.MainTls`) and the template's volatile offsets. So one thread's
  access to another's volatile TLS through a pointer is matched against
  that instance's ranges and cannot be erased as an ordinary access, the
  post-switch form of today's `skip` and `forbidden` cases of
  `Abi.AccsMatch` over the fixed ranges. **The exception for the
  recorded inline atomic instructions (5.2) is a checked case of
  `Abi.AccsMatch.skip`**: the image's table of inline atomic instructions
  goes into `X`, the machine's `mem` event carries the PC, and `skip`
  may erase an access to a volatile range only at a PC in that table,
  and only the access the table names for that instruction (its memory
  operand, at the address the TSO step reports). **The
  matcher does not see the source atomic access**, which makes no
  event; that the erased span is the one the source step used (for a
  committing access; a retry loop's sample load or failed attempt is
  7.1's separate retry obligation), and so never an access to another
  object, is a **simulation obligation** of the per-thread proof (7.2),
  which relates each committing inline atomic instruction to its
  source atomic step and their spans (5.2),
  so the matcher checks the PC, the span's width and the access kind
  against the table only.
  **The table is checked, not trusted to be harmless**: `compile`'s
  check admits a PC only if it is an instruction the lowering emitted
  for an inline atomic node (never `volatile`, N1), and the statements take the table through
  that check; unrecorded PCs keep the live-range rejection. Because
  `live` depends on the prefix, C6 adds prefix-indexed forms of `Chop`,
  `SameBy`, `HasPrefixBy`, `RefinesBy` and `ImprovesBy`, trusted text for Kim's review.
  Tests: deferred to PR C6.
`ConcRefinesAt` becomes `RefinesBy (Abi.TEvMatch …)`. `ConcNoStuckAt`
uses `ImprovesBy`. In `ConcSafeAt`, `bt = bs` becomes
`SameBy (Abi.TEvMatch …) bt bs`. The environment-failure case becomes
`bs = .envBad tr ∧ bt.HasPrefixBy (Abi.TEvMatch …) tr`, which also
covers a contract failure that falls inside a block matched by one
machine event. The fault case becomes
`∃ tt tr, bt = .fault tt ∧ Chop (Abi.TEvMatch …) tt tr ∧ bs.HasPrefix tr`,
as `Beh.ImprovesBy` writes it. All three follow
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
statements take `HelperRefsOK sites units L`, over **evidence the driver
passes in**, because the lowered code cannot tell a generated call from
a handwritten one (1.2.13; the AST's flag can) and `Link.Linked` keeps no dynamic
relocations. `sites` is the list of call sites that lowering generated
for builtins on types 1.2.13 accepts. Only the lowering can say
which route produced a call, so the record comes from it: the pinned
frontend flags each call its builtin lowering generated (`ExprNode.call`'s
`generated`, kim-em/lean-c-frontend#228, pinned on main by #526), `sites` is the
extract of the flagged calls from each unit's elaborated AST
(`Program.helperSites`), and the premise is that the flag marks exactly
the lowering's calls of the four helpers in the unit elaborated from that
source or, on the frozen-AST path (12, round 176), in the elaboration the
artifact froze (the codec reads `generated` from the artifact). `compile` then checks the
emitted call relocations against it, and `LinkedFromSites`, which is
`LinkedFrom` that also returns those records, ties them to `units`.
Until C4c's contracts and these checks land, intake refuses a flagged
call (`slice.atomic`, #526) and every other reference to the four generic
symbols, whatever its size, and the statements take `sites = []` with
intake's check that no unit references them; `HelperRefsOK`'s `call_once` check is the same in
both stages. C4c adds the image's
`R_X86_64_JUMP_SLOT` bindings to `Link.Linked`, filled by `Link.link`
and checked by `Conc.LinkLoaded` against the loaded memory.
`HelperRefsOK` says that every reference **from the verified units'
code** in `L` to `__atomic_load`, `__atomic_store`, `__atomic_exchange`
or `__atomic_compare_exchange` is at a site in `sites`, and that the
binding those references use is the symbol's recorded binding (that the
recorded address is the pinned `libatomic`'s definition is TRUST's link premise). References from foreign components are not checked:
a separately compiled worker may call `__atomic_load` itself (GCC lowers
a load of a 24-byte atomic object so), and that call is the worker's,
under its environment contract. `HelperRefsOK` also carries 2.2's
link-time `call_once` check: the flag of every direct `call_once` in the units resolves, in `L`, to that unit's own `ONCE_FLAG_INIT` definition (a weak-only link is the positive control, a strong override in another unit the negative), and the function argument, an identifier, resolves, in `L`, to a definition in one of
`units` (a per-unit check cannot tell a verified definition from a
foreign one). **The checked table reaches both
machines**, since neither can recover it: lowering erases the flag. The source machine takes `sites` as an input
(`C.Conc.lts (srcOf T units) sites E`) and reads a call's `site` from it
by the call's position in the elaborated unit. The target image takes
`Tso.sitePCs L sites`, the map from a calling instruction's PC to its
site that `compile`'s relocation check establishes, and reads the `site`
of a call-out at that PC from it. All three statements use these two
inputs, so the dispatch that the site selects is the checked one. **The
checked inline-atomic table** (5.2) is a third such input: all three
statements, the pre-switch ones included, give it to `Tso.image` with
the TLS template (it is the field `L.inlineAtomics` that
`Open.image L` carries, filled by `LinkedFromSites`), through the `compile` check that the post-switch
matcher uses (below), so 5.2's exception has its evidence before the
switch too. The
trusted boundary is the flag's provenance (above) and 1.2.13's
pre-lowering admission check, whose specification is in the statement file; `sites` is derived from the accepted AST, and its binding to the emitted relocations is checked. The admission check's definition is trusted text for
Kim's review. Tests: deferred to PR C6.

**The C17 corollary, with its scope.** Besides the three statements,
the validation theorem (3.1) has a C17 corollary: every **finite**
execution of the source machine (every finite prefix of a run, as 3.1
states it) has a completed access graph that, under the call results
the documented contracts gave (which C17 need not allow: a failed
`tss_set` returning `thrd_nomem`, 1.2.33), is a consistent C17 execution graph
(`C17Exec.Consistent` of 3.1's transcription), and a racing step it
rejects is a C17 data race of that graph extended by the accesses the
step actually makes (3.1: an access its permission check prevents is
none, and its failure has its own clause, 6.7.3p7). It covers an
execution only under these hypotheses, each stated in 3.1:
- the program is the **normalised** one of 1.2 (items 1, 8, 12
  and 14), and 7.17.3p13 is read for acyclicity (1.2.2, D15);
- **memory locations are bytes** and runs of bit-fields (1.2.11), so
  no two accesses of different threads touch disjoint byte sets of one
  scalar object, or of one bit-field run through representation
  accesses, and none conflict only on a padding byte a typed aggregate operation spans (3.1's full conflict predicate);
- every unit call to a C17 library function whose C17 effects include synchronisation (the `<threads.h>` calls, the allocator, the exit functions and handler registrations) is performed by C4c's contract for it, and every other one by a contract that performs its C17 effects, C4c's (or a lifted one where 2.5's eligibility rule admits it) (the witness test removes the edges an execution has, so it cannot see a required edge, a mutex lock's acquire or a join's, that another contract omits);
- every synchronisation it relies on has a **C17 witness** (3.1; "relies on" is 3.1's single predicate: with every unwitnessed edge removed at once and happens-before recomputed, the eligible entries of every read, the violating pairs and their classifications are all unchanged, not only each step's verdict): a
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
  mutex edges, not a signal-to-waiter edge. Not witnesses: the exit-handler channel (1.2.27), `cnd_destroy`'s edges
  from every waiter, from its initial access and from an independent
  wake-up (2.2);
- it performs **no channel operation of a foreign component's
  contract** at all: those channels are outside the corollary
  categorically (3.1), not tested for redundancy;
- it has **no `spawn` by a foreign component's or a top-level contract** (3.1), whatever it relies on: this exclusion is separate from the edge rule above, since C17's thread-creation witness is `thrd_create`'s (7.26.5.1p2). Tests: deferred to PR C6;
- no read in it, atomic or ordinary, takes a value no C17 side
  effect supplies (an automatic atomic's implicit initial entry, untouched `malloc`,
  `aligned_alloc` or `realloc` bytes, an uninitialised automatic's, 6.3.2.1p2; 1.2.12, 3.1), and the program reads no `mtx_t`'s or `cnd_t`'s bytes where 2.2's representation rule makes them unspecified;
- it makes no access to a zero-size allocation's result (1.2.19), and
  no compare-exchange in it compares padding or other undefined bytes,
  whether it succeeds or fails and whatever bits the padding holds
  (the settled exclusion of 3.1, with `AByte.undef` unchanged; among
  them a strong compare-exchange that fails only through resolved
  undefined bytes, 2.6);
- lifetime-end verdicts are lifetime violations, not races (1.2.10);
- it reaches no narrowing verdict of 1.4 (N2, N3, N4, N6 or N7, each
  as 1.4 and `docs/COMPLETENESS.md` state it, with its own live-thread
  condition), which C17 defines and the model leaves out;
- its committed accesses include no two unsequenced conflicting ones
  (6.5p2), whether or not the `ExprConflict` verdict is reached (3.1's
  exclusion; a peer's `_Exit` between them still leaves the execution
  out);
- it makes no atomic access to an object defined `volatile` only in a
  foreign component (1.4's imprecision, N1, as 3.1 excludes it), whose
  `volatile` event the trace drops (5.1.2.3p6, 6.7.3p8);
- every library call's **memory accesses are the ones C17 gives it**.
  An execution that takes a documented runtime departure that changes
  a call's accesses is outside the corollary, because a race that C17
  has there may be missing from the model, or the other way round.
  Examples are `tss_create`'s failure leaving `*key` untouched where
  C17 writes an indeterminate value (1.2.32, 2.1). Matching synchronisation edges is not enough. A departure that only
  adds ordering (1.2.27's handler channel) is not excluded here: it is
  an unwitnessed edge, excluded only when the execution relies on it
  (the witness bullet above, 3.1's redundancy rule);
- no TSS destructor in it calls `thrd_exit` (departure 1.2.30, 2.1), which
  can restart the passes, invoking a re-arming destructor more than
  `TSS_DTOR_ITERATIONS` times in one thread's termination, or truncate
  one, skipping destructors C17 runs, against 7.26.1p3 and 7.26.5.5p2–3;
- no evaluation or verdict in it depends on the early unwind of
  1.2.21: between the early retirement of a thread's automatic objects
  by any thread-ending call (`thrd_exit`, or a foreign call that ends
  the thread, 2.1) and the thread's termination, no thread
  accesses such an object **or uses a pointer to or just past one** (its truth
  value, a comparison, a conversion, passing it), since the source
  makes that pointer indeterminate where C17 keeps it valid until the
  termination (6.2.4p2, p6, 7.26.5.5p2–4);
- in exit processing entered by the last thread's end, no evaluation on
  the retained actor (a handler, or a function or callback it calls,
  directly or through foreign code; a worker it creates is its own
  thread) calls `thrd_exit`, `thrd_current`, `thrd_join`, `tss_get`,
  `tss_set`, `thrd_yield`, or a mutex or condition-variable operation
  that needs a calling thread (`mtx_lock`, `mtx_trylock`, `mtx_unlock`,
  `cnd_wait`) (C17 has no current thread there, 7.26.5.5p5, 7.26.5.6p2,
  7.26.4.3p2, 7.26.4.6p2, 7.26.3.6p2, 7.26.5.8p2), and its carried-over synchronisation state counts among 3.1's unwitnessed edges (2.1);
  and from that
  entry until `Event.exit`, no evaluation (a handler's, or that of a
  worker or callback it starts) depends on a thread-local object of a
  thread still between its count decrement and its `threadEnd` (an
  access to it **or a use of a pointer to or just past it**) (2.1): C17 runs those
  handlers after every thread has terminated, and so after every
  thread-local lifetime has ended (7.26.5.5p5, 6.2.4p2, p4);
- in it no `tss_get` from a TSS destructor observes a pass's clear of a
  null-destructor key (departure 1.2.31, 2.1): a null result whose key's
  last `tss_set` stored a non-null value, against 7.26.5.5p2; an
  explicit `tss_set(key, NULL)` is not such a clear;
- it reaches none of 2.2's stated restrictions on the library's objects
  (a non-self `thrd_join` of a thread another join is waiting on, and a
  call on a mutex or condition variable whose bytes the program
  overwrote while live, or a pending call's later phase on it, or one on
  a byte copy of one before an initialisation, or a write into or end of one's storage while 2.2 counts a call on it pending, #414; a race on a published `errno` slot with any `errno` access an allocator call makes, which C17 leaves out of race determination (7.22.3p2), #428; a unit's `free` or `realloc` of a foreign-lent unregistered block, #482),
  where C17 may define what the model makes `wrong`, or forbid a value the model lets an atomic read return;
- no atomic history action in it, a foreign contract's included, has a
  span that is not exactly one C17 atomic object, or whose access type 6.5p7 does not permit for that object's effective type (a one-byte `__atomic_test_and_set_4` on an `_Atomic unsigned int` included; 5.1.2.4p7, p23, 6.5p6–7; 3.1); **a foreign call's replay** (likewise an `envTop` step's, on foreign `main` or a foreign start routine) is the list, in its sequencing, of every action of it that the 3.1 graph or the 7.1 mapping observes: its accesses, a write a unit's read can take included (3.1, the 6.5p7 witness); its ordering operations, fences (3.5) and the lock and unlock of a mutex private to the component (3.1's foreign channels); its `envTop` steps (2.1, under 2.5's `topLevel`); its thread-handle lifecycle steps (2.2's handle-to-`TId` map); and its TLS initialisers (2.3, `ConcImageStart` above). Each action in it needs a C17 witness, an action of the kind, type and order C17 permits for that object (6.5p7, 7.17.7.1p2, 7.17.7.2p2, 7.17.7.4p2), and an execution whose model replay omits one or has one with no witness is outside the corollary, since the edge-removal test cannot see an absent action or edge (7.17.4p3, 7.26.4.3p2);
- it takes **no reset of 1.2.29**: the runtime's reset of a flag during
  the unwind of a termination of the thread of an effective call's
  function, by `thrd_exit` or by a foreign call (2.2), which can run the initialiser's writes twice, against
  7.26.2.1p2, whether or not a later `call_once` reruns the function,
  since a finite prefix can take a reset and stop before the next call.
  Tests: deferred to PR C6.
- it has **no successful `aligned_alloc` with an unsupported
  alignment** (2.2), counted from the call's first allocation effect (the block's creation or its acquire), so a prefix that stops while the call is pending is excluded too: C17 requires such a call to return null
  (7.22.3.1p2), so the block, its accesses and the allocator state it
  changes have no C17 counterpart (an in-place shrink of the result and
  a tail allocation can lose a 7.22.3p2 edge without accessing it). Tests: deferred to PR C6.
- the corollary is about **memory-model consistency**, not about the
  library's results: an execution that uses a documented runtime
  departure's answer (an `aligned_alloc` failure path, 1.2.35, `tss_set`'s
  `thrd_nomem` and `thrd_create`'s early `thrd_error`, 1.2.33 and
  1.2.34, an early registration failure, 1.2.36, or the
  address-sensitive lock-free query answers, and after R13 the
  under-aligned-aggregate ones, 6.2) is covered by it only as a memory-model execution, as
  3.1 says, not as evidence that those answers conform; their `errno`
  writes are memory accesses like any other, and the hypotheses above
  apply to them whatever the status returned.

Executions outside those hypotheses are covered only by the
refinement statements against the pinned runtime and the documented
environment (`ConcRefinesStatement`, `ConcSafeStatement`,
`ConcNoStuckStatement`), not by the C17
claim.

## 7. The compiler's obligations and the proof strategy

### 7.1 The mapping of atomics to x86-64

This table is the **inline** mapping (the out-of-line `<stdatomic.h>`
functions, the fences among them, follow 5.2's helper rule). It is what GCC 11.5.0 emits at `-O2` (observed; for floating compounds, with `-fno-trapping-math`, below) and what the SDM justifies;
`lean-verified-asm`'s building blocks (its PLAN.md, *Atomics*) cover
the loads, stores, exchanges, compare-exchanges and the six `RmwOp`
operations today, and the rest of the compound-operation lowering
(floating compounds, signed-division retry loops) is planned:

| C operation | x86-64 | Why it is enough (SDM) |
|---|---|---|
| load, any order (`relaxed`, `acquire`, `seq_cst`) | `mov` | reads are not reordered with reads; writes not with older reads |
| store, `relaxed` or `release` | `mov` | writes are not reordered with writes or older reads |
| store, `seq_cst` | `xchg` (GCC and the asm library) | `xchg` with memory is locked: it drains the buffer, so a later load cannot pass it; the `xchg` leaves the old value in its register, but an assignment's value is the stored one (6.5.16p3): a regression runs `return (*p = 7);` on an `_Atomic int` holding 3 and checks that it returns 7 and leaves 7 |
| exchange, any order | `xchg` | locked |
| fetch-add/sub, any order, and `++`, `--`, `+=`, `-=` on an integer object **other than `_Bool`, whose computation type is an integer type** (6.5.16.2p3: the usual arithmetic conversions of the object's type and the operand's) | `lock xadd` with the operand, **negated** for a subtraction (`atomic_fetch_sub(&x, 3)`, `x -= 3`, `x--`: `movl $-3`/`$-1`, then `lock xaddl`, observed); `xadd` returns the old value, which is the expression's value for the fetch operations and postfix `++`/`--`, while prefix `++`/`--` and compound assignment then add or subtract the operand to give the new value (`x -= 3`: `lock xaddl; subl $3, %eax`; `++x`: `lock xaddl; addl $1, %eax`, GCC 11.5.0 `-O2`, observed); the reconstruction is at the object's width with its extension, since the value is the stored one (6.5.16p3: `x += 1` on an `_Atomic signed char` at 127 yields the stored value, -128 by the pinned conversion, 6.3.1.3p3), and the negation is the machine's modular one, not a C negation (`x -= INT_MIN` is defined at `x == INT_MIN`); the GNU new-value forms (`__atomic_add_fetch`, `__atomic_sub_fetch`, `__sync_add_and_fetch`, `__sync_sub_and_fetch`: the frontend's `fetchOld` false) yield the installed value, reconstructed as for compound assignment; `lock add`/`sub` when the result is unused | locked; regressions with the results used check both the stored value and the expression's value for `x -= 3`, `++x`, `x--` and `atomic_fetch_sub(&x, 3)`; the generic `atomic_fetch_add` wraps on signed overflow (7.17.7.5p3), while overflowing `+=` is undefined (R12): a frontend-to-semantics test runs `atomic_fetch_add` on an `_Atomic int` at `INT_MAX`, which returns `INT_MAX` and stores `INT_MIN` |
| `atomic_fetch_add`/`atomic_fetch_sub` on a pointer object (GCC's `__atomic_fetch_add`/`__atomic_fetch_sub`: the operand in **bytes**, unscaled, 1.2.16) | add: `lock xaddq` with the operand `n`, `lock addq $n` when the result is unused; sub: the operand **negated**, `movq $-n` then `lock xaddq` (`atomic_fetch_sub(&p, 3)`: `movq $-3, %rax; lock xaddq`, observed), `lock subq $n` when unused; either returns the old value; an immediate only where the displacement is a constant that fits a sign-extended 32-bit field, otherwise the byte displacement in a register (as for the scaled row below) | locked |
| `++`, `--`, `+=`, `-=` on a pointer object, and the frontend's scaled old-value fetch form (`__c11_atomic_fetch_add`/`_sub` on a pointer, which yields the old value like postfix `p++`) (the operand **scaled** by the pointee's size, as for `+=` on a non-atomic pointer; the sign is applied after scaling; an `_Atomic` pointer to a variable-length array stays refused, `slice.vla`) | `lock xaddq` with `k·size` for `+=` and `++`, with `-(k·size)` for `-=` and `--`; `xaddq` returns the old value, which is the expression's value for **postfix** `p++` and `p--` (6.5.2.4p2–3; `p--`: `movq $-4, %rax; lock xaddq`, observed), while **prefix** `++p`, `--p` and compound assignment then add or subtract `k·size` to give the new value (`--p`: `movq $-4, %rax; lock xaddq; subq $4, %rax`; `p -= 3` on an `_Atomic(int *)`: `movq $-12, %rax; lock xaddq; subq $12, %rax`); result unused: `lock addq`/`lock subq $k·size` (`lock subq $12`) (GCC 11.5.0 `-O2`, observed), with the scaled displacement in a register when it is not a constant that fits a sign-extended 32-bit immediate | locked; regressions with the results used: `atomic_fetch_sub(&p, 3)` returns the old `p` and leaves `p` three bytes lower (after kim-em/lean-c-frontend#146 is fixed, since 1.4 refuses the GCC fetch builtins at intake until then; before it, as a lowering test that bypasses intake); and, end to end once the concurrency profile admits the scaled operators: `p -= 3` on an `_Atomic(int *)` yields and leaves `p` twelve bytes lower; `old = p--` yields the old `p` and leaves `p` four bytes lower; and `--p` yields the new `p` |
| fetch-and/or/xor/nand, and `&=`, `\|=`, `^=` on an integer object other than `_Bool`, result unused | `lock and`/`or`/`xor` (nand: the loop) | locked |
| fetch-and/or/xor/nand, result used; `&=`, `\|=`, `^=` with the result used | `mov`, then a `lock cmpxchg` loop | the RMW is the successful `cmpxchg`; failed attempts leave the object's bits unchanged and commit no source RMW (below); the fetch forms yield the old value the successful `cmpxchg` compared, while a compound assignment and the GNU new-value forms (`__atomic_and_fetch` and the like, `__sync_and_and_fetch` and the like: `fetchOld` false; `__atomic_and_fetch(&x, 3, __ATOMIC_RELAXED)` on 15 yields 3) yield the value it installed (6.5.16p3), not a later load (`x &= 3`: `andl $3, %r8d; lock cmpxchgl %r8d, x; jne; movl %r8d, %eax`, GCC 11.5.0 `-O2`, observed); a regression with `_Atomic unsigned x = 15` checks that `x &= 3` yields 3 and stores 3, and that `atomic_fetch_and(&x, 3)` on a fresh 15 yields 15; a fixed-schedule target test lets a peer store 7 to `x` after the successful `cmpxchg` and before the result is moved to `%eax`, and checks that the expression still yields 3, which a lowering that reloads `x` would not |
| other read-modify-writes: compound assignment and `++`/`--` on an `_Atomic` object whose operation has no locked instruction (`*=`, `/=`, `%=`, `<<=`, `>>=`; `*=` and the rest on a pointer are not valid; any operator whose computation type is floating, including an integer object with a floating operand, and any operator on a `_Bool` object; notes below the table) | `mov`, compute, then a `lock cmpxchg` loop | the source's one `atomicRMW` step is the successful `cmpxchg`; each failed attempt is a failed `lock cmpxchg`, which leaves the object's bits unchanged, commits no source RMW and whose returned old value (in `rax`) is the next attempt's input, with no new plain load (only the first attempt's input is the initial `mov`; below); the simulation maps them to no source step, and the footprint obligation counts their reads of the object in the RMW's footprint; **the samples carry their own obligation, not the RMW's**: they are target-only reads, matched to no source access, so in every prefix, one that stops before the success (a peer's `_Exit` after the initial `mov` or after a failed attempt, or a diverging loop) included, the source has no read there, and no race or ordering for them; the obligation is that, on a defined prefix, an **uncommitted** sample's value reaches the C-observable state only through the comparisons, and that its read faults only where the source prefix does; the successful attempt's sample supplies the RMW's value (its result and stored value, 6.5.16p3), and a value-dependent fault computing from a sample follows R12's matching obligation (below); a cut-before-success test covers the inline case |
| compare-exchange, strong or weak, any orders | a `mov` of `*expected`, then `lock cmpxchg`; on failure, a plain store of the observed value to `expected` | locked; `expected` is not atomic |
| fence `relaxed` | nothing (no effect, 7.17.4.1p2) | the abstract `afence relaxed` is a no-op too |
| fence `acquire`, `release`, `acq_rel` | nothing (a compiler barrier) | TSO already orders everything but older writes against later reads |
| fence `seq_cst` | `mfence` (the asm library); GCC 11 emits `lock or $0, (%rsp)` | both drain the buffer and are totally ordered |
| `atomic_signal_fence`, any order | nothing (`Lc`'s `asfence`, which selection drops) | no signal handlers in the model |
| objects that are not lock-free, sizes over 8 | refused (1.4, N5) | |

**The aggregate prefill is drained** (the #281 checkpoint ruling, under decision 44). For every automatic aggregate whose address can escape (the address of it or of any subobject taken by `&`, it or an array subobject of it decaying, or it or a subobject used as an `asm` memory operand, anywhere in the function), the compiled code issues an `mfence` after `Step.initAgg`'s zero prefill and before the initialiser's first step, a C6 lowering obligation, proved in C7; the over-approximation is intended, and narrowing it later is an optimisation that needs its own proof. `mfence` drains the buffer (SDM 11.2.2; 5.2), so the prefill is in memory before any later instruction of the thread, whatever then carries the address to a peer: a store, an external call's arguments, a `retOut`, a volatile store, an environment step. **The window between the prefill's stores and the drain** matters only if a peer already holds the address when the declaration is reached. Within one lifetime of the block, code in the identifier's scope (it begins just after the completion of its declarator, 6.2.1p7) runs before a reach of the declaration only through a jump from that scope back to before it: a second reach (6.2.4p6), or a first reach after a jump past it (6.8p3). A `switch` jumps only into its own body, a loop body is a block of its own (6.8.5p5), `longjmp` is outside the model (`docs/TRUST.md`), and `asm goto`, statement expressions and compound literals are refused. Without such a jump, the initialiser, the first place the address can be named (nothing names it before the `.init`, 1.4 N8(b)), runs after the drain. With one, or with a direct AST that repeats the `.init` or names `x` first, a peer holding the address can read during the window. A read of a byte some member step writes races with that step, as in C17. For a byte only the prefill writes (padding, a union's bytes beyond its initialised member), the source would match a stale read by ordering the read before `initAgg`, which is one step and journals nothing; **that fails** when the drain is partial and the peer reads two such bytes, one already zero and one still old (old padding a character write, `memcpy` or structure assignment made non-zero), since no single source order gives both. So intake enforces N8's prefill invariant (1.4), which refuses that jump and those AST shapes.

**Notes on the compound read-modify-write row.**
- **The row is chosen by the computation type, not the object's type.**
  With `_Atomic int x = -1`, `x += 0.5` computes `-0.5` in `double` and
  stores its conversion, `0`, where converting the operand first and
  using `xadd` would leave `-1`; GCC 11.5.0 `-O2` emits `cvtsi2sd`,
  `cvttsd2si` and a `lock cmpxchg` loop (observed); the expression's
  value is `0`.
- **`_Bool` objects always take the loop.** `_Bool` is an integer type
  and `b += 1` computes in `int`, but the result is converted back to
  `_Bool` (6.3.1.2): with `b` true, `lock xaddb` would store the byte
  `2`, while C stores `1`. (`atomic_fetch_add` does not apply to
  `atomic_bool`: 7.17.7.5p1 says none of the fetch-and-modify operations
  is applicable to it, and GCC's builtin and the pinned frontend's
  `atomicObjArg` reject it accordingly.).
- **The floating computations covered** are those the sequential rules
  admit (`AtomicRMWOpIn`: `+ - * /` in `float` or `double`, with the
  conversions of the slice). **A complex computation is stuck in the
  source** (the atomics PR has no rule for it, so `x += 2.0 * I` on an
  `_Atomic double`, which the frontend emits as an `atomicRMW` with
  complex arithmetic, has no source step), and `Intake` refuses it by a
  named source check, `atomicRMWComputationOk`, which accepts a compound
  assignment on an `_Atomic` object only when its operation and
  computation type have an `AtomicRMWOpIn` rule. An `_Atomic double
  _Complex` is 16 bytes and not lock-free, so it is refused (1.4, N5).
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

`mov` followed by `mfence` is not used for a `seq_cst` store: the
mapping is GCC's `xchg`. The mixed-compiler runs (8) look for the
outcome a mismatched barrier side allows, which a finite run can miss;
the barrier's side and instruction are checked by the lowering check (C5).

**A fault inside a compare-exchange loop.** The loop computes the
candidate before its `lock cmpxchg`, so for signed `/=` with a runtime
divisor, `idiv` can fault on `INT_MIN / -1` after another thread has
already replaced the sampled value: there is no successful `cmpxchg` to
match, and the sampled entry may no longer be eligible at the fault. The
proof matches such a fault to the source's undefined behaviour **at the
sample**, with the verdict 3.3's attribution rule gives there: when
the loop's `mov` read the value, that entry was the
latest the RMW could read (an RMW reads the entry just before its own,
3.4), so the source can take the RMW's value-dependent undefined step
there (R12), `wrong` or `envWrong` as that rule charges it, and everything the target does after that point, the fault
included, is allowed. **Every failed `cmpxchg` is a sample point too**:
it returns the latest value, which is the next candidate's input, and at
that point that entry is the one an RMW would read, so a fault computing
from it is matched to the source's verdict there.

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
  thread can observe the write. For an explicit compare-exchange the proof
  maps it to the source's failed read with the failure order
  (7.17.7.4p3); for an internal retry of an RMW loop (the table above)
  there is no source step, and its write permission is that of the span
  the source's RMW at that sample would write (1.2.7), checked whether
  or not that RMW has a defined result (part B 7.2). For the destination its only visible difference is
  the need for write permission, restriction 1.2.7; **it also drains**,
  as any locked instruction does, so a failed relaxed `lock cmpxchg` can
  publish an earlier buffered store, which 5.2 models.

Tests for this section: deferred to PR C1 and C7c.

### 7.2 The proof strategy

PLAN.md: "Composing per-thread proofs alone is not enough." The plan is
to put the cross-thread reasoning into one generic theorem, proved
once, which the per-thread proofs plug into:

1. **Thread-local semantics with sync events.** On both sides, define the
   semantics of one thread, in which every atomic operation, fence,
   volatile access, `spawn` and `threadEnd`, **every external call boundary** (`extCall`,
   `extRet`, `callIn`, `retOut`, each `envStep` of a pending call, and
   each top-level `envTop` step of a thread with nothing pending (2.1),
   whose observable responses and terminal events must sit in the
   matched global prefix), **every inline assembly boundary**
   (`Event.asm`, `asmStep` and `asmRet`, on `origin/main` since
   `58b175cd`: each block is an external event whose `AsmContract`
   operations are environment operations, so a block that touches
   shared memory or fences states **its abstract effect** with the
   `EnvOp`s of 2.6 (an `armw`, a store, a failed compare-exchange, an
   `afence`) or 2.2 (a bare `drain` for an `mfence` used only as a
   hardware barrier), chosen by the block's contract, not by the mnemonic, and
   the instructions and their accesses are matched to that effect like
   an external call's (7.17.3p6, 7.17.4p2–4); **this needs target
   transitions for those events**, which `Open.Step` on `origin/main`
   does not have yet: they are milestone 9's target support for inline
   assembly, a prerequisite of C7a for units with inline assembly; until
   it lands C7a covers units without it, **and every later statement
   built on it (C7d, C9) carries that assembly-free hypothesis** until
   the transitions land, and a test then checks the matching events
   around an assembly block that does a locked RMW on a shared object
   with one thread live, as N7 requires; a two-thread version belongs
   to the work that lifts N7) and every channel operation
   (`syncRel`, `syncAcq`) is a *sync event* carrying its location,
   values and order. The `mfence` Part A 7.1 inserts after an escaping aggregate's prefill is not one: it is a target-only drain, matched by a source stutter, and the memory relation records that the prefill's stores are in memory after it. So the footprint obligation below is checked
   between consecutive such events, and moving a shared read from after
   a successful `mtx_lock` to before it changes the interval it falls
   in, which the obligation must reject, as 7.3 requires of calls: it
   relates each access to its interval, not only the intervals' sets
   (deferred to PR C7d). At each sync event, shared memory may have changed
   arbitrarily (rely), within what the thread has not got private. This
   is how the open semantics already treats an external call (the
   environment's `EnvOps`). So the sequential simulation proofs, with
   the memory bridge, extend to it. The other threads are the "rely" at
   sync events.
2. **Per-pass obligation: footprint preservation, and published
   values.** Footprints alone do not give step 3(c): a pass could drop
   `local = 1` before a release store of `&local`, and a peer that
   acquires the pointer would read the old value with no source race to
   excuse it. So each pass's per-thread simulation also relates **values
   at sync boundaries**: at every event through which another thread can
   acquire this one's writes (an atomic store, RMW or fence, a
   `syncRel`, `spawn`, `threadEnd`, and every external call or return),
   the obligation relates **what the event can publish**. For each
   location outside the thread's unexposed private storage **as it is
   after that event**, the source entries in the acting thread's view
   (the writes that happen before the event) **bound** what the target
   shows, through the memory bridge, as the acting thread sees it (its
   buffer over memory). For an atomic location the bound is in
   modification order: the target's bytes are those of the view's entry
   or of a later one. For a non-atomic location the bound is
   happens-before: the target's bytes are those of the latest write in
   the view, or of a source write that it happens before **and that the coupled source prefix up to this event has already performed** (an unordered write races, and the source's step already has 3.3's verdict). A write the source has not yet performed never justifies a published value, and step 3(c) checks the receiving thread's read against its own happens-before and visible side effects (5.1.2.4p19, p22). So the
   obligation preserves the published write without equating it to the
   current overlay, and a write that does not happen before the event
   (another thread's still-buffered relaxed store) is not constrained.
   An event that exposes an object checks it, whenever it was written,
   and a location stays covered from then on. **Footprints.** In every
   interval between two consecutive sync events, **and in the
   open-ended interval after the last one** (every finite prefix of it),
   the target's accesses to shared memory are covered by the source's:
   target writes ⊆ source writes, target reads ⊆ source reads ∪ source
   writes. **A pending RMW loop is covered by the source RMW it is about
   to perform**: until the successful attempt, an inline RMW loop's
   (7.1) samples and failed attempts are covered by the atomic RMW on
   the same location that the thread's source state has enabled as its
   next step: a sample as a read, needing only read permission, and a
   locked attempt with the write permission of the span the source's
   RMW at that sample would write (1.2.7), whether or not that RMW has a
   defined result; that commits no
   modification, and if the loop never succeeds without faulting, the
   source thread takes no further step; **a sample whose value makes
   the operation undefined** (an `INT_MIN /= -1` loop that faults before
   its first `cmpxchg`) is instead matched by the verdict 3.3's attribution
   rule gives at that sample, under 7.1's R12 obligation (6.5.5p5). **One narrow exception: a failed locked
   compare-exchange's write-back** (the SDM's write cycle on failure) is
   covered by the source's atomic read of the same location (`casFail`,
   or a loop's covering read) when the value written is the value read,
   and **only if the source checked write permission** there
   (`casFail`'s `Mem.WritableAt`, or the RMW's own write), so a `const`
   object is still rejected (6.7.3p7); a failed `casFail` write-back to
   `*expected` is an ordinary source write, outside the exception.
   Accesses to memory **no other thread can reach** are not counted
   (spills, stack slots whose address no other thread can obtain).
   Reachability is cross-thread, not exposure to foreign code: the
   private part of a thread's memory is what is unreachable from every
   other thread's roots (registers, stack, TLS, and **every object a
   unit can name directly**, its file-scope and block-scope `static`
   objects), from shared memory, from the pointers in every readable
   history entry, as the sharing closure computes it, **and from every
   live exposed block** (an integer-cast pointer in a history is not a
   pointer fragment; `docs/C-SEMANTICS.md`, exposure). The footprint
   obligation counts every access to the rest. Sync events must match
   exactly (same order, location, width, value and memory order, or a
   stronger order where the pass strengthens an **internal** operation;
   an order carried by an observable label, such as an `__atomic_load`
   call's order argument in `Event.extCall`, must be preserved exactly,
   since 6.2 compares traces). This is a strengthening of the simulation
   relation each pass already proves, and it is what "preservation by
   every optimisation" means here (7.3). Tests: deferred to PR C7d.
3. **The DRF composition theorem** (generic, proved once): if every
   thread's target refines its source in the sense of steps 1–2, then
   the composition under x86-TSO refines the composition under the C
   machine. Roughly:
   - (a) From a target execution, take each thread's projection, and
     from each, by the per-thread refinement, a source thread execution
     with the same sync events and the same observable events, ordinary
     `volatile` accesses included, a return's memory snapshot excepted until C6's concurrent snapshot relation (6.2); the interleaving in (b) keeps every
     observable event's global order and multiplicity (5.1.2.3p6). **The per-thread obligation takes the
     global trace prefix as a witness**: a contract's `allowed` or
     `topLevel` predicate may inspect other threads' events (2.5), so
     each response is checked against the matched global prefix at its
     point, not against the thread's projection alone, and a response
     that prefix rejects is `envBad` there.
   - (b) Interleave the source threads at their matched sync and
     observable events in the target's order of instruction execution,
     each thread's source actions between two such anchors in its own
     per-thread simulation's order (a pass may reorder independent plain
     stores within an interval, 7.3), with each store's modification-order
     position given by its drain order. **S is built from the
     linearisation points of the source's `seq_cst` operations**, not
     from locked instructions as such: a `seq_cst` store or RMW at its
     `xchg` or locked instruction (a `libatomic` helper call, at its one environment step, which the one-step premise of `docs/TRUST.md` makes atomic for C-observable effects; a failed helper compare-exchange with `seq_cst` failure order is a read in S at that step), a
     `seq_cst` load at the `mov` that reads (from `mem` or from its own
     buffer), **a compare-exchange that fails with `seq_cst` failure
     order at its locked instruction** (the failed `lock cmpxchg`,
     inline or exact-width: a read in S, not an RMW), and a `seq_cst` fence at its `mfence` or `lock or`, or, out of line, at its `afence` step (6.2). Locked instructions that
     implement relaxed, acquire or release RMWs are not in S. S is then
     the source machine's order of these steps, as 3.6 requires. Every
     `seq_cst` modification earlier in S has reached `mem` (its
     instruction ran with an empty buffer and wrote `mem`), and so has
     everything before an earlier `seq_cst` fence of any thread. So a
     `seq_cst` load's read is at or after `scF` in the drain order, and
     a read after a `seq_cst` fence is at or after what the fence
     published. That checks 7.17.3p6 and p9–11 against this S. Show each
     other sync event's read is allowed by 3.4–3.5 in the same way: this
     is the mapping argument of 7.1. Tests: deferred to PR C7d.
   - (c) Show that every target read that represents a source read (a retry loop's samples and its failed attempts' reads take step 2's and 7.1's obligations), and every source read whose value
     the simulation needs, reads matching values (a read the target
     eliminated has no target access, and a coalesced one reuses the
     earlier value, 7.3), unless the source execution has a race before it. If
     another thread's write to a location intervened between the source
     read and the last sync event, footprint preservation puts a
     conflicting source access there, and the clocks show that it does
     not happen before. That is a race, and the source's verdict is the
     step's whole verdict by 3.3's attribution rule, not the first
     conflicting pair the proof finds: `wrong` when the step has a
     conflict between two `prog` accesses, even if another of its
     conflicts involves the environment, and `envWrong` only when every
     conflict of the step involves an environment access (a foreign
     worker's write on its own account, 3.3, 6.2). Either way `Improves`
     lets the target go on, and the proof keeps the two apart, since
     `ConcSafeAt` excludes only the program's `wrong`. Tests: deferred
     to PR C7d.
   - For an infinite target execution, and for a finite one that ends
     with stores still buffered (an `_Exit`, a permitted fault), the drain
     order of each store is fixed by a finite prefix, or the store never drains. A store that
     never drains stays in its thread's buffer for ever, and so does every later group of that thread, since a buffer drains its oldest group first (5.2; any entry of that group may drain, so a `rep stos` group can be partly drained while one of its entries stays for ever). The argument is over groups; an atomic store is a single-entry group, so 5.1.2.4p25's order is kept for it, and a schedule with a partly drained oldest group checks it. Such
     stores are never seen by another thread (they are unpublished, 3.4).
     They are placed after every store that drains, and in their own thread's group order, which is their execution order, so
     write-write coherence (5.1.2.4p25) holds among them. Stores of
     different threads that never drain are placed in any fixed order
     between threads, for instance by thread identifier. That choice is
     consistent with every finite prefix, since no thread reads another
     thread's undrained store. So the positions are consistent across
     prefixes.
   - **A failed attempt of an inline RMW retry loop is a stutter, and
     stutters are finite**: an attempt fails only because the
     location's value changed between its sample and its locked
     compare-exchange (`lock cmpxchg` does not fail spuriously), that
     is, because another thread's write reached the location in
     between (a drain or a locked write), each from a store its thread
     issued, possibly before the sample. A finite source prefix issues
     finitely many stores, so an infinite run of failed attempts has
     infinitely many source steps; the simulation uses the
     decreasing-stutter form of `Match.lean`, with a measure the proof
     PR fixes (the distance to the next matched step, say).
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
  memory location (5.1.2.4 NOTE 19, p37; R9). Two narrow exceptions: `Step.initAgg`'s zero prefill, drained before the object's publication (4.1, 7.1; **PR C6, the first to accept threads at intake, must meet 7.1's drain obligation and 1.4's N8 prefill invariant, and its checklist names them**, Part B 9); and a
  failed `lock cmpxchg`'s write-back of the bits it read (7.1) is
  covered by the source's atomic read of the same span (an explicit
  compare-exchange, only where the source checked write permission
  there, 1.2.7) or, for an internal retry, which commits no source
  step, by the authorised write span at the attempted locked
  instruction, the span the source's RMW would write; the ordinary
  `*expected` write stays under the usual footprint rule.
- **No movement of shared accesses across a sync event**: in the first
  version, every atomic operation, fence, external call and volatile
  access (an observable event, 5.1.2.3p6, which the composition proof
  anchors on) is a full barrier to the compiler, which excludes "roach motel" motion into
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
  region (7.2), except the samples of an RMW retry loop (7.1), which
  carry their own obligation there: the sample needs only the read
  permission the source RMW's read needs, the write permission is
  checked at the locked attempt (1.2.7), a prefix that stops after the
  sample and before that attempt matches a source stopped before the
  RMW, its faults match the source's (R12), and no source access is
  committed before the success; a read whose result is dead gets no exemption, and a
  pass that would introduce one on a path with no source access must
  remove it instead.
- **Atomic operations are never removed, merged or reordered** with each
  other in the first version, even where C would allow it (merging two
  adjacent relaxed loads of one location into one).
- Register promotion, GVN of loads, LICM and dead-store elimination of
  **non-atomic, non-`volatile`** shared accesses within a region between
  sync events are allowed. `volatile` accesses keep their events, as
  under the sequential theorems. They remain subject to the footprint
  and permission rules above and to each pass's simulation; DRF is what
  makes them sound for shared accesses (5.1.2.4 NOTE 18, p36).

## 8. Validation

- **Litmus tests of the source machine** (PR C4d): the shapes of 3.7
  and the standard's own examples (7.17.3p14, p15), definitions-only.
  An allowed outcome is shown by an explicit execution; a forbidden one
  by a decision procedure for finite litmus programs (bounded threads,
  loop-free code with forward branches on loaded values), proved
  **sound and complete within its bounds**, so a dropped branch cannot
  make a forbidden-outcome test pass. Running out of the bounds is
  reported as such, never read as "forbidden".
- **The axiomatic transcription and the soundness theorem** (3.1, PR C4e).
- **Fixed-schedule `seq_cst` frontier tests** of 3.6 (7.17.3p9–11: the
  store, fence, load, failed-compare-exchange and successful-RMW cases
  of the frontier `scF`): deferred to PR C4b.
- **Litmus tests of the TSO model** (the SDM's *Memory Ordering*
  examples), **hardware litmus runs** (GCC and `lean-cc`, on the pinned
  bench machine, nightly, never on the merge path; every observed
  outcome allowed by the model), and **mixed-compiler runs** (store
  buffering with `seq_cst` and message passing, with both threads'
  stores compiled by one side and both threads' loads by the other, in
  each assignment, which can expose a mismatched `seq_cst` convention,
  7.1): deferred to PR C5b.
- **Channels are not barriers, granularity and boundaries** (2.2,
  1.2.11, 5.2): deferred to PR C5b.
- **Bit-fields (R9)**: unordered accesses to distinct bit-fields of one
  run, at least one a write, race; fields
  split by a zero-width bit-field, or a bit-field and an ordinary member
  sharing a storage unit, do not: the race cases need the concurrent
  machine and are deferred to PR C4a (4.4); the regression that both
  writes survive compilation is deferred to the R-item follow-ups of the
  atomics PR.
- **Part B's fixtures** (whole-object atomics through `libatomic`
  after R13; helpers and library; exit processing; threads and the
  environment; thread and process end; the generic-helper fixtures;
  the end-to-end two-thread TLS and atomics run, on the frontend's C11
  `threads_tls.c`, with its `threads_pthread.c` and
  `multi/tls_threads/main.c` as `pthread_*` refusal cases or as
  mixed-link tests with the pthread driver on the foreign side):
  deferred to PRs C4c, C5 and C6.
- **Cerberus**'s concurrency mode, as a black-box binary only, is
  optional until its coverage and bounds are checked.

## 9. The PRs

Each PR is labelled `needs-human-review` where it touches the trusted
base. Arrows show what each depends on.

| PR | Contents | Trusted? | Depends on |
|---|---|---|---|
| **C0** | this note | review | — |
| **C1** | `docs/PROFILE.md`: the x86 atomics mapping with the store-side barrier; cross-thread TLS and automatic access; `consume` as `acquire`; 2.2's allocator choices (`realloc(p, 0)`, `realloc(NULL, n)`, zero-size requests and the failure paths' `errno`) | docs | C0 |
| (merged) | sequential atomics (#165, `e53fc60b7`: `AtomicStep` and its labels, 4.1–4.2); TLS (#156, `0f69aad87`: `TlsMap`, `resolveIn`, `mainTls`, 4.3); "atomics" and "tls" below name these merged slices | yes | — |
| **C2** | removed by the 2026-12-17 narrowing ruling (before A5-1c gave the sequential semantics' hits on marked storage their events, 2026-12-24; the concurrent fragment still keeps them out, by N1 and 3.1's exact-atomic-object and effective-type premises): N1 refuses a unit's `volatile` atomics, and an inline atomic on a foreign `volatile` object has no source volatile event (6.2), so no volatile `xchg` write needs matching | | |
| **C2e** | the shared concurrent event interface: `TId`, `TEvent`, `Event.threadEnd`, and the `EnvOp` additions (`spawn`, `syncRel`, `syncAcq`, `Key`, `drain`, `threadResult`, `aload`, `tlsPriv`, `threadReserve` and `threadCancel` (with `spawn` naming the reservation it consumes), `exitEnter`, `mallocBlock`, `astore` (with a `locked` flag for a store the target performs as a locked instruction), `armw`, the copy-register forms `aloadR`, `astoreR` and `armwR` and the return `retReg`, `objAcc`, `acas` (with its outcome, and its desired input either an address or by-value bytes), `acasFail`, `afence`, `readRep`, `writeRep` with addresses and lengths only and the copy registers, `tlsShare`, origins), and the call events' recorded site and direct-call bit, kept in the pending-call state too (2.5), with no semantics, so that C4 and C5 use one definition (6.2) | yes | C1 |
| **C3** | the access journal in `Mem` for ordinary accesses (4.1), including the direct byte accesses of `Red.memcpy`, with the check that no use of block contents escapes it | yes | atomics, coordinator's approval |
| **C4a** | first, the TLS map in `Act` and `Red.globalVar` through `resolveIn` (4.3); then `C/Conc/`: threads, `spawn`, `threadEnd`, per-thread TLS, clocks, race detection with origins and the acquire-joined checking clock, histories, all load/store/RMW rules (3.2–3.5), the journal subtraction for atomic steps (4.1); `docs/C-SEMANTICS.md` section | yes | C2e, C3, tls |
| **C4b** | fences and `seq_cst` (3.5–3.6) | yes | C4a |
| **C4c** | the environment's atomic operations (the widths N5 accepts for `libatomic`: 1, 2, 4 and 8 bytes, naturally aligned) and races (2.6); the channels (2.2); the thread-aware `C.Conc.EnvSpec` and its one-thread lift (2.5); a concurrent contract for every library function the concurrency profile admits (thread-aware, each performing every concurrent-only operation the call needs, 2.3's `tlsPriv` included; adapting a sequential contract that reads no earlier event is an implementation choice, not 2.5's one-thread lift); example contracts, each with its accesses' origins, for `thrd_create` (completion before start) and `thrd_join`, mutexes, `cnd_wait`, `call_once`, `malloc`/`free`/`realloc`, `thrd_exit` with its three phases (2.1), `__errno_location` (`tlsShare`), and `libatomic`'s sized entry points (`__atomic_load_4` and the like) and the lock-free query, and, **once C6's site checks land**, every generated call to the four generic symbols (until then refused at intake, 1.2.13, 6.2); C4c also adds the dropped-`volatile`-event entries (1.4) to `docs/C-SEMANTICS.md`, *Known imprecisions* | yes | C4a, C4b (the `scF` check of a failed compare-exchange's read, 2.6, and the out-of-line fence's `afence`, 6.2); kim-em/lean-c-frontend#228 for the generic forms (landed, pinned on main by #526); a frontend change admitting the sized entry points' direct spelling (1.1), without which the sized contracts stay staged with no admitted call; ABI-MATCH's PR C (decision 50:b's switch) for the address-matched foreign call (6.2), a post-switch stage of C4c that C6's pre-switch statements do not use |
| **C4d** | litmus tests and the decision procedure; frontend-generated tests for `atomic_init` (D13) | no | C4b, C4c; the frontend request of section 11 for R10 only if D13 is reopened and (b) chosen |
| **C4e** | the axiomatic transcription and the soundness theorem: first for the channel-free core, then with the channel and `spawn` witnesses (3.1) | no | C4b; C4c for the witnessed part |
| **C5** | `Target/X64/Tso.lean` (5.2–5.4), per-thread stacks and static TLS areas and the `spawn` checks (2.4); environment operation lists with in-step drains, deallocation and the overlay's domain (5.2, 5.5); the per-instruction access labels and the TLS layout that volatile matching needs (5.2; the thread-aware matching, `Abi.AccsMatch` extended, is C6's, 6.2); `docs/TARGET-SEMANTICS.md` section; the footprint lemma for the emitted instructions; the checked TLS link template (6.2): the static TLS resolver in `Target/X64/Link.lean`, each thread-local symbol's thread-pointer offset, layout and initial image, foreign definitions included, which C6 uses to build the initial source instances | yes | C1, C2e (parallel with C4) |
| **C5c** | the grouped `libatomic` operations: covered by the one-step premise (TRUST.md); the grouped library operation lists (5.2) against their contracts | no | C4c, C5 |
| **C5b** | TSO litmus tests (the SDM's examples); hardware litmus harness, nightly | no | C5 |
| **C6** | `ConcCorrectness.lean`: the three statements, `ConcImageStart`, the driver transition that enables the concurrency profile together with its `Intake` gates (for validation only: the profile opens to users last, with C9, after C7d's refinement proof, PLAN.md *Milestones*) (1.2.13, 1.4, 2.2, 2.3, 2.6, refused before lowering where they must be; Part A 7.1's drain after an escaping aggregate's prefill (the obligation Part A 7.3 binds to C6) and Part A 1.4's N8 refusal; the round-124 refusals among them, which the profile's enabling depends on, together with a tested refusal or semantic fix for every decision-72 blocker that 12 lists (2.2's stated restrictions, #414's and #428's included, and 1.2.21's early unwind among them); the admissions of atomic operations are enabled only once milestone 9's lowering of them has landed, so `Intake` admits nothing the compiler cannot lower; under the profile only, it also lifts the slice's refusal of thread-local globals, admitting static TLS (2.4), and stops the driver predefining `__STDC_NO_THREADS__`, 6.10.8.3), and, once decision 50:b's switch (ABI-MATCH PR C) has landed, the thread-aware lift `Abi.TEvMatch` with `RefinesBy`/`ImprovesBy`/`SameBy` (6.2); statement-deps goldens; `docs/TRUST.md` (single-copy atomicity, environment mapping, the scope of the sequential statements, bound to the sequential profile, 6.1); the concurrent snapshot relation for `retOut` (6.2: candidates only, the bytes every buffer overlay leaves fixed or the returning thread's view; until it lands the concurrency statements erase the snapshot), proved in C7d, with the buffered-peer return as its regression | statements | C4b, C4c (its first stage: no generic-helper sites, `sites = []`, and no sized direct spelling or post-switch dispatch, 6.2), C4e (the corollary's hypothesis predicate, which C6's exclusion checks use), C5 (C4b so that the goldens fingerprint the fence and `seq_cst` rules); ABI-MATCH's PR C if it lands first |
| **C7a** | thread-local semantics with sync events, both sides, and their relation to the machines | no | C6 |
| **C7b** | the footprint-preservation simulation notion (7.2, step 2), and the sequential theorems' passes proved in it | no | C7a |
| **C7c** | the mapping theorem: TSO executions of mapped sync events are allowed by the C machine (7.2, 3(b)) | no | C7a, building-block access sequences (section 11) |
| **C7d** | the DRF composition theorem (7.2, 3(c)), and `ConcRefinesStatement`, with C6's concurrent snapshot relation for `retOut` (6.2) | no | C7b, C7c |
| **C8** | per optimisation pass: its footprint obligation, as each lands (milestone 8) | no | C7b |
| **C9** | `ConcNoStuck`, `ConcSafe`; exit tests (the pinned-runtime claim also needs C5c's checks); it opens the profile only once C7d has proved C6's concurrent snapshot relation for `retOut` (6.2), and C4c's post-switch stage (6.2's address-matched foreign call) has landed and C7d's proof covers the post-switch statements it opens with (`Abi.TEvMatch`, `RefinesBy`) | statements | C7d, C5c, C4c's post-switch stage |

C4 and C5 are independent and can run in parallel once their prerequisites in the table land. The
compiler side of atomics (milestone 9: lowering the atomic nodes to the
building blocks under the sequential theorem) is a prerequisite of C7b,
not part of this table.

## 10. Decisions for Kim

**Every item is resolved**: D1, D3–D6 and D9–D11 by Kim on
2026-12-16 via umbrella decision 44; D2, D7, D8, D12, D13 and D15 by
Kim on 2026-12-16 via umbrella decision 43 (follow the pinned
implementation where C17 is loose); D14 by the coordinator's ruling.
Later departures of decision 43's kind (following the pinned
implementation where C17 is loose, and restrictions the pinned glibc
or frontend force) are listed in section 1.2 without a new decision;
architecture questions within the principle of layering on the
sequential semantics go to the coordinator.

Each entry gives the question, the option adopted and the section that
states it; the rejected options are in the history of #281. "Kim 43" and
"Kim 44" mean resolved by Kim on 2026-12-16 via umbrella decision 43 or
44.

- **D1.** Trusted presentation of the memory model: the operational
  machine, tied to an untrusted axiomatic transcription by a proved
  validation theorem. (a), Kim 44; 3.1.
- **D2.** Adopt the departures of 1.2: all of them (items 1–23 at the
  ruling; 24 to 27, which follow the pinned runtime, added later under
  decision 43's rule). (a), Kim 43; 1.2.
- **D3.** Charging races that involve the environment: by origin, in
  both orders (7.1.4p5). (a), Kim 44; 2.6, 3.3.
- **D4.** Relation to the single-thread statements: `ConcRefines`,
  `ConcNoStuck` and `ConcSafe` alongside `Refines`, `NoStuck` and
  `Safe`, both families kept, since the concurrent machine has
  undefined behaviour the sequential one lacks (a named helper call
  with an invalid runtime order, which the concurrent contract makes
  `wrong` and the sequential generic contract leaves unchecked, 6.1).
  (a), Kim 44; 6.1.
- **D5.** Where the TSO model lives: in this repository, over the
  unchanged Kraken fork, with a footprint theorem requested from
  `lean-verified-asm`. (a), Kim 44; 5.5, 11.
- **D6.** How the machine learns a step's ordinary accesses: an access
  journal in `Mem` (its own PR, with the coordinator's approval).
  (a), Kim 44; 4.1.
- **D7.** Single-copy atomicity for every access of one instruction:
  yes, with the misaligned and wide plain gap in `docs/TRUST.md`.
  (a), Kim 43; 5.4.
- **D8.** Another thread's access to a thread-local or automatic object
  (6.2.4p4–5): an ordinary access while the object lives, with a
  `docs/PROFILE.md` entry. (a), Kim 43; 2.3, 2.4.
- **D9.** The library's own synchronisation (thread creation and join,
  mutexes, `call_once`, the allocator; stream locks are
  docs/design/CONCURRENCY-STDIO.md's): abstract environment channels, barriers separate
  (`EnvOp.drain`), with the opaque-but-readable sub-ruling (D14).
  (a), Kim 44; 2.2.
- **D10.** Source for the `pthread_*` synchronisation rules:
  POSIX.1-2017, for the follow-up that lifts Part B's `pthread_*`
  intake refusal (#371); milestone 10's units make no `pthread_*` call.
  (a), Kim 44; 2.2.
- **D11.** Dynamic TLS: not in milestone 10; static TLS only. (a), Kim
  44; 1.2 (item 9), 2.4.
- **D12.** Race granularity: per byte, with bit-field runs as one
  location for declared bit-field accesses (R9); character-pointer
  writes to different bytes of a run are checked bytewise (1.2.11). (a), Kim 43; 1.2 (item 11).
- **D13.** `atomic_init`: a relaxed atomic store (option (b), a
  non-atomic store as C17 says, would need R10, 4.5). (a), Kim 43; 1.2
  (item 12), 3.2, 4.5.
- **D14 (resolved by coordinator ruling). How closely must the library
  contracts follow the pinned glibc's internal paths?**
  (a) Path-exact everywhere: every glibc path's byte spans and locked
  instructions, from disassembly.
  (b) Opaque synchronisation objects whose bytes the program may not
  access at all.
  (c) Opaque synchronisation objects, path-exact `libatomic`.
  *Ruling: the opaque-readable variant of (c).* Each library call's
  runtime access to a live `mtx_t`, `cnd_t` or `once_flag` that it accesses through a
  pointer is one whole-object `objAcc` per object and step (7.1.4p5 lets the call access the object it is passed, and C17 does not fix which of its bytes the library modifies, so a conflict with any byte is C17's reading) (a handle
  passed by value is not accessed: `thrd_join` looks it up, and
  `thrd_equal` compares the raw values) (a read where it changes nothing, otherwise an update with
  bytes the environment chooses), atomic for race detection, except
  `mtx_init`'s and `cnd_init`'s ordinary initialising write (2.2); an
  output write such as `thrd_create`'s `*thr` is an ordinary write with
  origin `prog`, not atomic, so two unordered ones race (5.1.2.4p35); a
  program read of the bytes is defined and unspecified (not undefined,
  since C17 defines reading any object's bytes through `unsigned
  char`), and races with a concurrent call that updates the object
  (not with a read-only one); a program write of the bytes is an
  ordinary write (a `once_flag` is out of the program's reach, and an
  `mtx_t` or `cnd_t` is never copied by value, part B 2.2's refusals),
  and a later call follows part B 2.2's rule for it. Path-specific spans, contended writes and bookkeeping are
  not modelled. The calls carry no `drain` (a barrier the hardware
  might not execute would forbid real executions; a missing one only
  adds target behaviours). `libatomic` was path-exact under this ruling; the scope ruling of
  2026-12-17 replaces that with the one-step premise (5.2,
  `docs/TRUST.md`). Section 2.2.

- **D15.** The reading of 7.17.3p13: acyclicity (sequenced-before ∪
  reads-from acyclic); the C17 corollary's p13 claim is narrowed to it.
  (a), Kim 43; 1.2 (item 2).

## 11. Cross-repository requests (drafts; item 3 filed as kim-em/lean-c-frontend#228)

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
>    of `undefined`, (a), on the outcomes that do not end in
>    `nonmem_load` or `nonmem_store` (we treat those as faults, so their
>    continuations, which take a replacement `DataMem`, are out of
>    scope; `Effects.Footprint` makes them terminal), the final `dmem` has the initial domain and
>    equals the initial `dmem` outside the spans of the
>    `require_write_access` effects the step issued; (b) two memories
>    that agree on the domain at every read and write span, and on the
>    contents at every completed read span (not a rejected one), give the same hooks and the same
>    outcome up to memory, through a faulting outcome's prefix too (the
>    spans being a reference execution's), with final memories, on a
>    successful outcome, that agree on the write spans (the spans are the
>    hooks', a rejected access's included: the lifted version, 5.5, adds
>    agreement on permissions and mappedness at the first rejected span).
>    Mappedness must be part of it: `MachineData.store` probes its
>    destination with `Mem.loadInt` after the write hook, so unmapping a
>    written byte turns a store into `nonmem_store`. (c) Each write is
>    preceded by its `require_write_access`, and **each architectural
>    read by its `require_read_access`**, including the reads made
>    before a failing outcome, so the read spans of (b) are every byte
>    the instruction reads architecturally (5.5); a store's destination
>    probe (the `Mem.loadInt` above) is no read and needs no read hook,
>    only the mappedness agreement of (b). A statement shape:
>    `theorem step_footprint (e) (s) : Effects.Footprint (e.step s .done) s.data.dmem`
>    (with `.done`, as the lifting uses it: an arbitrary continuation may
>    change memory with no hook),
>    with `Effects.Footprint` defined over the `Effects` tree, for (a)
>    and (c), which concern one execution. Clause (b) compares two, so it
>    needs a **relational** statement alongside: for two machine states
>    with the same executable and PC, equal on all non-`dmem` state
>    (registers, flags, `fsBase` and the rest), and the same resolutions
>    of `Effects.undefined`, whose memories agree on the contents at
>    every completed read span and on mappedness at every read and write span, the
>    two executions produce the same hooks and outcome up to memory, with
>    final memories that agree on the write spans on success (a faulting
>    outcome has no final `dmem` to compare).
> 2. **A classification of instructions**, `Instr.lockedAccess` (the
>    `lock` flag, or `xchg` with a memory operand), `Instr.isMfence`, and
>    `Instr.weakStores` (fast-string `rep movs`/`stos`, non-temporal
>    moves), with the SDM section each follows. These can live in the
>    fork or in `lean-verified-asm`, as you prefer.
> 3. **Per-access contracts of the atomic building blocks**: for each
>    block (load, store, exchange, RMW, compare-exchange, fence, at each
>    order and width), the sequence of its memory accesses to the atomic
>    object (address, width, plain or locked, read or write, and the
>    instruction making it), and, for compare-exchange, its accesses to the caller's `*expected` (the load before the locked instruction, the store after a failure) at their positions in that sequence, in addition to the sequential contract. Your
>    PLAN.md says that the mapping's correctness across threads is
>    "tested, not proved". We will prove it here from these sequences, and
>    need nothing more from you for that.
>
> C5 (the TSO model) uses items 1 and 2 and C7c (the mapping theorem)
> items 2 and 3; neither waits for them: until they land we prove the
> footprint property, and define the classification, locally for the
> instructions the compiler emits, with C5's decoded-instruction
> controls, which meet C5's dependency, and C7c proves item 3's
> per-access sequences (where a compare-exchange block reads and
> writes `*expected` relative to its locked instruction) locally for
> the blocks the compiler emits. The upstream versions replace
> the local ones when they land.

A second request, to `kim-em/lean-c-frontend`, label `cross-repo`:

> **[from lean-verified-c-compiler] Two atomics questions: `atomic_init`,
> and generic-helper call sites**
>
> 1. (Withdrawn by the 2026-12-17 narrowing ruling: our intake now
> refuses every `volatile` atomic before lowering.)
>
> 2. (Only if we decide to treat initialisation as non-atomic; our
> current proposal treats it as a relaxed store, as GCC does.)
> `__c11_atomic_init` is elaborated as a relaxed `atomicStore` (lock-free
> objects) or a generic `__atomic_store` call (`LeanCFrontend/Elab/Body.lean`,
> the `"__c11_atomic_init"` case). C17 7.17.2.2p3 says that
> initialisation "does not avoid data races; concurrent access to the
> variable being initialized, even via an atomic operation, constitutes
> a data race". So, under that decision, the initialisation's access
> would take part in race detection as a non-atomic access would; C17
> specifies initialisation, not an ordinary assignment, and permits
> additional implementation state (7.17.2.2p2). Could the elaborator
> emit a dedicated initialisation node, documented in `docs/AST.md`,
> whose access the semantics can treat that way?
> GCC 11's `<stdatomic.h>` expands the public `atomic_init` macro to a
> relaxed `atomic_store_explicit`, so this also needs the frontend's
> own definition of the macro. A test, through the driver with the
> public macro: the AST of `atomic_init(&x, 1)` for an `_Atomic int`,
> and of `atomic_init(&s, v)` for an `_Atomic struct S` of 16 bytes
> with `v` a `struct S`, contains no atomic node and no `libatomic`
> call.
>
> 3. (Filed separately as kim-em/lean-c-frontend#228; landed as `ExprNode.call`'s `generated` flag, pinned on main by #526.) Could the
> elaborator report, with each unit, the call sites its
> builtin lowering generated for the generic helpers (`__atomic_load`,
> `__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange`):
> the function and the call's position in the AST? A handwritten call
> to the same symbol has the same AST, so only the lowering can say
> which calls it made. A test: a unit with one builtin `__atomic_load`
> of an `_Atomic int` with a runtime order reports one site, and a unit declaring the
> symbol through an `asm` label reports none.
>
> Item 2 is conditional on decision D13 of `lean-verified-c-compiler`'s
> `docs/design/CONCURRENCY.md` (milestone 10); item 3, landed, supplies the generic helpers'
> provenance premise (6.2).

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
- **Round 89, finding 1: the relocation forms of the helper-symbol
  link check.** The call-site relocations of lowered helper calls
  (`R_X86_64_PLT32`) and the loader's binding (`R_X86_64_JUMP_SLOT` in
  `.rela.plt`, with the driver's eager-binding and retained-relocation
  flags) are checked separately, and the positive fixture runs through
  the final link (1.2.13).
- **Round 106, finding 1: `thrd_exit` inside a TSS destructor.** On the
  pinned glibc a destructor that re-arms its key and calls `thrd_exit(9)`
  on its fourth invocation restarts the destructor passes (four more
  invocations), and the join succeeds and stores 9 through `res` rather than the start routine's
  7. The restart, the fresh pass budget and the replacing result are settled (departure 1.2.30, 2.1); the implementing PR adds the runtime transitions and that regression.
- **Round 124: the follow-ups that lift Part B's stated restrictions**
  (decision 72; `docs/C-SEMANTICS.md`'s less-defined table): a join
  contract that defines a non-self `thrd_join` of a thread another join is
  waiting on (2.2); one that defines a call on a mutex or condition
  variable whose bytes the program overwrote while live, a pending call's later phase on it, a call on a byte copy of one, and a write into or end of one's storage while 2.2 counts a call on it pending (#414); every `errno` access of an allocator call left out of race determination (7.22.3p2; #428, 2.2); a foreign-side registration obligation for a lent block a unit frees or reallocates (#482, 2.2); the inline compare-exchange over padding or unspecified non-trapping bytes (#504, Part A 3.1), for every inline or sequential compare-exchange form C6 or a later PR admits (a helper's resolving comparison is 3.1's corollary exclusion instead); every `wrong` verdict reached only through a Part B runtime departure (1.2's end, items 29 to 36; #477) not reported `wrong`; a source model that keeps the automatic objects still
  live when a thread-ending call (`thrd_exit` or a foreign one) begins live until its
  thread terminates (1.2.21). Each lifts its restriction and its 6.2
  exclusion (the runtime-departure item lifts only the verdicts; the exclusions 6.2 makes for them stay); an intake refusal in its place would discharge the
  decision-72 blocker but not the exclusion, which goes only when the
  corollary's domain is the admitted units' or the semantics changes.

**Deferred to implementation** (part A; coverage, ordering detail,
witness-list completeness and wording, settled at the round-134
checkpoint, for the implementing PR to fix where Lean checks the rule):
- round 134 #6: which drains are separate transitions and which effects
  issued inside a grouped step its linearisation absorbs, one boundary
  for 5.2's rule and C5c's statement;
- round 134 #10: an SC access consults the frontier for its own location,
  an SC fence imports the whole view (1.2.5, 3.6);
- round 134 #11: project a widened bit-field's records to one source
  action before the replay's pair correspondence (4.4, 3.1);
- round 134 #12: the result-used bitwise row of 7.1's table carries the
  `_Bool` restriction;
- round 134 #13: 7.1's executable mapping regressions go to C7c, or the
  PR that first provides their prerequisites;
- round 135 #1: where replay places a join's `*res` store relative to
  join completion (7.26.5.6p2) in the 3.1 witness;
- round 135 #2: "every concurrent step runs a sequential step" (3.1,
  3.3) includes compare-exchange's separately scheduled phases;
- round 135 #4: 2.2's drain summary points to 5.2's unmapping drain;
- round 135 #5: how replay represents a non-atomic read's initial value
  with no prior write (fresh `malloc` bytes; 5.1.2.4p20, 7.22.3.4p2);
- round 135 #6: 3.2's inline flag-builtin pointer goes to the frontend's
  flag-builtin elaboration, not 4.5;
- round 135 #7: 5.2's page-granular mapping and primitive `afence`
  rules sit at the environment-rule level, not under `libatomic`;
- round 135 #8: 7.1's table is the proposed mapping, GCC's sequences
  examples (GCC 11.5 uses `xchg` for some result-used fetch-ops);
- round 136 #5: the inline flag clear with a constant `consume` is
  accepted at the current pin and made `seq_cst` (GCC emits `xchg`),
  while GNU `__atomic_clear` still refuses it (1.1, 1.2.14);
- round 136 #6: 1.2's compare-exchange writability departure applies to
  the GNU path; a public C17 call on a `const` object already has an
  invalid argument (7.1.4p1, 7.17.7.4p1);
- round 136 #9: #146's pointer-fetch conversion is fixed at the current
  pin; restate or lift the 1.4 refusal and 7.1's regression;
- round 136 #10: #163's `__sync_val_compare_and_swap` rationale is
  obsolete at the current pin (success write-back, `casOkWB`); carry
  that case into the phase and lowering obligations when the
  compound-literal refusal lifts;
- round 136 #11: value-form helper calls (`__atomic_store_n`,
  `__atomic_exchange_n`, `__atomic_compare_exchange_n` with a runtime
  order) also need the `.compoundLit` refusal lifted, beside #228;
- round 136 #14: R14's regression uses a value form
  (`__c11_atomic_compare_exchange_strong` or a `buffer = false` node),
  since the public macro hits the wrapper and buffer refusals;
- round 137 #1: 1.2.8's clock invariant is stated over the normalized
  sequencing 3.1 uses, not the original program (6.5.16p3);
- round 137 #2: 1.2.9's dropped runtime `weak` is historical; at the
  current pin it is evaluated at the supported sizes (#160 stays);
- round 137 #3: 1.4's `__atomic_always_lock_free` example uses
  `(_Atomic int *)p` from a `void *p`, where GCC gives 0 and the fold 1;
- round 137 #4: 2.2's explicit `EnvOp.drain` versus the locked
  instructions that drain (5.2's helper forms);
- round 137 #5: 3.1's `aligned_alloc` example names both allocator
  witness endpoints, the later `free`'s release included (7.22.3p2);
- round 137 #6: 5.2's generic word-path observation is the runtime
  binary's, its grouping a premise, not a C5 check;
- round 137 #7: 7.3's speculative load cites 5.2's x86 load rule for
  the target and C17's NOTE 20 only for the source caveat;
- round 138 #8: 3.7's fence litmus row cites the fence clauses
  separately (7.17.4p2, p3, p4) per pattern;
- round 139 P3: the state sketches of 2.2, 3.2 and 5.2 show where a
  channel release's identity, writer, key and drain status live,
  reconciled with 2.2's channel rule when the types are written;
- round 144 #1: items 7 and 23 state the block-level writability rule alike;
- round 144 #2: the census mirrors N2's execution predicate for foreign unions;
- round 144 #3: the RMW mapping notes name the formats the sequential rules support; round 148: the flag-clear summaries describe the pinned lowering (`consume` is permitted, 7.17.8.2p2); 1.2.9 labels the dropped `weak` evaluation historical; item 23 cites item 7's block-level writability; the 4.1 label inventory lists CAS under `casOk`/`casFail` only; the R14 fixture uses a value-form CAS; C5's check validates the model, and the binary observation and grouping premise are named where they enter; 7.1's table is the proposed mapping, with GCC's sequences as examples; the census references 1.4's full gate list; SOURCES states the one-byte test-and-set footprint; the TRUST premise puts its boundary qualifier first; round 163: 1.2.9 dates the runtime-`weak` drop and keeps the refusal; 1.2.14 and 1.1 distinguish the flag function's promoted `consume` from raw `__atomic_clear`'s refusal; the pointer-fetch and `__sync_val_compare_and_swap` rationales follow the current pin (size-type conversion, the write-back form, the remaining `casOkWB` and compound-literal gates); N8(b)'s temporary has the frontend's unqualified type and N8's opening quantifies over paths that reach the prefill; 4.1 and 7.1 say the prefill makes no race record and member steps take 3.3's check; the R14 fixture names the value-form node; 5.2 moves `Open.Scribble` and the inline acquire fence out of the `libatomic` list; 5.5 says completed reads; 7.1's bitwise row is disjoint from the `_Bool` row; the partial-drain example uses one two-byte representation read; SOURCES records `__atomic_test_and_set_4`'s `xchg %al` and `atomic_signal_fence`'s `endbr64; ret`; round 162: C6/C7's lowering checks include a drain-distinguishing case (old non-zero padding in a reused slot, the address passed out while the prefill is buffered, a live foreign peer reading a prefill-only byte); COMPLETENESS's census is partial (address-use, #228 and type-layout gates are 1.1's and 1.4's); SOURCES states `__atomic_test_and_set_4`'s one-byte footprint and `atomic_signal_fence`'s `endbr64; ret`; round 161: C6's N8 tests include the synthetic two-store `__initv` negative, a positive of the frontend's single-store shape and a switch-entry control, beyond the parse-level `slice.goto-reinit`/`slice.jump-init` guards; round 160: actual member accesses during an initialisation follow 3.3's happens-before check (5.1.2.4p35, the join edge of 7.26.5.6p2), the prefill alone making no race record (4.1, 7.1); round 159: `Red.litStartAgg`'s first-evaluation zero stores to a compound literal's padding need 7.1's drain when `slice.expr`'s compound-literal refusal lifts; round 158: 7.1's floating-point note presents the Annex F `feholdexcept`/`feupdateenv` lowering as an example (footnote 115); round 157: the generic-helper gate summary names the temporary-wrapper gate; the pointer-fetch and pointer-valued `__sync_val_compare_and_swap` rationales follow the pin; the lock-free-query example uses `(_Atomic int *)p`; the misalignment citation is narrowed; the volatile phase summary includes one-event failures (`++v` at `INT_MAX`); the `AtomicAcc.casOk` comment (pre-existing); round 156: the commutation sentence names its CAS phases; round 155: the lifetime summary includes a VLA scope exit by backward `goto`; the operation-list summary names `syncAcq` with `spawn`; the `AtomicAcc` representation note (pre-existing); round 154: the implicit-entry explanation names `Mem.Decode.indet`; the sequential-step summary describes independently scheduled CAS phases; round 153: COMPLETENESS marks the census partial; TRUST and 5.4 include a `free` between parts of a split access with races; 2.2's mutex edges are on program-object locations (5.1.2.4p6); 994 qualifies a peer stop before an `AtomicStep`; 4.5 points to the `derefAs p ucharT` flag lowering; 2590's same-thread reuse follows FIFO order; 2984 cites 5.2 for x86 loads; the separated-field test splits lowering from litmus; the sequential summary lists volatile exchange (pre-existing); round 151: 3.3 states the direction of lifetime-only checks; the VLA stride phase takes the held-read principle by reference; 5.2's single-copy explanation includes lifetime violations; round 150: the channel summary points to 5.2's locked-operation and unmapping drains; 5.2's opening uses C5c's prestate boundary for drains before a locked helper; the negative byte-fetch gate's rationale and regression path reflect the pin's fix of #146; round 149: the introduction assigns §12's first list to Part A; 1.2.5 states the per-location rule for SC accesses and the whole-view rule for SC fences; 3.7's fence patterns name the store each read observes (7.17.4p2-p4); 4.1's comma example cites 6.5.17p2; D14 points to 2.2 for a representation read's value; C-SEMANTICS's future-concurrency paragraph points to 3.3's phased rule;
- round 147: 4.1's label summary lists compare-exchange under `casFail`; the census adds the `_Atomic(enum)` layout and runtime-`weak` gates; TRUST's boundary qualifier leads the helper premise;
- round 146: 1.2.7 cites N2176 6.7.3p7; the bit-field lowering regression belongs to the lowering PR (7.3);
- round 145: the seven P3s of the round-145 review (introduction's §12 pointer, census `_Atomic` aggregate refusal, flag-clear staleness, comma citation, R14 regression spelling, Kraken pin, sized test-and-set registry);
- round 141 #1, round 142 #9: the regression for 3.3's lifetime-only
  record: a foreign free ordered after A's writes, B's unordered `p + 1`
  on the freed block gives `envWrong`; for the precedence case, one
  reduction makes both checks (`slot += 1` with a ready right operand,
  an unordered program write to `slot` and an unordered foreign free of
  the pointee), which stays `wrong`;
- round 142 #6: 1.1's same-span rationale admits qualified access to
  one atomic object (`_Atomic int *` and `const _Atomic int *`, 6.5p7),
  both on the same history;
- round 142 #7: 5.2's same-thread reuse paragraph: later writes to a
  reused region follow the pending stores in FIFO order (`calloc`
  supplying its zeroing writes); allocation writes no bytes
  (7.22.3.4p2);
- round 142 #8: `docs/SOURCES.md`'s sized-symbol row records that
  `__atomic_test_and_set_4` touches one byte (`xchg %al`), as 5.2 does;
- round 140 #6: 1.2.2's and 3.7's dependent IRIW example hands the
  readers' results to the fifth thread by join or atomic slots;
- round 140 #7: the rejected-step replay keeps an acquire's selected
  reads-from entry even when it records no new value (5.1.2.4p11, p35);
- round 140 #8: the replay drops an implicit entry no read selects and
  no C17 side effect supplies, keeping the modification order (5.1.2.4p7);
- round 140 #9: R12's write-permission failure class includes exchanges
  and modifying RMWs on a read-only destination (6.7.3p7);
- round 140 #10: 5.5's footprint theorem counts data reads; a Kraken
  store's mapping probe is a domain check on its announced write span;
- round 140 #11: `docs/TRUST.md`'s late-mapping example states that a
  foreign page whose permissions differ from the image's violates the
  premise.

### Deferred to implementation (Part B)

From round 134 (the checkpoint ruling), a finding about a rule's exact
coverage, ordering detail, witness-list completeness or imprecise
wording is a line here; the implementing PR settles it in Lean.

- Round 134, part 1 #1: 1.2.29, 2.2 and `docs/C-SEMANTICS.md` cite round 124 for the once-flag refusal; the final rule (every use of `f` but `call_once`'s `&f`) is round 125's.
- Round 134, part 1 #5: 2.2's mutex byte-read example ("see any bytes") means the representation the library chose at its update, read as the visible write (5.1.2.4p20).
- Round 134, part 1 #6: 2.2's indirect-call dispatch gives the named contract to indirect calls intake admits (`&mtx_init` and `&call_once` are refused).
- Round 134, part 1 #8: 2.2's `call_once` refusal excludes inline-only definitions (6.7.4p7), not `static inline` ones with a retained definition.
- Round 134, part 1 #9: 2.2's by-value refusal covers copying an aggregate containing an `mtx_t` or `cnd_t` at any depth, as `docs/COMPLETENESS.md` words it.
- Round 134, part 2 #8: §8's `lean-cc` mixed-compiler litmus runs need C6 and milestone 9's lowering, not C5 alone; C5b keeps the TSO model and native runs.
- Round 134, part 2 #9: 2.3's `errno` examples: model tests in C4a, the named-call (`strtol`, `__errno_location`) regressions in C4c.
- Round 134, part 2 #10: §7.2 step 3(c)'s intervening unordered write is one where at least one of the two accesses is non-atomic.
- Round 134, part 2 #11: `docs/SOURCES.md`'s POSIX row should cite XBD 4.12 for #371 directly, not through D10.
- Round 135, part 1 #5: 2.1's exit cleanup: the pinned `_IO_cleanup` flushes and unbuffers, and the streams' closure takes effect at the terminal event (7.22.4.4p4–5).
- Round 135, part 1 #12: a successful `realloc` of an mmapped block can leave `mremap`'s `errno` (7.5p3); C4c's contract covers it.
- Round 135, part 1 #13: 2.2's tests: C4c owns the contract tests, C6 the `Intake` tests and mutants (the `tss_delete` address refusal).
- Round 135, part 2 #9: 2.6's `weakOf` reference points to 1.2.13 and 1.4, where the refusal is recorded.
- Round 135, part 2 #10: 6.2's `Tso.PageMapped` guard check adds the page layout to `Open.LinkLoaded`'s existing `guardMin` width check.
- Round 135, part 2 #11: §7.2's publication obligation uses 3.4's full view, entries the thread has read included (5.1.2.4p27).
- Round 135, part 2 #12: `threads_tls.c` calls `printf`, which 2.6's stdio refusal refuses; C6 adapts it to report by exit status.
- Round 135, part 2 #13: if D13 is reopened, the `atomic_init` test requires the dedicated node with its object and value.
- Round 136, part 1 #1: the 1.2.30 regression adds a truncation case: two keys with non-null values, the first destructor calls `thrd_exit(9)` without re-arming, the second is skipped (C4c), excluded by C6.
- Round 136, part 2 #1: 2.3's repeated `__errno_location` returns the same block during the thread's lifetime; the retained actor's case is 5.2's.
- Round 136, part 2 #8: §8's `threads_tls.c` checks TLS instances and the atomic lowering path, not overlapping RMWs; the adaptation starts both workers before either join.
- Round 136, part 2 #9: §9's C4c row admits generated calls at the accepted recorded sites, not every call to the four generic symbols.
- Round 136, part 2 #10: §11's negative site fixture calls the assembler alias with the helper's signature and asserts no generated site.
- C6: intake test plus mutant for the stdio refusal (2.6), one case per refused form.
- Round 148, part 2 #3–#5: the #414 summaries in 6.2, §12 and C17-PROFILE point to 2.2's predicate, keeping its completed-`cnd_destroy` exception.
- Round 148, part 2 #6: the conditional `atomic_init` fixture keeps an admitted scalar in the driver and checks the aggregate at the frontend boundary.
- Round 137, part 1 #4: 2.1's and 2.4's displayed `spawn` constructor carries the optional reservation `r` that 2.2 and C2e give it.
- Round 137, part 2 #8: 6.2's guard text credits `Open.LinkLoaded`'s existing `guardMin` width check; `Tso.PageMapped` adds only the page layout.
- Round 137, part 2 #9: §3.1 supplies the replay and witness criteria; §6.2 enumerates the corollary's hypotheses.
- Round 137, part 2 #10: the frontend's two-thread TLS and atomics fixtures: milestone 9's exit tests take the sequential portion, C6 the admitted-profile end-to-end run.
- Round 137, part 2 #11: §11's two item 3s are named by repository (frontend #228; assembler building blocks), and §7.2's reference says which.
- Round 137, part 2 #12: the #414 summaries in C17-PROFILE, 6.2 and §12 include the new object of an in-place `realloc`, as 2.2 and the C-SEMANTICS row do.
- Round 138, part 1 #1: the once-reset regression retries with a distinct initialiser (records `A` then `thrd_exit`, then `B`) and asserts `A, B`.
- Round 138, part 1 #4: 2.1 states the live-key check for ordinary `tss_get`/`tss_set` (7.26.6.3p2, 7.26.6.4p2), with the destructor-entry cutoff as the extra condition.
- Round 138, part 1 #5: the hosted-main paragraph cites `CStep.mainRet` for the conversion to `exit`, `C.MainDef` for the shape.
- Round 138, part 1 #10: 2.2's `readRep`/`writeRep` are the abstract byte transfer of a moved `realloc` (7.22.3.5p2); the `mremap` path is C4c/C5c's.
- Round 138, part 2 #12: §10's aggregate-helper fixture item names the admitted widths and §9's recorded-site gate.
- Round 139, part 1 #1: the opening's Part B map names item 13, the edits to items 22 and 26, departures 29–36 and the retired entries 37–38.
- Round 139, part 1 #3: 2.2's program-byte-read paragraph applies to `mtx_t` and `cnd_t` only; a unit cannot form `&f` for a `once_flag` outside `call_once`.
- Round 139, part 2 #10: §7.2's SC-fence step names the stores sequenced before that fence on the fencing thread (7.17.3p9–11).
- Round 139, part 2 #11: §8's pthread refusal fixtures drop the unit's `printf` (the stdio refusal) and assert the pthread diagnostic.
- Round 139, part 2 #13: §11's unary footprint draft concludes on final memory for successful outcomes only, keeping the hook-prefix obligations on faults.
- Round 140, part 1 #5: 2.1's retained-pointer explanation and thread-end summary say "points into or just past" (6.2.4p2).
- Round 140, part 1 #6: 2.1's foreign-start summary: the foreign start routine's own entry and return have no `callIn`/`retOut`; its nested calls into units do.
- Round 140, part 1 #7: 2.1 and its C-SEMANTICS summary say a handler that evaluates a thread-local designator (not `sizeof`, 6.5.3.4p2).
- Round 140, part 2 #8: C6 lifts `slice.global`'s thread-local refusal only once TLS-aware lowering and emission (local-exec, initial-exec) have landed, as for the atomics.
- Round 140, part 2 #11: an admitted `__assert_fail`'s diagnostic is an environment effect that may wait for `stderr`'s lock as a pending call (2.5); the abort is the terminal event if reached.
- Round 155: **the model may define some C17 races in exit processing** (a documented departure, `docs/C-SEMANTICS.md` c17-142): part 1's P1 (a release sequence continued across `threadEnd` by a handler's store, ordinary or after a release fence) is P3 under the round-154 freeze, the corollary missing a C17 race, not a C17-defined program made wrong; C6's exclusion checks add both witnesses to 3.1's removal test. Part 1's P3s (the direct `pthread_create` of an exported unit function, `calloc`'s early `ENOMEM` for products that fit, `readRep` for `mremap`'s moved prefix) and part 2's (the seeded `errno` example's `__errno_location` call, TRUST's termination premise for a peer's `abort`, 6.1's silent helper thread under item 16, 7.2's relaxed read before a boundary, the post-#228 generic-symbol gate wording, the `idiv` fault in the Kraken request, the frontend alias test, the once-reset fixture).
- Round 179 (the stop round under ledger 92): its P2-rated items are P3 (premise refinements for glibc and loader internals, patches of the previous round's premise); all but one are applied: no unit function runs before `e_entry`; the descriptor exception covers the `setuid` family and a foreign `dlopen`'s initial-exec TLS copy; the quick-exit block counts earlier foreign registrations; `inet_ntoa`, `__res_state`, `dlinfo` and `dl_iterate_phdr` join 2.3's TLS-result refusal; "exit entry", "unselected entries", the #504 noun and TRUST's self-word reference are applied. 6.2's sketches still name `Compiler`/`Opts` (C6 states them over the concurrency entry, 6.1 and 6.2's profile hypothesis; round 161); the rest repeat earlier rounds'.
- Round 178: part 2's new P3s (C6 gives each flagged AST occurrence its own `SiteId`, `Program.helperSites`' source coordinate for diagnostics only, with a duplicate-coordinate `#line` regression; the frontend pin is qualified as main's, applied; TRUST's `e_entry` example is a worker still live there, applied); the rest repeat earlier rounds'. Part 1 #2 and #3: C6 tests a constructor's pre-entry `atexit`, `at_quick_exit` and destructor-key `tss_create` through a unit as outside the `e_entry` premise, and a constructor's foreign `atexit` handler and null-destructor `pthread_key_create` as inside.
- Round 177: part 1's new P3s (2.2's opaque-argument exception waives only the pointed-to storage check, the ordinary value checks stay; 6.2's representation hypothesis points to 2.2's pending-call case); part 2's #504-row noun; the rest repeat earlier rounds' (the stream closure is round 135, part 1 #5). Part 2's two `CFrontend/Elab` path P3s are declined: the branch's and origin/main's frontend pins have `LeanCFrontend/Elab/`.
- Round 176: part 1's P3 2.1 #7 (C4c gives the narrowed key-reuse premise a negative control, a foreign deletion then a unit's reuse inside a pass, `envBad`, and a positive one, a foreign deletion with no reuse, admitted); part 2's pre-existing C17-PROFILE handoff item goes to #337; the rest repeat earlier rounds'. Also (coordinator): lvcc #483's frozen-AST path admits a surviving frontend-lowered `__atomic_*` call as an ordinary foreign call under `Contract.any`, sound with one thread; C4c and C6 revisit that reading on both the source and the frozen path, since TRUST plans each helper as one atomic step.
- Round 175: part 1's P3s: the null-destructor exclusion names the last value stored for the key in the thread running the destructor (1.2.31, 6.2, C-SEMANTICS); 6.2's `thrd_create` example names the late `clone` failure beside the early one; 2.2's entry check covers function-pointer arguments (a null `func` for `thrd_create`, `atexit` or `at_quick_exit` is `wrong` at entry, 7.1.4p1; the pinned `atexit(NULL)` aborts), with an `atexit(NULL)` regression; the `thrd_join` `*res` store cites `nptl/thrd_join.c` and the self-join probe, not an address; D14's items 2 and 3 name `mtx_t` and `cnd_t` only; part 2's P3s 3 and 4 (`dlinfo`'s `RTLD_DI_TLS_DATA` output and `dl_iterate_phdr`'s `dlpi_tls_data`: 2.3's TLS-result refusal covers outputs and callback arguments); part 1b's P3 3 (the key-deletion premise narrowed to a unit's `tss_create` reusing the freed slot) is applied; the rest repeat earlier rounds'.
- Round 174: part 1's P3 (C6's `__libc_single_threaded` getter fixture keeps its pre-creation negative and, for the success and early-failure variants, asserts `thrd_create`'s status before the first handoff, then `envBad` at it); part 2's P3s on the one-past wording (6.2's early-unwind and last-thread summaries, C-SEMANTICS' and C17-PROFILE's early-retirement entries) and the c17-46 callback case are applied; its new ones: 2.4's trace summary says `spawn`'s base and reservation match on both sides and points to 6.2's trace relation; 2.5's lift restriction names exit entry (`exitEnter`: a foreign `main`'s return, a pending foreign call entering `exit`), not process entry; 2.6 says a failed helper comparison resolves the entry it selects (3.4) and unselected entries keep their undefined bytes; the rest repeat earlier rounds'.
- Round 173: part 1's P3 (an exit handler after unjoined threads end: the pinned runtime's locked `__nptl_nthreads` decrement publishes each ending thread's writes, which the last thread's clock does not carry; a #477 row, with the two-writer regression) and part 2's P3s 1 (`inet_ntoa` and `__res_state` named in 2.3's TLS-result list), 2 (2.4: every environment write to a tracked slot is a checked operation; a unit's `errno = ERANGE` is a compiled store), 4 (2.6: a later access under retained authority is `prog`, on the accessing thread's clock), 8 (6.2's closing ABI sentence points to the snapshot-erased `retOut`, the call metadata and the live TLS ranges), 13 (`threads_tls.c` keeps both workers live by an atomic rendezvous), 23 and 24 (SOURCES indexes the POSIX pages and pinned-binary probes for `strerror_l`, `strsignal` and `dlerror`); the rest repeat earlier rounds'.
- Round 172: part 2's P3s 5 (`__madvise`'s `EINVAL` `errno` write under 2.3's rule) and 16 (C-SEMANTICS' #504 row: the helper's comparison resolves those bytes); the rest repeat earlier rounds' (7 and 8, round 162; 18, round 161); C4c's `strerror` boundary test (rounds 162, 171) covers `strerror_l`, `strsignal` and `dlerror` too.
- Round 171: part 1's P3s (1.2.13's `__atomic_test_and_set_N` byte access stated for an admitted symbol; 1.2's inventory points to the exit-processing departure, `c17-142`; 2.1's start-return and hosted-`main` rules spell `Event.retOut v mem`, whose snapshot contracts see) and part 2's (SOURCES' POSIX row indexes XSH `_exit`, `wait`/`waitpid` and 2.9.2, and XBD 4.12; TRUST's system-call named instances say a futex outcome adds no fatal path and completion follows the contracts' own conditions, so a valid join of a non-terminating worker may wait forever; the rest repeat earlier rounds'); C6 tests the `__libc_single_threaded` refusal (a reference refused, a unit without one admitted; a foreign getter returning `&__libc_single_threaded`, read before and after a `thrd_create` that succeeds and one that fails early, is `envBad`), and C4c's `strerror` boundary test (round 162) uses a foreign wrapper returning a copy that outlives the thread as the positive control.
- Round 170: C4c checks the futex-retry case of TRUST's system-call premise by placing a worker's termination between `thrd_join`'s TID load and its wait (the pinned `__pthread_clockjoin_ex` reloads the TID on `EAGAIN`), with contended `mtx_lock`, `call_once`, `cnd_wait` and `cnd_destroy` as further instances; C6's regression for the concurrent snapshot relation is the buffered-peer return (6.2).
- Round 169: part 1's P3s (2.1's start-argument retention limited to values a source call supplies, a foreign `pthread_create` argument decoded by `callIn`'s ABI rule; the rest repeat earlier rounds') and part 2's (SOURCES' pinned-glibc index gives the `rseq` registration's fatal path and the probe behind TRUST's system-call premise; the rest repeat earlier rounds', among them the seeded-record example, round 141 #8; the guard summary, round 161; the helper example's termination premise, round 143 #5).
- Round 168: part 1's P3s repeat earlier rounds' (the C4c/C6 test split, round 135 #13; the round-125 once-flag citation, round 134 #1; the hosted-startup citation, round 162; `tss_create`'s "on success", round 151; the last-thread self-join summary, round 161; `calloc`'s early `ENOMEM`, round 155; the by-value aggregate wording, round 134 #9), and so do part 2's except one: 2.5's event-interface summary says that concurrency tags events, adds `threadEnd` and extends the call constructors.
- Round 167: part 1's P3s (1.2.31's null-destructor regression controls slot order, a visited and an unvisited slot; 2.1's shared registration cutoff tested from both APIs, with a pre-cutoff control; 2.2's `call_once` rerun test with nested resets, inner before outer, and an already-waiting caller) and part 2's (2.3's private-`errno` example without `free`'s restore; 2.6's "never does" holding the entry and the copy unchanged; 6.1's last-thread handler trace through the failing prefix; 7.2's SC fence drains the fencing thread's stores and its race inference is limited to a pair with a non-atomic access; the #228 negative fixture calls the alias; the pthread negatives require the pthread diagnostic; the 16-byte `atomic_init` case at the frontend boundary; TRUST's `%fs:0` premise points to 2.4; the rest repeat earlier rounds').
- Round 166 (1.2.31's null-destructor departure now has `c17-141`, `c17-129` being main's alignment entry): part 1's P3s (2.1 cites 6.2.4p4 for TLS and p6-p7 for automatic objects; 2.2's `cnd_wait` first-step list puts the mutex `objAcc` update before `syncRel`; 2.2 calls the zero-size access rule *more defined than C17*, 7.22.3p1) and part 2's (the `c17-142` cost row; 6.2's initial-stack explanation credits `Tso.PageMapped` with the page-layout checks beyond `Open.LinkLoaded`'s `Boundary.guard`, with a fixture past the old width check; 8's `threads_tls.c` adaptation; 11's `atomic_init` node; SOURCES' XSH `strerror`, XSH 2.9.2 and XBD 4.12 rows; C17-PROFILE's milestone-10 blocking entries under the blocking heading).
- Round 165: part 1's P3s (2.1's "only after that cleanup" scoped to a normal exit reaching the end of its handler list, a handler's `_Exit` ending it first, 7.22.4.5p2; 1.2.13's frontend path, `CFrontend/Elab/Expr.lean`) and repeats of earlier rounds' (part 1's relaxed-publication qualification, round 150, and `aligned_alloc` citation, rounds 146 and 157; part 2's nine, rounds 135 to 160).
- Round 164: part 1's P3s repeat earlier rounds' (125 to 163); part 2 found no P3.
- Round 163: the P3s repeat rounds 157 to 162's.
- Round 162: part 1's P3s (a POSIX start routine's return enters the shared termination phase with its value, not `pthread_exit`'s forced unwind; 5.1.2.2.1p1's narrower claim for hosted startup, the pre-`main` restriction stated separately; the allocator ledger check is the machine's, as 2.2's earlier paragraph says) and part 2's (a foreign wrapper returning a `strerror` message to a unit, for C4c's `strerror` boundary; the direct-call dispatch sentence scoped to atomic entry points; 6.2's statement sketches show the concurrency entry's own compiler type; and repeats of rounds 157 to 161).
- Round 161: part 1's P3s (1.2.36's "only" qualified by 7.22.4.3p3–4's capacity; a startup callback's *normal return* leaves the exit mode unchanged; D14 for `cnd_signal` and the destroys as atomic updates, 7.26.4p1 for lock and unlock; the mutex-bytes example with no call pending; the last-thread self-join summary after the foreign-state check); part 2's (the `strerror` and TLS-result refusals apply to resolved symbols, an `__asm__` alias included, with a C6 alias control; 2.4's guard summary cross-references TRUST's main-stack growth; the #228 negative fixture calls its alias; the foreign `.tdata` summary is limited to pointers into foreign private storage), and repeats of round 160's.
- Round 160: the #477 row adds 7.26.6.1p6, 7.22.4.2p2 and 7.22.4.3p2 (part 1); part 2's: the helper-copy versus integer `retReg` decode sentence; the indirect-helper attribution fixture names its non-atomic conflicting access and asserts origins; the lock-free summary points to the operand gate and gives width-dependent address sensitivity; 7.2 cites 5.1.2.4p18 and p20; the validation bullet points to C6's `threads_tls.c` adaptation; C6 names the driver's `__STDC_NO_ATOMICS__` switch; the C4c row says "each accepted generated call at its recorded site"; Kraken's final-memory obligation is for successful outcomes; TRUST's self-word premise cites 2.4; the #428 summary points to 3.3; and repeats of rounds 157 to 159 (the `atomic_init` fixture, §12's opening, "evaluates", the c17-142 costs row, SOURCES' `start_thread` and `strerror` entries, the blockers heading). PLAN's milestone-9 fixture assignment goes to #337.
- Round 159: the decision-72 paragraph at 1.2's end covers part 1's P3s (the null-key clear, `tss_set`'s `thrd_nomem`, the early `atexit` failure, `thrd_create`'s `thrd_error`, `aligned_alloc(3, 64)`) and part 2's skipped-destructor race and `envWrong` attribution, each recorded on #477; C6's intake checklist points to 2.3 (the `strerror` and libc TLS-result refusals); SOURCES indexes POSIX.1-2017 `strerror`'s thread-termination provision and the native probe for the refusal.
- Round 158: the `threads_tls.c` C6 adaptation (exit status, both workers started before either join); the conditional `atomic_init` fixture also requires the initialisation node; §12's opening limits implementation deferral to implementation details; SOURCES lists the normal `start_thread` return and the `pthread_exit` forced unwind separately; the c17-142 costs row and the blockers heading repeat round 157's.
- Round 157: 1.2.13's lowering path and its C4c/C6 test split; "points into or just past" in 2.1's retained-value and thread-end summaries; "evaluates" for the last-thread TLS rule; C4c exercises `errno` during `__libc_thread_freeres`'s allocator teardown; 2.2 cites N2176 7.22.3.1p2 for `aligned_alloc(64, 65)`; the zero-size sentence's "otherwise valid access to the reserved byte"; C-SEMANTICS indexes c17-142 in its costs table; the milestone-10 blockers move under the blocking follow-ups heading.
- Round 156: 2.6 points to TRUST's full helper-termination predicate (a peer's `abort` too); the `threads_tls.c` adaptation; C4d's `atomic_init` test expects a relaxed atomic store under D13; the conditional frontend test asserts the initialisation; §12's opening keeps pinned-runtime counterexamples counted; the census names `h_errno`; 1.2.13's intake diagnostics are C6's; 2.2's generation lookup is by live block and offset.
- Round 154: the `errno` journal at startup; `getpass` as legacy glibc; `Tso.PageMapped` credits `Boundary.guard`; the end-to-end fixtures' paths (`threads_tls.c` adapted); C6 names the driver's `__STDC_NO_ATOMICS__` switch; the `atomic_init` fixture asserts the node; #414 summaries include the bare-`mtx_destroy` relock; the once-reset fixture uses `A` then `B`; "evaluates" for the last-thread TLS summary; the census names the sized test-and-set result gate; SOURCES splits start-routine return from forced unwind; TRUST's `%fs:0` reference is 2.4; C17-PROFILE's #428 summary keeps 3.3's attribution.
- Round 153 (Claude stand-in): TRUST's self-word premise cites 2.4; TRUST lists the driver refusals premise; COMPLETENESS says unused header declarations are not `pthread_` references; TRUST exempts the runtime's own exit-list registrations; the introduction's item-28 sentence, 1.2.29 and 1.2.30's anchors (`c17-125`, `c17-126`), `relFence`'s carry-over, the failed join's `*res` value, 2.1's "a later thread end" wording.
- Round 152: 2.3 says `spawn` journals a new worker's `errno` initialisation and the initial thread's zero is the startup image's (7.5p3); `getpass` is listed under the pinned glibc's legacy interfaces; 2.2's pre-publication creation failure is "before the handle write" (stack or TLS setup); the no-waiter regression places its representation read before the call and checks the pending-call exclusion separately.
- Round 151: `tss_create`'s "on success" covers the registry insertion; `tss_set`'s success gets its own sentence; exit-list selection is "before the handler body begins" (`callIn` for compiled handlers); C4c states a no-waiter `cnd_signal`/`cnd_broadcast` returns `thrd_success` (7.26.3.4p2); the `assert` exception is to the stream gate, not the statement-expression gate; the census points to 2.6's `unsigned char` test-and-set rule; C17-PROFILE's #428 verdict points to 3.3's attribution.
- Round 150, part 2 #6: C6 states the admission dependency of `thrd_create`, `call_once`, `tss_create` with a destructor and exit-handler registration on the slice's function-pointer gate and of `thrd_exit` on its `_Noreturn` gate, with the stage boundary between callback arguments and calls through foreign addresses (decision 50:b); round 150's other P3s (the `free`-restore-free private `errno` read fixture, `threads_tls.c`'s adaptation, the `atomic_init` node assertion, "evaluates" in C-SEMANTICS, SOURCES' two destructor routes, the mutex and broadcast-destroy examples' qualifications).
- Round 145, part 1 #2; round 149, part 1 #4: #428 covers every allocator-call `errno` access (round 149); 2.2's zero-size sentence says an otherwise valid access to the reserved byte is the one the model defines (C17 7.22.3p1 forbids it).
- Round 145, part 2 #1: C4c's regression for 2.2's no-waiter `cnd_signal`/`cnd_broadcast`: an unordered representation read does not race; C6's corollary check excludes the execution (6.2).
- Round 146, part 1 P3: 2.2's `aligned_alloc` size rule cites N2176 7.22.3.1p2 directly, not DR 460.
- Round 146, part 2 #5: §6.1 says "one modelled thread" and ties the silent-helper exception to *Restrictions* item 16.
- Round 146, part 2 #6: §7.2's publication obligation cites 5.1.2.4p18 and p20.
- Round 141, part 1 #3: 2.1's `_Exit(s)` ends with the requested status `s`; the host status is 7.22.4.4p5's (5.2's term).
- Round 141, part 1 #1: C6's corollary check for 1.2.35 uses the shrink-and-tail-reuse case.
- Round 141, part 2 #8: 2.3's seeded-record example publishes `&errno` before any library call accesses the slot's value (`__errno_location` itself is one).
- Round 141, part 2 #9: an admitted `__assert_fail` reaches 2.1's `abort` rule after its diagnostic (in a `quick_exit` handler, undefined by 7.22.4.7p2); C6's terminal-event test keeps that verdict, and (round 166) asserts that the signal-raise step is reached before expecting `wrong`.
- Round 141, part 2 #10: the `thrd_create` departure is status-only; the late path's ordinary `*thr` write (7.1.4p5, 7.26.5.1p2) stays under 6.2's race hypotheses, whose summary names the early and late paths.
- Round 142, part 2 P3 #1: 2.3's foreign `strtol` regression orders the seeded `errno` initialisation before the peer (release/acquire), so only the `strtol` write record can supply the race.
- Round 142, part 2 P3 #2: 2.3's private-read regression uses a model fixture with a private `tlsPriv` read and no later write before sharing, and asserts the read–write pair.
- Round 142, part 2 P3 #3: C6's stdio census includes diagnostics outside `<stdio.h>` (POSIX `getopt` with `opterr` set), refused by 2.6's principle, with a test.
- Round 142, part 2 P3 #6: `docs/SOURCES.md`'s destructor-pass entry gives the normal-return route (`start_thread`, `0x8b169`) and the `pthread_exit` forced-unwind route separately.
- Round 143, part 2 #5: 2.6's grouped-helper cut cites TRUST's one termination premise (a peer's `abort`, a trap or a final `exit`, not only `_Exit`).
- Round 143, part 2 #6: 2.6's fetch-and-modify return value cites 7.17.7.5p4 with p3.
- Round 143, part 2 #7: 6.1's last-thread TLS example states that refinement constrains the trace up to the `wrong` step only.
- Round 143, part 2 #8: 6.2's direct-only dispatch sentence names the atomic entry points; 2.2's named-contract dispatch covers admitted indirect calls to the C11 functions.
- Round 143, part 2 #9: §9's C4c row points to 2.1's full termination contract set (TSS destructors, exit handlers).
- Round 144, part 1 #1: 1.2.36 and 6.2's result-only reading state that the corollary takes a failed registration's result as given, so the unregistered handler's absence at exit is that result's consequence.
- Round 144, part 2 (deferred) #1: a C4a control for `spawn`'s sharing of a foreign-defined TLS symbol a unit declares (2.3).
- Round 144, part 2 (deferred) #2: §12's opening defers runtime details only; a binary-backed counterexample to a stated premise is judged by the round-144 bar.
- Round 147, part 2 #4: the lock-free query summary's exemption names the pre-lowering gate's static- or automatic-storage operand (a `_Thread_local` one is refused).
- Round 147, part 2 #5: the glibc binding premise names the glibc-supplied contract set; direct sized helpers bind to the pinned `libatomic`.
