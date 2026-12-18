# Concurrency: the C11-fragment memory model, x86-TSO and the concurrency theorem

Status: **design note for milestone 10** (PLAN.md, *Milestones* 10;
ledger decision 25: finishing the C semantics includes this milestone).
There is no Lean code yet. The note proposes the source memory model, how
threads enter the open semantics, the target-side shared-memory model,
the theorem statements, the compiler's obligations and a sequence of PRs.
The theorem statements (section 6) are in part B (#149).
Every decision is collected in section 10 with its resolution.

**This is part A of two.** Part A (this PR) is the memory model and its
mechanisms: the fragment of C11 (section 1, except items 13, 29 and 30 of 1.2,
which are part B's), the
generic channel definition (the opening of 2.2), the source machine
(section 3), the access journal and the integration with the atomics
and TLS PRs (section 4), the x86-TSO model (section 5), the atomics
mapping and the optimisation rules (7.1, 7.3), their validation
(section 8, part A's items) and the decisions (section 10). Part B
(PR #149, stacked on this one) adds the threads, the per-function
library contracts and the environment's memory operations (sections 2.1
and 2.3 to 2.6, and the rest of 2.2), items 13, 29 and 30 of 1.2 and
the later departures it adds, the theorems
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
2. Threads in the open semantics (2.2's channels in part A; the rest in part B)
3. The source memory model: lifting the sequential semantics
4. How the sequential atomics and TLS PRs fit
5. The target side: x86-TSO over Kraken
6. The theorems (part B)
7. The compiler's obligations and the proof strategy (7.1 and 7.3; 7.2 in part B)
8. Validation (part A's items)
9. The PRs (part B)
10. Decisions for Kim
11. Cross-repository requests (drafts; item 3 filed) (part B)
12. Open for implementing PRs (part B; part A's deferred list too)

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
  intake refusals is a separate prerequisite, and #228 stays the gate on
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
  calls once kim-em/lean-c-frontend#228 reports the lowering's call
  sites**: until then `Intake` refuses every call to the four generic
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
   kim-em/lean-c-frontend#228 (1.1), so what follows is the contract for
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
    entry that the implementing PR writes for this verdict is tagged **"UB by interpretation"**; so is the whole-span journal of a typed aggregate load, store or initialisation (`Mem.LoadAgg`, `StoreAgg`, `InitAgg`), padding included, which 6.2.6.1p6 and footnote 51 let omit padding: unreachable while intake refuses structure values (`tests/intake/reject/struct-copyinit.c`, `struct-assign.c`, `struct-param.c`, `struct-return.c`), the profile's dependency, and an explicit `memcpy` accesses it (7.24.2.1p2). The two notions answer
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
   (restriction).** *In part B (the next PR in the stack, #149).*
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

Tests for this section: deferred to PR C4a.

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
  step**: a type `atomicScalarOk` rejects (`VerifiedCCSpec/C/Value.lean`),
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
- **N8. The prefill invariant: no live instance can have published its address, or been accessed, before its prefill.** For each initialised automatic aggregate `x` whose address can escape (7.1's drain predicate) or that has an `_Atomic` subobject at any depth (the prefill is unjournalled, so it must meet no atomic history on `x`'s bytes, 3.2; no other `x` can carry one, since N3 refuses the GNU builtins on non-`_Atomic` objects and any other route needs the address), intake checks on the AST, so a direct AST client meets it too: (a) `x`'s block has exactly one `.init x`, a direct statement of that block (not inside a nested statement, so not in a loop); (b) before it in the block, `x` is named (`Expr.namesLocal`) only in an unbroken run of `.init`s of `__initv.N` temporaries directly before it, each of the frontend's `hoistSelfReads` shape: a fresh temporary with exactly one whole-object store, whose value is an `Expr.hoistSafe` address computation naming `x`, and which no expression (`Expr.namesLocal`) names but `x`'s `.init` (so a temporary with further stores, or one read elsewhere, fails), so none can carry the address anywhere before that `.init`; (c) no `goto` after it in its block, at any depth, targets a label at or before it in that block, at any depth, which covers both a second reach of the declaration (6.2.4p6) and a first reach after a jump past it (6.8p3). With (a) to (c), on every admitted path to the prefill the current instance's address has not been published, so no peer can read in 7.1's window, and nothing has accessed its bytes, which are a fresh block's (`Mem.alloc`), so the prefill meets no atomic history (3.2). Static refusals: on main `slice.goto-reinit` already refuses (c)'s jumps, for every aggregate (and `slice.jump-init` the jump past the declaration that a first reach needs). docs/design/C17-PROFILE.md's PR 3 lifts them, with its own re-entry lowering, and from PR C6 on intake refuses (c)'s jumps again for the aggregates N8 covers, so that lift stands, for aggregates, only for those it does not (COMPLETENESS); (a) and (b) are new, hold of every frontend output the slice admits, and bind direct AST clients from PR C6 on, the first PR to accept threads at intake (7.3).

**Known imprecisions (interim).** In these cases the design drops a
`volatile` event, until a named fix: C17 requires it where the access is
through a `volatile`-qualified lvalue (a generic function's parameter,
5.1.2.3p6, 6.7.3p8), while an access through a non-`volatile` lvalue is
already undefined (6.7.3p7). None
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

### 2.1 Threads are created by the environment

*In part B (the next PR in the stack, #149).*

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
- `obj g`, for one initialisation (a generation `g`) of a
  synchronisation object: a mutex, a once-flag or a condition variable;
- `exitFuncs`, for the exit-handler list, a constructor of its own;
- `byte a g`, for the allocator, by address and deallocation generation.

How the generations are chosen, the synchronisation-object accesses
(D14) and the per-function contracts that use the channels are in part
B (the rest of 2.2).

Tests for this section: deferred to PR C4c.

### 2.3 Per-thread TLS instances

*In part B (the next PR in the stack, #149).*

### 2.4 Per-thread stacks and TLS areas on the target

*In part B (the next PR in the stack, #149).*

### 2.5 Trace events carry the thread, and contracts see it

*In part B (the next PR in the stack, #149).*

### 2.6 Environment memory operations with orders

*In part B (the next PR in the stack, #149).*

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
7.17.7.4p3 does not; *less defined than C17 (7.17.7.4p3, 6.2.6.1p4–p5, 7.22.3.4p2), blocking* [#504](https://github.com/kim-em/lean-verified-c-compiler/issues/504): such a compare-exchange, inline or through a helper, goes `wrong` where C17 gives an unspecified result, as with an untouched `malloc` byte as `*expected`, until docs/design/C17-PROFILE.md 5.2's cas-padding comparison lifts it). They take 7.17.3p13 in its acyclicity reading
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
ordered like any other), since `Mem.envView` holds each location's
modification-order tip, which a peer on TSO may not yet see
(5.1.2.4p23, p31; 7.1.4p5). The concurrent theorems enforce this by a
hypothesis on the environment, `PreLocal`, beside `LibatomicOK`: each
`Contract.pre` gives the same answer on two memories that differ only
in state another thread can change (the bytes of locations it can
access, and the liveness and bookkeeping of blocks it can free or
allocate). `AsmContract.pre` needs no such premise: no thread but the
`asm` frame's own is live during the frame's lifetime (1.4, N7). The three Part B statements
bind `PreLocal` with `LibatomicOK`. **The journal is hidden from contracts.** `Contract.pre` sees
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
  `Event.volRMW`), and refuses a `volatile` RMW or compare-exchange. The concurrent fragment refuses every
  `volatile` atomic (1.4, N1), so the concurrent machine has no rule
  for `Step.atomicVol`.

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
  matches `Event.vol` through the compiler's checked correspondence from
  each volatile access to the instruction and PC that performs it
  (PLAN.md, *Volatile accesses*; `Open.Step.vol` and the image's `vol`
  table). The TSO instruction rule uses the same correspondence. **The
  volatile ranges include every live TLS instance**: the check that
  unmarked instructions do not touch volatile memory (`Open.NoVolTouch`,
  over `Open.Image.volRanges`) covers fixed image ranges only, while a
  spawned thread's `volatile _Thread_local` object lives at its `fsBase`
  plus the symbol's offset. The concurrent state keeps, for each live
  thread, the volatile ranges of its TLS instance, added at `spawn` (and
  for the initial thread from `Tso.MainTls`) and removed at `threadEnd`,
  and the check covers them too. **An access that the source treats as
  non-volatile is the exception** (1.4, decision 72): a foreign volatile flag or `_Atomic` object reached through `void *` (1.4, N1) gets no `Event.vol`, though
  its target access touches a volatile range, fixed or live TLS. The
  image records the instructions that lower inline atomic operations,
  the inline flag operations among them, in a table like `vol`. Such an
  instruction may touch a volatile range with no volatile event, and it
  is matched to the source step's atomic label at that address (the
  inline flag lowering's too, an atomic store or exchange of the flag's
  byte), neither erased nor matched as a volatile event. **Each entry is
  tied to checked lowering evidence**: the lowering emits the table from
  the atomic node it lowers, with that node's site, and the image
  checker verifies that every entry is the instruction of an inline
  atomic node's lowering (an `AtomicAcc` site) and never of a volatile
  access; the match then requires the source step at that site to be
  that node's step at the committing instruction, while a retry loop's
  sample load and a failed internal attempt are matched as 7.1's
  uncommitted retry instructions (the span the RMW would access, checked,
  with no label). A mistaken entry could otherwise erase a genuine
  volatile access and let the trace match another source execution (a
  relaxed flag that decides whether a genuine volatile load runs, with
  the skipped branch as the alternative). Unrecorded instructions keep
  the check. When thread `t`
  executes an instruction that the correspondence marks, the step emits
  `(t, Event.vol …)` with the address, width and value of the marked
  access, the value read (through the buffer) or written (as it enters
  the buffer). The source emits the event when the access executes too
  (3.3), and the simulation of 5.3 places a buffered store in the
  source's order at the instruction, not at the drain. So the events
  line up, and a single-threaded race-free volatile load has the same
  trace on both sides.
- **the boundary's own memory accesses go through the buffer.**
  `Open.Step.extCall` reads the return address from the stack, and
  `callIn`, which on `origin/main` runs `EnvMem` and then checks that
  the return slot holds the foreign return address, becomes in the
  concurrent version an explicit buffered write of that slot, checked
  through the calling thread's overlay. Neither is a Kraken instruction or an `EnvOp`. In the
  TSO model they are accesses of the acting thread like any other.
  `extCall` reads through the thread's view memory, so it sees the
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
`VerifiedCCSpec/Target/X64/Tso.lean`, beside `Lift.lean` and `Open.lean`,
documented in `docs/TARGET-SEMANTICS.md`. This fits `lean-verified-asm`'s
PLAN ("a concurrency model such as x86-TSO is out of scope" there), and
PLAN.md's "built on the Kraken fork" is reworded to "built on the Kraken
fork's semantics".

The model's correctness rests on a **footprint theorem** about Kraken's
step, **as the lifting interprets it**. The raw `Effects` tree does not
preserve the mapping (`nonmem_load` and `nonmem_store` take a
replacement `DataMem`); the lifting's `Out` interpreter
(`Target/X64/Lift.lean`) ends those branches in a fault, so the theorem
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

*In part B (the next PR in the stack, #149).*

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
| `atomic_signal_fence`, any order | nothing | no signal handlers in the model |
| objects that are not lock-free, sizes over 8 | refused (1.4, N5) | |

**The aggregate prefill is drained** (the #281 checkpoint ruling, under decision 44). For every automatic aggregate whose address can escape (the address of it or of any subobject taken by `&`, it or an array subobject of it decaying, or it or a subobject used as an `asm` memory operand, anywhere in the function), the compiled code issues an `mfence` after `Step.initAgg`'s zero prefill and before the initialiser's first step, a C6 lowering obligation, proved in C7; the over-approximation is intended, and narrowing it later is an optimisation that needs its own proof. `mfence` drains the buffer (SDM 11.2.2; 5.2), so the prefill is in memory before any later instruction of the thread, whatever then carries the address to a peer: a store, an external call's arguments, a `retOut`, a volatile store, an environment step. **The window between the prefill's stores and the drain** matters only if a peer already holds the address when the declaration is reached. Within one lifetime of the block, code in the identifier's scope (it begins just after the completion of its declarator, 6.2.1p7) runs before a reach of the declaration only through a jump from that scope back to before it: a second reach (6.2.4p6), or a first reach after a jump past it (6.8p3). A `switch` jumps only into its own body, a loop body is a block of its own (6.8.5p5), `longjmp` is outside the model (`docs/TRUST.md`), and `asm goto`, statement expressions and compound literals are refused. Without such a jump, the initialiser, the first place the address can be named (a hoisted `__initv` temporary holds only an address computation, private until the `.init`, 1.4 N8(b)), runs after the drain. With one, or with a direct AST that repeats the `.init` or names `x` first, a peer holding the address can read during the window. A read of a byte some member step writes races with that step, as in C17. For a byte only the prefill writes (padding, a union's bytes beyond its initialised member), the source would match a stale read by ordering the read before `initAgg`, which is one step and journals nothing; **that fails** when the drain is partial and the peer reads two such bytes, one already zero and one still old (old padding a character write, `memcpy` or structure assignment made non-zero), since no single source order gives both. So intake enforces N8's prefill invariant (1.4), which refuses that jump and those AST shapes.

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

*In part B (the next PR in the stack, #149).*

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
- **Cerberus**'s concurrency mode, as a black-box binary only, is
  optional until its coverage and bounds are checked.

The validation items for the threads, the library contracts, exit
processing and the end-to-end runs are in part B.

## 9. The PRs

*In part B (the next PR in the stack, #149).*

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

*In part B (the next PR in the stack, #149).*

## 12. Open for implementing PRs

*In part B (the next PR in the stack, #149), except part A's deferred list below.*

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
