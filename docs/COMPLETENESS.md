# Failure census

PLAN.md (*The compiler*, *Failure census*) asks for every error branch
of the compiler to be listed here, each either a documented rejection
decided by a source predicate that is a premise of the totality theorem,
or proved unreachable. The totality theorem is about
`VerifiedCC.Compile.compileUnit` (`VerifiedCC/Compile/Pipeline.lean`);
its statement is `Main.TotalStatement` (`VerifiedCCSpec/Correctness.lean`), and
`Main.total_of_passes` (`Main/Compose.lean`) proves its first conjunct
(every accepted unit compiles) from the lanes' totality lemmas; its
second (the objects of linked units link, `Link.link`) follows
(`Main.Links.total_of_compiles`, `Main/Links.lean`).

Status: **milestone 3, in progress.** The census is of the code at this
commit; each lane updates its rows when its pass lands, and a new error
branch is added here in the same change that adds it.

## Error type

Every error of `compileUnit` is a `CompileError`
(`VerifiedCCSpec/Compile/Error.lean`):

* `rejected reasons`: the unit is outside the supported source domain,
  each reason from a named source predicate;
* `internal pass msg`: proved unreachable on accepted units (or owed,
  below).

No other failure is representable (COMPILER-ARCH.md, decision D5):
`linearise`, `ssa` and `select` are total functions with no error type, and the
`Backend` interface (`Backend/Target.lean`) gives only `emit` an error
branch; between the passes, the pipeline's decidable checks (rows 6 to
8) are internal errors, so that correctness may assume what they check
and totality owes it.

## Branches

| # | Where | Branch | Kind | Discharged by |
|---|---|---|---|---|
| 1 | `Compile/Lower.lean`, `lower` | `.rejected (Slice.check p)` when the check finds a reason | documented rejection | the premise `Slice.InSlice p` (`(check p).isEmpty = true`, decidable, independent of the compiler; `Frontend/Slice.lean` documents every reason) |
| 2 | `Compile/Lower.lean`, `lower` | `.rejected` for `Bounds` (every function type at most six parameters, objects below `2 ^ 62` bytes; COMPILER-ARCH.md, section 3.1) | documented rejection | the premise `Bounds p` (`Frontend/Bounds.lean`) |
| 2a | `Compile/Lower.lean`, `lower` | `.rejected` for `Names` (symbols are ASCII identifiers, not `_GLOBAL_OFFSET_TABLE_` or `__vcc_…`, distinct) | documented rejection | the premise `Names p` (`Frontend/Names.lean`; docs/C-SEMANTICS.md, *Implementation limits of totality*) |
| 3 | `Compile/Lower.lean`, `lower` (`Compile.sourceCheck`) | `.internal "lower"` when the unit lacks `Frontend.Typed` or `Proof.Progress.Scoped` | proved unreachable | the totality premise `Intake` (which has both; `WellTyped` with `InSlice` implies them, as row 6) |
| 4 | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` when the unit fails emission's `unitChecks` | proved unreachable | emission's totality (`Emit.total'`, from `NamesOk'` of the selected unit and the tag, COMPILER-ARCH.md section 8; `Main.total_intake`) |
| 5 | `Backend/X64/Emit.lean`, `emit` | `.internal` when the asm library's `Program.check` (and `checkCodeModel .nonPic`) reports a problem | proved unreachable | `emit_check` (lane E): the checker accepts every emitted program; with it `Emit.total` |
| 6 | `Compile/Pipeline.lean`, `checkLowered` | `.internal "pipeline"` when the unit lacks `Frontend.Typed` or `Proof.Progress.Scoped` | proved unreachable | the totality premise: `WellTyped` with `InSlice` implies both (`Proof.WellTyped.typed_of`, `scoped_of_wt`; `total_of_passes`, hypothesis `intake`; lane A's lowering also checks `Typed`) |
| 7 | `Compile/Pipeline.lean`, `checkLowered` | `.internal "pipeline"` when the lowered unit is not `Lc.Ok` | proved unreachable | `Lower.total` (lane A) gives `Lc.Ok` of the lowering |
| 8 | `Compile/Pipeline.lean`, `checkLinearised`, after SSA construction | `.internal "pipeline"` when the middle end's output (`ssa (linearise lc)`) is not `ShapeExtra` (lane D) | proved unreachable | `lin_checks_of_lower` (`Proof/Lower/LinChecks.lean`) for the linearised unit, kept by construction (`Proof.Ssa.ssa_shapeExtra`); `Main.compile_total` |
| 9 | `Compile/Pipeline.lean`, `checkLinearised`, after SSA construction | `.internal "pipeline"` when the middle end's output fails `progExtra` (lane C's `Bridge.ProgOk` beyond `Cfg.Ok`: slots of positive size and of an alignment dividing 16, calls agreeing with their signatures, returned values of the result type) | proved unreachable | `lin_checks_of_lower`: the calls and returns from `Lc.Ok`'s `Stmt.check` through linearisation, the slot sizes from the lowering, the slot alignments from the first slice's natural alignments (`Slice.checkAlign`; lanes A, B); kept by construction (`Proof.Ssa.ssa_progExtra`) |

Totality is stated for unit tags the asm library accepts
(`Opts.TagOk`, a premise of `TotalStatement`: a plain label starting
with a letter or `_`, not `__vcc_…`); the driver chooses them from the
file's stem, sanitized to such a label (`Driver.CUnit.sanitizeTag`:
`d-x.c` gives `d_x`, `9x.c` gives `u_9x`), with the hash of the resolved
path appended (`CUnit.tagOf`; distinct within one invocation,
`CUnit.uniqueTag`). A tag that is not is a driver error, not a branch of
the compiler's census (an unsanitized `d-x` makes the asm library's
checker reject the program, row 5's branch).

The source predicates of the totality premise (`Accepted`) are the
frontend's `WellTyped` (`CFrontend.Check.WellTyped`), `InSlice`
(row 1), `Bounds` (row 2) and `Names` (row 2a): `Main.TotalWTStatement`,
proved (`Main.compile_total_wt`; docs/TRUST.md, *Totality against the
frontend's `WellTyped`*), from `Main.TotalIntakeStatement`, the form for
the intake (`Typed` and `Scoped` in place of `WellTyped`), with
`WellTyped ∧ InSlice → Typed ∧ Scoped`. Every global's
power-of-two alignment, which `WellTyped` does not state, is `Bounds`'s
(`bounds.align`, PR 21's fourth review), a rejection, not an internal
error. None is equivalent to "the compiler
succeeds": each is a decidable predicate on the AST, stated without the
compiler. A new predicate needs a stated reason here and in
COMPILER-ARCH.md (*Open points*).

**Planned rejections and exclusions of the concurrency profile
(milestone 10).** Each is a completeness gap. The static ones will be
reasons of the source check (row 1), added with the profile's intake
check (docs/design/CONCURRENCY.md); the execution-level ones (marked
below) are hypotheses of the C17 corollary, not source-check reasons. The list is partial: the cancellation and cleanup refusals (CONCURRENCY.md, 2.1) are listed there, and the staged refusal of generated calls to the four generic `libatomic` helpers until kim-em/lean-c-frontend#228 is CONCURRENCY.md 1.2.13's:

* the narrowing refusals of CONCURRENCY.md 1.4 (the 2026-12-17
  ruling), each a C17-defined use, a GNU extension or a runtime
  precondition, left out because the first implementation PRs do not
  need it: `volatile`-qualified atomic types
  and atomic operations through pointers to `volatile`-qualified
  objects or buffers (N1); union types
  with an `_Atomic` member, and, in a unit with atomic operations,
  union types with a `volatile` member (N2); the GNU `__atomic` and
  `__sync` builtins on objects whose type is not `_Atomic` (N3); atomic
  operations on objects that are not lock-free, and named `libatomic` calls
  for objects whose type is not both naturally aligned and of 1, 2, 4
  or 8 bytes, at the width the helper accesses (N5); an address found misaligned only at run time is not
  a source rejection but the settled misalignment verdict at the access
  (`wrong`, 6.3.2.3p5 and p7, 6.5.3.2p4). N3 and N5 constrain object accesses: a lock-free query
  accesses no object and is exempt. The type-based refusals apply to
  the unit's objects, casts, accesses and defined functions, not to the
  prototypes of `<stdatomic.h>`. The execution-level parts are not intake
  checks but hypotheses of the C17 corollary, each as 1.4 states it: an
  atomic operation whose operand or buffer (`*expected` among them) lies
  in a union object with a `volatile` member defined in another unit
  (N2); an atomic access to an `_Atomic` member of a union object
  defined only in a foreign component (N2); an atomic access overlapping an atomic history of another span,
  whatever the live threads (N3); a non-atomic access, a lifetime end
  excepted, to a byte of a location with an atomic history while another
  thread is live (N3); an in-place
  `realloc` of a block with an atomic history, whatever the live threads
  (N4); an inline (phased) pointer compare-exchange whose saved
  `*expected` pointee or atomic-entry pointee dies after its expected read
  and before its comparison
  (N6); any step while an `asm` frame is pending (a frame suspended
  below a callback included), or an `asm` entry, while another thread is
  live, the step that makes a second thread live under such a frame
  included, and with one thread live an `asm` write-only memory operand over
  atomic storage (N7). The static part of N7, an `asm` memory operand of
  `_Atomic` type, is an intake refusal;
* `__atomic_always_lock_free` whose pointer argument is not a null
  pointer constant (CONCURRENCY.md 1.4), a GNU extension;
* `atomicRMWComputationOk`: a compound assignment on an `_Atomic`
  object whose operation and computation type have no `AtomicRMWOpIn`
  rule (`x += 2.0 * I` on an `_Atomic double`, a complex computation,
  6.5.16.2p3), which the source has no step for
  (CONCURRENCY.md 7.1);
* unit references to `pthread_*`: any identifier beginning with
  `pthread_` that a unit calls, takes the address of or otherwise
  references, whether POSIX.1-2017 defines it or it is a GNU extension
  such as `pthread_setattr_default_np`, and any declaration whose
  `__asm__` label names such a symbol (CONCURRENCY.md, 2.2; the
  2026-12-17 pthread ruling); units use the C11 `<threads.h>` calls.
  The prefix rule also refuses ordinary C17 identifiers that begin with
  `pthread_` (`static int pthread_count;`), a collateral gap that the
  rule accepts for simplicity;
  Lifting the POSIX part needs the POSIX contracts (#371); the GNU
  `_np` names stay refused unless a later ruling admits them;
* calls to `flockfile`, `ftrylockfile` and `funlockfile` and to the
  stdio functions whose names end in `_unlocked`, and taking their
  addresses: the `flockfile` family and the unlocked character I/O
  (`getc_unlocked`, `putc_unlocked` and the like) are POSIX.1-2017's,
  and the others (`fread_unlocked`, `fwrite_unlocked` and the like) GNU
  extensions (CONCURRENCY.md, 2.6; the 2026-12-17 narrowing ruling);
  likewise GNU `__fsetlocking`, which can turn a stream's locking off;
  the stream lock is a modelled key, its internals a runtime premise;
* the round-124 refusals (CONCURRENCY.md, 2.2): calls to, and the
  address of, `mtx_timedlock`, `cnd_timedwait`, `thrd_sleep` and
  `thrd_detach`, and the round-133 refusal of `tss_delete`; an `mtx_init` whose type is not an integer constant
  expression equal to `mtx_plain` or `mtx_timed` (which also refuses
  defined calls, such as a runtime expression that evaluates to
  `mtx_plain` or a permitted recursive combination), and any use of
  `mtx_init` other than as a direct callee; and a `call_once` whose
  first argument is not the expression `&f` for a static-storage
  `once_flag f` whose definition, initialised with `ONCE_FLAG_INIT`, is in
  the same unit (a pointer to such an `f` included, an `extern` flag
  another unit defines refused), whose function argument is not an identifier naming a
  function defined in a linked unit (`c ? init_a : init_b` and an inline-only definition included), or that
  is not a direct call, any other use of a `once_flag` object, and any
  type with a `once_flag` member or element. These include
  C17-defined uses (7.1.4p1, 7.26.4.4, 7.26.3.5, 7.26.5.7, 7.26.4.2,
  7.26.5.3, 7.26.2.1, 7.26.6.2);
* the round-129 refusal (CONCURRENCY.md, 2.2): every by-value use of an
  `mtx_t` or `cnd_t` object (lvalue conversion, assignment to one,
  initialising one from another, and copying an aggregate that
  contains one, at any depth, by assignment, initialiser, argument or
  return), which C17 defines (6.3.2.1p2, 6.5.16.1, 7.26.1p4); pointers
  to them, including an array of them converted to a pointer
  (6.3.2.1p3), are not restricted;
* calls to `setbuf`, and to `setvbuf` with a buffer argument that is
  not a null pointer constant, and taking their addresses, which C17
  defines (7.21.5.5, 7.21.5.6) (CONCURRENCY.md, 2.6): a buffer the
  program installs would be storage the race check sees while the
  stream functions access it under the stream lock; and, for the same
  reason, calls to POSIX `fmemopen` and GNU `setbuffer`, and to POSIX
  `open_memstream` and `open_wmemstream`, which publish their own
  growing buffer through caller objects on a flush or close, and taking
  their addresses;
* forming an lvalue of type `FILE`, or converting a `FILE *` to another
  object pointer type (`void *` included) (CONCURRENCY.md, 2.6, round
  134), which C17 permits for reading an object's bytes (6.2.6.1p4):
  a stream's control object is the runtime's;
* taking the address of the `<stdatomic.h>` fence and flag functions
  (`atomic_thread_fence`, `atomic_signal_fence`, `atomic_flag_*`), which
  C17 allows for library functions (7.1.4p1) (CONCURRENCY.md, 6.2).
  Taking the address of the generic functions, `atomic_is_lock_free`
  among them, is not a gap on the pinned GCC 11.5, which provides them as macros: 7.17.1p6 makes suppressing such a macro undefined (it also lets an implementation provide a generic function with external linkage instead, which the profile's does not). The same refusal for the `libatomic` entry points is a
  restriction on GNU symbols that C17 does not define. With it, every
  call from the units that gets one of these entry points' named contracts is direct; calls
  through environment-supplied addresses remain, under the generic
  foreign-call contract. Lifting the refusal needs a separate follow-up
  that models a unit's own indirect calls by the pointer's provenance:
  a pointer the unit took from a named entry point keeps that entry
  point's contract through an indirect call, on both sides, while a
  pointer the environment supplied stays an ordinary foreign call.

## Failures at their own boundaries

These are not branches of `compileUnit` (PLAN.md, *Totality*):

* driver I/O and the frontend's own errors (`Driver/`);
* assembler rejection: ruled out by the asm library's checker (row 5);
* unresolved foreign symbols, multiple definitions, duplicate labels,
  layout errors: `Link.link`'s `LinkError`s, a premise on the link
  configuration (`Main.LinkedFrom`);
* final placement (relocation ranges, the linked image's bytes):
  `LinkCheck.check`, which `lean-cc` runs on the linked image (lane F);
* host resource limits.

## Current behaviour

The driver compiles every C input with `compileUnit`
(`Driver/Main.lean`; the milestone-1 placeholder backend is removed).
A rejection (rows 1 and 2) is reported with its reasons and exit status
1; an internal error is reported as a bug of lean-cc, also with exit
status 1. Every unit of `tests/intake/accept` and of the fixtures
compiles; no internal error occurs across the test suite.
