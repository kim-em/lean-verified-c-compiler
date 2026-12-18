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
| 1a | `Compile/Lower.lean`, `lower` | `.rejected` with `slice.abi` (`Slice.checkCovered`): a function definition outside the ABI relation's domain (`C.DefCovered`; in practice a `va_list` parameter), part of `Slice.check` | documented rejection | the premise `Slice.InSlice p`. Lifted when `AbiMatch` covers the excluded parameter or result (decision 50, docs/design/ABI-MATCH.md, section 4: `DefCovered` widens with each new case of `AbiMatch`, such as the abstract `va_list` of PR F) |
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
file's stem with the hash of the resolved path appended, sanitized as
a whole to such a label (for a C source; a frozen unit's tag hashes its
logical namespace, root and path instead, `Frozen.tagOf`) (`Driver.CUnit.sanitizeTag`, `CUnit.tagOf`:
`d-x.c` gives `d_x_…`, `9x.c` gives `u_9x_…`, `__vcc.c` gives
`u___vcc_…`; distinct within one invocation,
`CUnit.uniqueTag`). A tag that is not is a driver error, not a branch of
the compiler's census (an unsanitized `d-x` makes the asm library's
checker reject the program, row 5's branch).

The source predicates of the totality premise (`Accepted`) are the
frontend's `WellTyped` (`LeanCFrontend.Check.WellTyped`), `InSlice`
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
check (docs/design/CONCURRENCY.md), except the pre-lowering gates (CONCURRENCY.md 1.2.13): 1.4's refusals
of GNU builtin forms and the lock-free-query refusal (1.2.15), checked
on the builtin's name and typed operands before the frontend lowers or
folds them, which a direct AST client must apply itself, and the link-time
checks (`HelperRefsOK`, among them `call_once`'s definition check); the execution-level ones (marked
below) are hypotheses of the C17 corollary, not source-check reasons. The list is partial: the cancellation and cleanup refusals (CONCURRENCY.md, 2.1) are listed there, and the staged refusal of generated calls to the four generic `libatomic` helpers (flagged by kim-em/lean-c-frontend#228, refused as `slice.atomic` since #526) until C4c and C6 land is CONCURRENCY.md 1.2.13's:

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
  (N4); a compare-exchange, inline or helper, whose compared bytes
  include a byte of a dead pointer's representation, a saved byte
  included (N6); any step while an `asm` frame is pending (a frame suspended
  below a callback included), or an `asm` entry, while another thread is
  live, the step that makes a second thread live under such a frame
  included, and with one thread live an `asm` write-only memory operand over
  a location with an atomic history (N7). The static part of N7, an `asm` memory operand of
  `_Atomic` type, is an intake refusal;
* for an initialised automatic aggregate whose address can escape or that has an `_Atomic` subobject at any depth, a `goto` after its declaration in its block, at any depth, to a label at or before it in that block, at any depth (N8(c)), which C17 defines and which intake refuses from PR C6 on, again after docs/design/C17-PROFILE.md's PR 3 lifts `slice.goto-reinit` and `slice.jump-init` (main refuses it today), and, for a direct AST client, a second or nested `.init` of it, or a naming of it before its `.init` other than in the run of hoisted single-store `__initv` address temporaries directly before it, named only by its `.init` (CONCURRENCY.md 1.4, N8's prefill invariant);
* `__atomic_always_lock_free` whose pointer argument is not a null
  pointer constant (CONCURRENCY.md 1.4), a GNU extension, the inline
  GNU `__atomic_test_and_set` (its result differs from GCC's for an old
  byte above 1, 1.4), an `__atomic_is_lock_free` or
  `atomic_is_lock_free` query whose pointer argument is not a null
  pointer constant or `&` of an identifier naming a static or automatic
  object (1.4, 1.2.15), an order, size, `weak` or null-pointer argument
  whose constant fold overflows (1.4), the four GNU buffer node forms
  (`buffer = true`, 1.4), and a compare-exchange node with its success
  write-back flag set (`AtomicStep.casOkWB`, 1.4);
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
* a reference to a pinned-libc function returning a pointer into libc's own TLS, `__errno_location` excepted (CONCURRENCY.md, 2.3: `__h_errno_location`, `__res_state`, `inet_ntoa`, `dlinfo` and `dl_iterate_phdr` (through an output or callback argument), and `__ctype_b_loc`, `__ctype_tolower_loc` and `__ctype_toupper_loc`, so the `<ctype.h>` macro forms; the function forms stay admitted where the call resolves to the external libc function), which C17 defines for the macro forms;
* a reference to `__libc_single_threaded` (CONCURRENCY.md, 2.2: the pinned `pthread_create` clears it before allocating the stack, a write no contract models), a GNU extension C17 does not define;
* a reference to `strerror` (which C17 defines), `strerror_l`, `strsignal` or `dlerror` (CONCURRENCY.md, 2.3: the pinned glibc can return a buffer it frees when the calling thread ends; a foreign-supplied pointer to one, or into such a buffer, is `envBad`, `docs/TRUST.md`);
* every stream operation of a unit (CONCURRENCY.md, 2.6, which lists
  the refused forms; the round-139 ruling): calls to, and the address
  of, every function with a `FILE *` parameter or result and every
  function that reads or writes a standard stream it is not passed (process termination excepted, 2.6),
  any use of `stdin`, `stdout` or `stderr`, and an lvalue of type `FILE`, which C17 defines (a stream function or stream storage reached through a foreign-supplied pointer is a `docs/TRUST.md` premise);
  docs/design/CONCURRENCY-STDIO.md plans the model that lifts it;
* the round-124 refusals (CONCURRENCY.md, 2.2): calls to, and the
  address of, `mtx_timedlock`, `cnd_timedwait`, `thrd_sleep` and
  `thrd_detach`, and the round-133 refusal of `tss_delete`; an `mtx_init` whose type is not an integer constant
  expression equal to `mtx_plain` or `mtx_timed` (which also refuses
  defined calls, such as a runtime expression that evaluates to
  `mtx_plain` or a permitted recursive combination), and any use of
  `mtx_init` other than as a direct callee; and a `call_once` whose
  first argument is not the expression `&f` for a static-storage
  `once_flag f` whose definition, initialised with `ONCE_FLAG_INIT`, is in
  the same unit and is the definition the link resolves `f` to (a pointer to such an `f` included, an `extern` flag
  another unit defines refused, and a weak flag that another unit's or a foreign component's strong definition overrides refused by the link-time check, `HelperRefsOK`, CONCURRENCY.md 6.2), whose function argument is not an identifier (a source check: `c ? init_a : init_b` refused) naming a
  function defined in a linked unit (a link-time check, `HelperRefsOK`, CONCURRENCY.md 6.2: an inline-only definition refused), or that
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
  `LinkCheck.check`, which `lean-cc` runs on the linked image (lane F;
  at run time `checkFast`, its equivalent),
  within the file check `ImageCheck.checkFile`, whose profile refuses
  some layouts GNU ld can produce, among them a
  shared object with an `R_X86_64_JUMP_SLOT` slot off the pages its
  `PT_GNU_RELRO` range protects (`-z norelro`;
  `ImageCheck.sharedLoadProblems`, whose diagnostic asks for
  `-z relro -z now`; docs/design/CODE-MODELS.md, section 10);
* the reading of the linker map of the driver's own checked links
  (`UnitRecord.mapNoteRows`, `UnitRecord.mapOwners`; #467): a recorded
  restriction, refused rather than read, is any map shape the reader does
  not fully understand. A link whose linker script discards, moves or
  renames an input `.note.vcc.unit` section (of any file, a foreign note
  of that name included), whose map has a line the reader cannot parse,
  or that leaves the discarded input sections out of its map
  (`--no-print-map-discarded`) is refused. So is an input object with
  more than one input section `.note.vcc.unit` and records (a partial
  link, `ld -r`, that kept them apart with `--unique`, or that combined a
  foreign note of that name with a recorded object): the map gives one
  row per input section, and the reader, which counts the object's
  records once per row, cannot tell those rows from two copies of the
  object, so the image appears to lack copies (#467's eleventh review).
  Accepted: the driver's own GNU ld links, PIE and non-PIE, with
  `--gc-sections` and `--emit-relocs`. Links the driver does not make
  (gcc/ld, lld) take the record-based path instead: `--check-image=FILE`
  reads the image's records with no map (docs/DRIVER.md, *Units the link
  discarded*). That path still refuses what the image check refuses, for
  example an lld layout the model cannot describe, or Lake's default
  (lazy) link of a Lean executable; its eager link
  (`moreLinkArgs := #["-Wl,-z,now"]`) is checked (docs/DRIVER.md,
  *Lean's Lake*);
* host resource limits;
* the AST record's round trip (`Frozen.roundTrip`, docs/LVCC-COMPILE.md,
  *The record*): the writers refuse to record a program whose encoding
  does not decode to it (given it in memory: `Frozen.compile` and
  `AstRecord.toJson`), or with a type-table entry of more than 4096 nodes as a tree
  (also `-fvcc-ast-record=` and `--compile-frozen`) (*Current behaviour*). Not a branch of
  `compileUnit`: `-c` without a record compiles a unit that passes the
  source intake and compilation otherwise;
* the image certificate's mode (`lean-cc --check-image --certificate=`,
  docs/LVCC-COMPILE.md, *Checking an image of frozen units*): an image
  with a source unit's note, or with a frozen unit's note twice (a frozen
  object linked twice), is refused (an object without a note is foreign
  code, docs/DRIVER.md, *Foreign code*) (IMAGE-CHECK.md section 6: an extra unit could turn an
  external call into an internal one, and two copies would put one tag
  twice in the unit list); without a certificate both are checked.

## Current behaviour

The driver compiles every C input with `compileUnit`
(`Driver/Main.lean`; the milestone-1 placeholder backend is removed).
A rejection (rows 1 and 2) is reported with its reasons and exit status
1; an internal error is reported as a bug of lean-cc, also with exit
status 1. Every unit of `tests/intake/accept` and of the fixtures
compiles; no internal error occurs across the test suite.

**Newly refused: the dependencies of an unused inline body under another
`__asm__` name of a used symbol.** Since lean-c-frontend 521a0a90 (#184) the
frontend keeps such a body as a shared-name entry
(`sharedFunctions`), and pruning keeps it with the symbol's entry, so
the unit stays well typed; main's frontend discarded it. These of its
dependencies are then kept and refused when outside the slice, although
no expression uses the other name: a string literal in it
(`slice.string`; IntakeTests `sharedStrSrc`, `prune_shared_names`), a
system-header `static` function it alone calls (that function's own
refusal, `slice.type` for a `double` one), and a system-header
`static` object it alone reads (`slice.type` for a `double` one).
These refusals are new: main admitted the three. Lifting them means
pruning a shared-name body no call can reach, with its dependencies,
while keeping the unit well typed (#368).

**Refused by the AST record's round trip** (#480, #483): a record
names its program by the canonical encoding, so `Frozen.roundTrip`
refuses a program its encoding does not decode to (the pinned codec
gives none: it keeps a `bits` width since lean-c-frontend#276, and
`encodeChecked` refuses the floating constants and depths it cannot
keep, so the comparison checks that claim; the frozen command line
compiles the program its `--ast=` input decodes to), and, before its structural comparison
(the derived `BEq`, which can take time exponential in the size of a
type graph with shared parts, and linear in the tree of one without), a program
with a type-table entry of more than 4096 nodes as a tree (the bound is
per entry of the encoding's type table, which a function declaration's
inline signature is not: its return and parameter types are entries, so
it can expand to more; `Frozen.maxTypeTree`;
three typedefs, each a pointer to a function taking 16 parameters of
the last, reach it). Measured on #483 over a selected corpus of 132 C
files (tests/intake accept, accept-env and accept-libc, tests/fixtures,
link-image, link-units, regalloc, abi, emit, freestanding, difftest,
complex-gcc, build-systems, bench/embench's harness and the Lake
fixture's unit; not the inputs the test scripts generate, nor the
fetched bench corpus): 96 of the 132 compile, every one of them also with a record,
and the largest type tree in any of their ASTs has 9 nodes. Lifting the
bound needs a comparison linear in the shared types (a memoised
structural comparison of `Ast.Program`).

## Refusals kept for agreement with GCC

* **Designated initialisers out of layout order** (`slice.init-order`,
  `Slice.checkInitOrder`). Since lean-c-frontend 63fa194
  (lean-c-frontend#166) a local's initialisation steps come in
  initialiser-list order (C17 6.7.9p19), and the semantics writes in step
  order. The pinned GCC 11's order at `-O0` can differ
  (`tests/intake/reject/init-order.c`: GCC's `a[0]` is 9, list order's
  1; `init-order-struct.c`: GCC calls `h` before `g`). C17 orders the
  initialisations by the list (6.7.9p19) and leaves the evaluations of
  the initialiser expressions indeterminately sequenced with each other
  (6.7.9p23). Where the choice
  is open the pinned GCC is authoritative (decision 43,
  `docs/TOOLCHAIN.md`), so the intake
  refuses, by a conservative test, not a check of an observable
  difference, a list where some value may read or modify memory
  (`Slice.Expr.initPure`), and either the stores are out of layout order
  (`layoutDescentAt?`) or such a value names the object and there is a
  zero or string step (`Slice.checkInitOrder`). So `struct P p = {.y = n, .x = 0};`
  is refused though `n` is an ordinary local independent of `p`, and no
  observation changes.
  Lifting the refusal means the semantics adopting the pinned GCC's order for
  these initialisers, and the intake rule then going.
* **An initialiser that names the object it initialises, in a store
  after the first elaborated step** (`slice.init-order`,
  `Slice.checkHoisted`; the first step may be an implicit zero, so
  `int a[2] = { [1] = a[0] };` hoists its only explicit initialiser, and
  a GNU range's one written value gives several stores). The frontend
  evaluates such a value into a temporary before every store of the
  object (lean-c-frontend 63fa194, `hoistSelfReads`); GCC 11's order
  among the stores can differ (`tests/intake/reject/init-hoisted.c`:
  GCC's `a[1]` is 9, the frontend's order's 0; `init-hoisted-read.c`:
  GCC reads `a[0]` after its store, the frontend's order before it). The
  hoisting also puts the value before the initialisers before it: in
  `struct S { int x; int *p; } s = {first(), &s.x + 32};` the
  out-of-bounds addition comes before `first()`, which GCC calls first
  (if it traps, GCC's execution is defined). So the intake refuses such a
  value unless it is an address whose evaluation cannot be undefined
  (`Slice.Expr.hoistSafe`: names, members, `&`, decays, and a literal
  index (`constIdx?`) into a fixed-length array within its bounds, `&a[k]` and `a + k`
  up to one past the end (6.5.6p8 for both spellings, with 6.5.3.2p3
  making `&a[k]` the addition); a converted index only when the
  constant is in 0..127, which the conversions `constIdx?` follows (not one to `_Bool`)
  keep (6.3.1.3p1),
  so `(unsigned int)(signed char)255` is refused; `.x = &s.y`, `&s.a[1]`
  and `&s.a[2]` on an `int a[2]` are accepted; `hoisted_unsafe_rejected`).
  This refuses programs main admitted before the frontend hoisted
  (`int a[2] = {1, a[0]};`, whose steps then evaluated `a[0]` in place,
  after the store of 1, and the trap example). Lifting it needs the frontend to keep the value
  in place or to mark the hoisting (kim-em/lean-c-frontend#233), or the
  semantics to give GCC's order (#368).
  A C local named `__initv` that shadows another, which the frontend
  renames `__initv.N`, the temporaries' form, is refused with it
  (`Slice.isUserInitvName`, `user_initv_rejected`), so that its read does
  not pass for a temporary's; the identifier is reserved (C17 7.1.3).
* **A unit that only queries a refused attribute name**
  (`slice.placement-attribute`, `Driver.PlacementAttr.queryRefused`,
  a source-path driver refusal outside `compileUnit`, which
  `--compile-frozen` does not run). A `__has_attribute`,
  `__has_cpp_attribute` or `__has_c_attribute` query that the built-in
  preprocessor evaluates (not one in a skipped group or a bypassed
  `#elif`) on a name the
  driver refuses (`noinit`, `persistent`, `retain`, and the symbol
  attributes refused after a pointer declarator's `*`), unscoped or under
  `gnu::` or `__gnu__::`, is refused even when no branch the unit selects uses the
  attribute. GCC can accept such units (`pa-q3.c`; a well-formed query can
  still select a `#error` under GCC that the frontend skips; the
  driver can also refuse a malformed one that GCC rejects, such as
  `__has_attribute(ret ain)`; `Driver/PlacementAttr.lean`). The only exception is a plain
  `__has_attribute(a)` that the frontend answers 1, as GCC 11.5 and 14
  do in every dialect (glibc's `__has_attribute (__used__)`). The
  refusal is conservative and covers the whole set, including queries
  both answer alike (`__has_c_attribute(retain)`, 0 in both): the
  frontend's preprocessor answers some queries of the set differently
  from GCC, depending on GCC's version and dialect
  (`__has_attribute(noinit)`: 0, GCC 11.5 and 14: 1), so a unit could
  select a different branch
  (`tests/run.sh`: `pa-q3.c` for this query-only example, `pa-q-*` for
  strict C17; docs/C-SEMANTICS.md, *Restrictions of the
  supported domain*). Lifting it means answering each query as the
  pinned GCC does.
