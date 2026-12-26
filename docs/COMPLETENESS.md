# Failure census

PLAN.md (*The compiler*, *Failure census*) asks for every error branch
of the compiler to be listed here, each either a documented rejection
decided by a source predicate that is a premise of the totality theorem,
or proved unreachable. The totality theorem is about
`VerifiedCC.Compile.compileObj` (`VerifiedCC/Compile/X64.lean`),
which is `compileUnit`, the driver's entry point, with its output mapped
to the object the statements see (`X64.Obj.toObject`, which forgets the
object's compiler-side fields), so its error branches are
`compileUnit`'s, listed below;
its statements are `Main.TotalIntakeStatement` and `Main.TotalWTStatement`,
the instances of the schema `Main.TotalStatement` with the intake and
with the pinned frontend's `WellTyped` and the named source predicates as the acceptance predicate
(`VerifiedCCSpec/Correctness.lean`), and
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
`linearise`, `ssa` and the selector (`selectFor o`) are total functions with no error type, and the
`Backend` interface (`Backend/Target.lean`) gives only `emit` an error
branch; between the passes, the pipeline's decidable checks (rows 6 to
9) are internal errors, so that correctness may assume what they check
and totality owes it.

## Branches

| # | Where | Branch | Kind | Discharged by |
|---|---|---|---|---|
| 1 | `Compile/Lower.lean`, `lowerFor` | `.rejected (Slice.check p)` when the check finds a reason | documented rejection | the premise `Slice.InSlice p` (`(check p).isEmpty = true`, decidable, independent of the compiler; `Frontend/Slice.lean` documents every reason) |
| 1a | `Compile/Lower.lean`, `lowerFor` | `.rejected` with `slice.abi` (`Slice.checkCovered`): a function definition outside the ABI relation's domain (`C.DefCovered`; in practice a `va_list` parameter), part of `Slice.check` | documented rejection | the premise `Slice.InSlice p`. Lifted when `AbiMatch` covers the excluded parameter or result (decision 50, docs/design/ABI-MATCH.md, section 4: `DefCovered` widens with each new case of `AbiMatch`, such as the abstract `va_list` of PR F) |
| 2 | `Compile/Lower.lean`, `lowerFor` | `.rejected` for `Bounds` (every defined function, used declaration and called function type at most 22 parameters of class INTEGER and eight of class SSE, counted apart, objects below `2 ^ 62` bytes; COMPILER-ARCH.md, section 3.1) | documented rejection | the premise `Bounds p` (`Frontend/Bounds.lean`) |
| 2a | `Compile/Lower.lean`, `lowerFor` | `.rejected` for `Names` (symbols are ASCII identifiers, not `_GLOBAL_OFFSET_TABLE_` or `__vcc_…`, or a block-scope static's `name.N` with `Names.nameOk name` and `name` not `str`; distinct) | documented rejection | the premise `Names p` (`Frontend/Names.lean`; docs/C-SEMANTICS.md, *Implementation limits of totality*) |
| 3 | `Compile/Lower.lean`, `lowerFor` (`Compile.sourceCheck`) | `.internal "lower"` when the unit lacks `Frontend.Typed` or `Proof.Progress.Scoped` | proved unreachable | the totality premise `Intake` (which has both; `WellTyped` with `InSlice` implies them, as row 6) |
| 3b | `Compile/Lower.lean`, `lowerFor`, once `Compile.sourceCheck` (rows 1 to 3) has succeeded | `.internal "lower"` when the unit's recorded target name (`p.target`) is not the back end's C-level target's (`B.cTarget.name`; x86-64's, `x64.cTarget`, is `Target.x86_64_linux`; milestone 13, R3) | proved unreachable for `compileUnit` (x86-64); a test back end for AArch64 Linux reaches it (`Compile/PipelineTests.lean`) | the intake requires x86-64 Linux's recorded name (row 1, `Slice.checkAt`'s `slice.target`): `Proof.Lower.sourceCheck_target` (`Proof/Lower/Syms.lean`), so `lowerFor Target.x86_64_linux` is `lower` (`Proof.Lower.lowerFor_x86_64`) |
| 3a | `Compile/Lower.lean`, `Lower.unit` (after row 3b), at `Target.x86_64_linux` for `compileUnit` | `.internal "lower"` from the lowering's own failure branches: `liftOpt` for a slot (local) or kept global with no object size, a parameter type or definition signature outside the lowering's (`styOf?`, `sigOf?`), and a kept global with a volatile part; and `fail` for malformed input outside its scope (an operand of an unexpected type, a `goto` to a missing label, a `continue` outside a loop, an expression or statement it does not lower) | proved unreachable | `Lower.unit_ok` (`Proof/Lower/Total.lean`), from `Frontend.TypedAt` and no kept global of a volatile part (`Frontend.Bounds.checkGlobal`), through `Lower.total` (lane A), whose premises (`InSlice`, `Bounds`, `Names`, `Typed`, `Scoped`) are the totality premises |
| 4 | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` when the unit fails emission's `unitChecks` | proved unreachable | `unitChecks_of_lower` (`Proof/Emit/TotalUnit.lean`) for the selected unit, against the sections emission gives the prepared unit (`X64.emitUnit o (X64.prepare m) X64.place`), placeable by `Placeable.emitUnit_placeable'`; then `Destruct.unitChecks_prepare` carries the checks across register allocation and SSA destruction, for those fixed sections, to the prepared unit that `emit` checks: `Main.total_intake` |
| 5 | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` when the asm library's `Program.check` reports a structural problem (`emit`'s first check; the code-model check, `X86Asm.Program.checkCodeModel`, is not run: docs/design/COMPILER-ARCH.md, section 3.5) | proved unreachable | emission's totality (`Emit.total'`, `Proof/Emit/TotalText.lean`), from the checker's specification `CheckSpec` (`Proof.Emit.checkSpec`, `Proof/Asm/CheckSpec.lean`) and the residual facts `emitResidual hok hn` gives, from the prepared machine unit's well-formedness (`hok : Mx.Unit.Ok`) and `NamesOk'` (its hypothesis hn) |
| 5a | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` when `nodupB` finds a name twice among the emitted definitions, checked after rows 5, 4 and 5b pass | proved unreachable, and defensive: the definitions are among the asm program's symbols (`emitUnit_defNames`), so `Program.check` (row 5) reports a duplicate definition first | emission's totality (`Emit.total'`): the names are distinct under `NamesOk` (`emitUnit_defNames`, from `emitUnit_symbolsNodup`) |
| 5b | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` when a section has a label of a common symbol (`commLabelFree`), checked after rows 5 and 4 pass | proved unreachable | emission's totality (`Emit.total'`): under `NamesOk` a label of a name that is not a local label's is a symbol defined at it, and a common global's symbol is defined as a common one, named once (`emitUnit_commLabelFree`, `Proof/Emit/TotalText.lean`) |
| 5c | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` when a function has a dynAlloc, an alloca or a release, or an aloop (its own message, `Emit.noDynFormsError`; the interim `Emit.noDynForms`, deciding `Emit.NoDynForms`, docs/design/VLA.md section 10, rows 4a and 5), checked last, after rows 5, 4, 5b and 5a pass | proved unreachable | `Emit.total'` takes `Emit.NoDynForms`; `Main.total_intake` discharges it: selection makes no dynamic-stack instruction and no aloop (`noDynForms_of_lower`, `Proof/Emit/TotalUnit.lean`) and preparation adds neither (`Destruct.noDynForms_prepare`) |
| 6 | `Compile/Pipeline.lean`, `checkLowered` | `.internal "pipeline"` when the unit lacks `Frontend.Typed` or `Proof.Progress.Scoped` | proved unreachable | the totality premise: `WellTyped` with `InSlice` implies both (`Proof.WellTyped.typed_of`, `scoped_of_wt`; `total_of_passes`, hypothesis `intake`; lane A's lowering also checks `Typed`) |
| 7 | `Compile/Pipeline.lean`, `checkLowered` | `.internal "pipeline"` when the lowered unit is not `Lc.Ok` | proved unreachable | `Lower.total` (lane A) gives `Lc.Ok` of the lowering |
| 8 | `Compile/Pipeline.lean`, `checkLinearised`, after the middle end's passes | `checkLinearised x64`: `.internal "pipeline"` when the middle end's output (`middleAt o lc`, the prune of the unit of `Opt.run o (middle lc)`) fails x86-64's premise `x64.ready`, which is `ShapeExtra.check` (`x64_ready`; lane D) | proved unreachable | `lin_checks_of_lower` (`Proof/Lower/LinChecks.lean`) for the linearised unit, kept by construction (`Proof.Ssa.ssa_shapeExtra`) and through the schedule by `Proof.Opt.middleAt_x64` (from each scheduled pass's `X64Keeps`): `Main.lin_checks_of_slice`, which `Main.compile_total` uses |
| 9 | `Compile/Pipeline.lean`, `checkLinearised`, after the middle end's passes and once `x64.ready` (row 8) has succeeded | `.internal "pipeline"` when the middle end's output (`middleAt o lc`) fails `progExtra` (lane C's `Bridge.ProgOk` beyond `Cfg.Ok`: slots of positive size, calls agreeing with their signatures, returned values of the result type; and the x86-64 frame's restriction, slots of an alignment dividing 16, which emission's frame layout needs, `FrameLayout.WF`, and `Opt.X64Keeps` carries through the passes) | proved unreachable | `lin_checks_of_lower`: the calls and returns from `Lc.Ok`'s `Stmt.check` through linearisation, the slot sizes from the lowering, the slot alignments, positive and dividing 16, from `Typed.func`'s facts on each parameter and local that gets a slot (`var_facts`, `Proof/Lower/LinChecks.lean`) and then `CStep.localAlign_ok` (lanes A, B); kept by construction (`Proof.Ssa.ssa_progExtra`) and through the schedule by `Proof.Opt.middleAt_x64`: `Main.lin_checks_of_slice` |
| 9a | `Compile/Pipeline.lean`, `checkLinearised`, after the middle end's passes and the second prune (`Cfg.prune`), once rows 8 and 9 have succeeded | `.internal "pipeline"` when the pruned output fails the dynamic slots' discipline, `IR.Cfg.DynOk.checkUnit` (milestone 9, docs/design/VLA.md section 4.3: frees and returns' `first` in LIFO order, `alloca` only at an empty stack, one site per dynamic slot, uses only while live, one stack per block) | proved unreachable | on the x86-64 path, `ShapeExtra` (row 8) admits no dynamic form (`hasDyn_of_funcExtra`), so every function takes the checker's static fast path: `checkUnit_of_shapeExtra` (`Compile/X64.lean`), which `checkLinearised_ok` uses. A back end whose premise admits dynamic forms owes `Cfg.DynOk` of the pruned unit; `DynOk.checkUnit` decides it of a `Cfg.Ok` unit whose dynamic functions have every block reachable (`DynOk.checkUnit_iff`), which the prune establishes (`Proof.Prune.checkUnit_prune_iff`) |

Totality as a whole (emission and linking included) is proved for any
schedule whose passes meet the contract and x86-64's `Opt.X64Keeps`
(docs/design/OPT.md, section 2.4).
Totality is stated for unit tags satisfying `Opts.TagOk` (a premise of `TotalStatement`: a plain label starting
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
* for an initialised automatic aggregate whose address can escape or that has an `_Atomic` subobject at any depth, a `goto` after its declaration in its block, at any depth, to a label at or before it in that block, at any depth (N8(c)), which C17 defines and which intake refuses from PR C6 on, again after docs/design/C17-PROFILE.md's PR 3 lifts `slice.goto-reinit` and `slice.jump-init` (main refuses it today), and, for a direct AST client, a second or nested `.init` of it, or a naming of it before its `.init` (CONCURRENCY.md 1.4, N8's prefill invariant);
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
* assembler rejection, which the asm library's checker (row 5) does not
  rule out entirely: GNU `as` refuses a 32-bit displacement that it
  resolves itself when the signed value, the target minus the end of
  the instruction, is outside `-2 ^ 31` to `2 ^ 31 - 1`, and such a
  program passes the checker (docs/TRUST.md gives `call label + k`).
  The compiler's displacements name a bare label relative to the end
  of the instruction: its direct calls (`Frame.relTo`) and its
  RIP-relative `lea` of a block or trampoline address before an
  indirect jump (`Frame.leaLabel`), so its case is a distant label
  that the assembler resolves locally, possible in a function with no
  calls. A displacement that `as` leaves to the linker as a relocation
  (a call to a symbol outside the section, or to a global symbol in
  the same section, which GNU `as` relocates with `R_X86_64_PLT32`)
  fails, if at all, at the link instead (below). The driver then fails
  with no object; the totality statement is about the compiler's
  object, not the driver's;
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
  (`UnitRecord.mapNoteRows`, `UnitRecord.mapOwners`, `UnitRecord.mapRows`;
  #467), which for a `-shared` link also refuses every foreign object
  that gives the link an input section but GCC's CRT objects (each
  once), a file with records whose bytes in
  the image are more than its units' pieces (but for read-only call
  frame information, opaque foreign bytes), and CRT routines or
  initialiser and finaliser entries other than the CRT's own
  (`link.shared.foreign`, PIC PR 6b; docs/DRIVER.md, *Shared objects*,
  whose refusals of options are recorded restrictions too): a recorded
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
  Accepted: the driver's own GNU ld links, PIE and non-PIE and
  `-shared`, with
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

**Refused: the address of a function with external linkage in a PIC
compile** (fn-ptr F3a, `Driver.FnAddr`, `[driver.fn-addr-pic]`;
docs/design/CODE-MODELS.md §10; it is a conservative scan of the
elaborated function bodies and the flattened static initialisers, not of
the output: `(void)ext;` is refused though lowering emits no address of
`ext`, and a static initialiser's condition that the frontend folds is in
neither, so `static F p = ext ? impl : 0;` and `(&ext != 0) ? impl : 0`
are admitted, with no reference to `ext` in the output, #862; so is
`&ext ? impl : 0` since fn-ptr F3b-i: the slice admits `&ext` in the
retained condition, and the scan sees only `impl`). Under `-fpic` or `-fPIC` (and so in a
`-shared` link of C sources), a unit that forms the address of a
function with external linkage, defined in it or only declared, is
refused: `int (*f)(int) = inc;`, `g = inc;`, `int (*const t[1])(int) =
{inc};`. A `-shared` library binds its references to its exports
locally (`-Bsymbolic-functions`), so a non-PIE consumer's canonical PLT
address of the same function could compare unequal to it (C17 6.5.9p6).
A direct call `inc(0)` and a `static` function's address are accepted,
and so is every PIE compile (`-fPIE`, or the host compiler's default where that is PIE) and every non-PIC one (but see the non-PIE link's refusal below). `--emit-c-unit`
and the reconstruction of `--check-image --c-unit` apply the same
refusal. It is a driver
refusal, not one of the compiler Theorem 1 covers, which accepts the
unit under every code model. The fix needs the GOT slice (`pic`),
which reaches exports through the GOT (and, for an address word in
static data, a loader write the model checks), and with it a decision on symbol
identity: under D1 (CODE-MODELS §10) a locally bound call and a
preemptible GOT lookup could select different definitions, where the
source's one external binding of the name (C17 6.2.2p2, 6.9p5) denotes
one function, and two pointers to it compare equal (6.5.9p6).

**Refused: in a non-PIE link, the address of a function no lean-cc unit
of the link defines (a shared library's, or another compiler's object's)** (fn-ptr F3a, `Driver.FnAddr`, `[driver.fn-addr-nopie]`;
docs/design/CODE-MODELS.md §2; the fix is #859). A non-PIE link
resolves our PC-relative reference in a body to a PLT stub of the
executable's, and a PLT stub is not the function's canonical address
unless `ld` made it so: a shared library's own GOT can give it another,
and the two compare unequal (C17 6.5.9p6; measured, a GCC library's
`grab()` storing its `inc`'s address). An address word in our data
(`static F p = f;` alone), with no canonical PLT entry, the link can
instead leave to the loader, which resolves it to the library's own
address, where the model, whose block for the function is at the PLT
entry, has none. Both are refused, by the link: a dynamically linked
non-PIE executable is refused for the address, in a body or an address
word, of a function a kept lean-cc C unit only declares and no kept
lean-cc unit of the link defines with external linkage (a definition in
an object another compiler made does not count: the check reads the
lean-cc units' sources; an inline definition alone, C17 6.7.4p7, emits
no symbol and does not count either). The delivery link's check refuses
it, `--check-image` of a dynamically linked `ET_EXEC` without `DF_1_PIE`
too (a PIE GNU ld linked at a fixed address gets its own diagnostic),
and so does the driver's own `-z lazy` link, which skips the
linked-image comparison (the common-symbol gate still runs), over the
units compiled in the invocation and the recorded units it replays, a
definition counting only from a unit known to be in the image and only
where the image binds the name in the executable (its dynamic symbol
table does not hold the name, or its `--wrap` name, undefined: a
partial link can keep a unit's note and drop its code), so that where
no readable map settles an occurrence it may refuse a link that would
pass, or where the only unit defining the function is a recorded one
whose replay fails (an image with no dynamic segment, a static link, is
not judged). The address of a function a lean-cc unit of the
link defines with external linkage, and a direct call, are accepted
under `-fno-pie` and `-fPIE` alike: neither compile refuses it (a PIC
compile still does, above), since a `-fno-pie` compile emits, for the same elaborated unit, the code a
`-fPIE` one does and cannot know what its link defines.
Compiling as a PIE is no workaround for a shared library's function
(`putchar`): a PIE takes that address through the GOT too, and `ld`
refuses our `lea putchar(%rip)` (CODE-MODELS §2) where the output has
that relocation (a discarded `(void)putchar;` emits none, so `ld`
accepts it, and a `-fPIE -c` compile of it succeeds; its checked link
still refuses a used declaration whose function the image does not
hold, `Open.declsFit`, unless the unit also calls it), so the refusal's PIE
advice is for a function another compiler's object of the executable
defines, with every input compiled to allow a PIE (a `-fno-pie` object
of another compiler's with an absolute relocation is rebuilt `-fPIE` or
`-fPIC` first).
For an address taken in a body, the fix takes
it through the GOT, as GCC does in a PIE or PIC compile (`movq
inc@GOTPCREL(%rip)` under `-fPIE`; under `-fno-pie` GCC instead writes
the absolute `movl $inc`, and the link makes the executable's PLT entry
the canonical address, which fa-grab's gcc control relies on), which
needs the GOT slice (`pic`) and the canonical-address identity. An
address word in our data (`static F p = putchar;`) forms no address in
an instruction, so GOT loads leave it, and its dynamic relocation, as
they are: it also needs the loader's write to it modelled and checked.

**Failing at the link or the image check: the address of a shared
library's function in a PIE** (fn-ptr F3a; docs/design/CODE-MODELS.md
§2). The compile cannot tell a shared library's function from one
another unit of the executable defines, so it accepts `int (*p)(int) =
putchar;` in a PIE compile. In a function body, the PC-relative
reference cannot be linked into a PIE: `ld` refuses it ("relocation
R_X86_64_PC32 against symbol ... can not be used when making a PIE
object"), and lean-cc passes that error on. As an address word in our
data (`static int (*p)(int) = putchar;`), what happens depends on what
the link makes of the function. When the link gives it no address in
the image, the model's link has no definition of it
(`LinkError.undefinedRef`): the word alone. When the loader writes the
word (a dynamic relocation, as when a direct call gave the function a
PLT entry), the check refuses that. A body's reference needs the GOT
slice (`pic`), which reaches such functions through the GOT; an address
word in our data, `static F p = putchar;`, needs the loader to write an
image word as well, a decision on initialiser relocations that
CODE-MODELS §10 leaves separate (tests/run.sh, the `fa-dso` tests).

**Refused by the link check: common definitions with a volatile part**
(#979). `Driver.CLinkCheck.commonsOKB` (with `volPartB`) checks a
sufficient condition for `C.Linked.WF.commons`: links it refuses, such
as two common `volatile int c;`, may satisfy it. Tests:
`link_commons_vol`, `link_common_vol_alone` in
`tests/lean/StructsTests.lean`. #979 records the exact comparison that
would lift the limit.

**Refused: results returned in memory** (Quake Q5 PR 4;
docs/C-SEMANTICS.md, `c17-1526-1`). The intake (`Slice.check`, row 1)
admits a definition whose structure result is returned in memory
(`C.retInMem`) only when `Slice.retMemDefOk` holds, and `Bounds.check`
(row 2) bounds its parameters. Each case, with its gate and where it is
reported:
* a result structure with a volatile member, at any depth: C17 defines
  returning it, but `C.Red.loadAgg` has no rule for a volatile part, so C
  would be stuck where C17 defines the behaviour (decision 72).
  `slice.type` at the result (`Slice.checkFunType`, as
  `retMemDefOk` fails);
* one with a complex, atomic, `long double`, bit-field or flexible array
  member, or a nested union (`Slice.copyTyOk`; enumerated members of a
  kind of the slice are admitted since Enums E4), a union result, and
  one of more than `maxCopySize` bytes: `slice.type` at the result, as
  above;
* a result with a recorded qualifier, and a definition with an ellipsis
  or without a prototype: `slice.type` at the result, as above. The
  frontend strips an ordinary top-level qualifier (C17 6.7.6.3p5), so the
  recorded-qualifier refusal is defensive; `_Atomic struct S` is refused
  by the shipped profile before the intake (`profile.atomics`). An
  identifier-list definition with a prior prototype gets `slice.function`
  at the definition instead;
* a definition with 22 INTEGER parameters besides the result's address,
  or with more than eight SSE ones: `bounds.params` at the definition
  (`Bounds.check`, through `Bounds.tooMany`, which counts the address);
* a return with a value other than `return x;` of a non-volatile local
  of the result type (#1359; `Slice.retMemOperand`): refused at the
  operand: `return g;` of a global, or of a compound literal, with
  `slice.type` at its lvalue conversion, and other operands by their own
  refusals (`slice.expr`, for example);
* every call in the units of a function with a structure or union
  result, until PR C2: `slice.type` at the call's structure value
  (`Slice.checkExpr`), direct or through a pointer. A declaration of one
  without a body is refused with `slice.type` at its result only where
  the unit uses it (`Slice.checkAt`). A member of such a call's value,
  `f().arr[i]`, stays refused with the call: C17 gives the value a
  temporary lifetime (6.2.4p8) and defines the array conversion and the
  indexing (6.3.2.1p3, 6.5.2.1p2), but the model has no member rule for
  this value, which is not an lvalue.

Tests: `tests/intake/reject/retmem-*.c`, `tests/intake/accept/retmem.c`
(with its foreign caller, `tests/intake/accept-env/retmem.c`), and the
section *Results returned in memory* of `tests/lean/IntakeTests.lean`.

**Refused: the completeness limits of pointers to volatile** (#1190
(a); docs/C-SEMANTICS.md, *What the intake admits*, `volatile-pointers`).
Pointers to volatile objects are admitted, but these forms around them
are refused by the intake (`Slice.check`, row 1, or `Typed`, row 3):
* a read-modify-write of the volatile lvalue at the end of the chain
  (`*p += 1`, `(*p)++`), as of every volatile lvalue (#1346;
  `vol_ptr_rmw_refused`); an ordinary pointer slot on the way, as `*pp`
  of `volatile int **pp`, is updated as any pointer object (`(*pp)++`);
* a conversion of one to an integer (`slice.conv`;
  `vol_decay_conv_refused`), and of a nonzero integer to one
  (`(volatile int *)16`, refused by `Slice.check` though `Typed` admits
  it);
* an array of them as a standalone object (`volatile int *a[2]`), and
  the designator or decay of one that is a member (`s.p` of `struct S
  { volatile int *p[2]; } s`), though such a member is stored, copied and
  initialised with its aggregate; a pointer to an array of volatile
  integers, `volatile int (*p)[2]`, is admitted;
* a `__builtin_memcpy` operand that is one, at any depth
  (`Slice.checkMemcpyPtr`), checked before the operand's conversion to
  the builtin's parameter type. So the destination `(void *)vp` and the
  source `(const void *)vp` are refused, but the source `(void *)vp` (or
  `(void *)vpp`) is admitted: its implicit conversion to `const void *`
  is the outer one checked. With a positive count, valid,
  non-overlapping buffers and an ordinary writable destination, the
  admitted form agrees with C17 both ways in the storage the semantics
  tracks (`vol_ptr_memcpy`; `SemTestsMemcpy.memcpy_volPtr_plain_defined`,
  `memcpy_volPtr_volatile_ub`); for foreign static storage see
  docs/C-SEMANTICS.md, `c17-60`;
* an overflow builtin storing through one (`Slice.checkBuiltinTy`;
  `Typed.ovfTargetOk` is strict);
* a pointer to a pointer to a function with one in its signature,
  `int (**)(volatile int *)` (`slice.type`): `Typed` alone admits it,
  but the intake's value view `Slice.QualType.sliceP?` takes the strict
  branch for it, as for a callback in a function pointer's signature,
  whose own signature stays strict;
* in a function with a variably modified type, a parameter of this type,
  an automatic local initialised with one, or a value of it used, stored or cast
  (a discarded `(volatile void *)p` included): under `vla` a function's
  signatures and every value view are checked at `vol := false` (c-2c's
  design), so it is refused at every flag, while its plain twin is typed
  at `vla := true`. Lifting
  this means typing the `vla` path at `vol` (`Typed.func`'s `vla`
  clause, `usedDeclsOk`, volatile views of the variably modified types),
  measured at 45 trusted lines or more;
* an explicit alignment other than the pointer's own (`_Alignas(16)`,
  `aligned(32)`; `slice.align`; `vol_ptr_align`).
Tests: `vol_ptr_rmw_refused`, `vol_decay_conv_refused`, `vol_ptr_memcpy`,
`vol_ptr_align` and `vol_ptr_limits_refused` in
`tests/lean/VolFlipTests.lean`. #1370 tracks lifting them.

**Refused: the completeness limits of automatic objects and parameters
with a volatile part** (the third volatile flip; docs/C-SEMANTICS.md,
*What the intake admits*, `volatile-locals`). Parameters (prototyped, and since #1679 a K&R definition's of a
type the default argument promotions leave unchanged) and
automatic objects of the slice's volatile objects (an integer type other
than `_Bool` and the enumerated types, or a one-dimensional automatic
array of one; a parameter at its adjusted type) are admitted
(`Slice.checkLocal`, `Slice.autoVolTy`), an automatic one initialised by
stores; these are refused, each a completeness limit (decision 72):
* a K&R definition's volatile parameter of a type the default argument
  promotions change (`volatile char` or `volatile short`, received as an
  `int`, `slice.function`; a `volatile float`, received as a `double`,
  also `slice.volatile`), as a plain `char` one is. One of the slice's
  automatic volatile objects (`Slice.autoVolTy`) of a type the
  promotions leave unchanged (`volatile int`, `unsigned`, `long`,
  `unsigned long`, `long long`, `unsigned long long`; `int f(b) volatile
  int b; { ... }`) is admitted since #1679;
* one not of the slice's volatile objects (`volatile _Bool`, a volatile
  pointer, structure, union or floating object), a `const volatile` one,
  and a volatile array whose innermost elements are not volatile
  (`slice.volatile`);
* an automatic one with no initialiser (`slice.volatile`): the flip
  admits initialised ones only (an addressed one is read by a picked
  value, `Mem.LoadV.wide`; an indeterminate result has no volatile read,
  restriction 2);
* the zero and string steps of an initialiser of one (`slice.volatile`):
  the semantics makes the omitted elements' zero writes volatile writes
  with their events (`Step.initZeroVol`), but the lowering zeroes by
  ordinary `init` instructions, and a volatile string step has no rule
  (`Step.initString`).
Tests: `vol_locals_refused` and `vol_local_leaf_refused` in
`tests/lean/VolFlipTests.lean`, `tests/intake/reject/volatile-local-*.c`
and `volatile-param-knr.c` (the accepted ones in
`tests/intake/accept/volatile-param-knr.c`).

**Refused: a `const` common definition** (#1077,
`slice.const-common`). `Slice.checkGlobal` refuses a common definition
(a tentative definition under `-fcommon` or the `common` attribute,
`GlobalVar.isCommonDef`) whose type is `const`, as
`const int x __attribute__((common));`. Without the refusal its lowered
read-only flag would be a declaration's (the object may be a foreign
read-only definition's), while
the symbol's startup block, its own or another unit's definition's, may
have bits the startup-block model (`C.Block.WritableAt`) lets a store
change (a type `constCovered` does not accept in the defining unit, which
may differ from the common's unit). In C such a store, through a
non-`const` lvalue, is undefined (C17 6.7.3p6); the model's type walk
cannot establish the full `const` coverage that would say so. The
lowering keeps the same refusal (`Lower.constCommonCheck`,
`lower.const-common`) as a guard. GCC's default is `-fno-common` (since
GCC 10). Test: `tests/intake/reject/const-common.c`.

**Refused by the linked-image check: a foreign override of a common of
ours** (#1077, `ImageCommons.overrideProblems`, reported as
`commonProvider`). A link whose model resolves a name one of our units
leaves common to a regular definition in a foreign component the link
selects (an object `lean-cc` did not compile, or an archive member the
link extracts) is refused. A library member the link does not select
takes no part, and shared objects fall under the dynamic restrictions.
The statements read the source as the link resolves it (`Main.srcAt`),
in which such a common is a declaration, and the interface the driver
passes is that of the units with no common overridden. Lifting the
limit needs both the C-link gate and the interface to read the
overridden set computed from the checked link. WinQuake has none, in the
reference link checked (the tracker row's 66 sources with `chase-unit.c`
and `glue.c`, GCC 11.5 `-O1 -std=gnu17 -fcommon`, GNU ld 2.41, `-lm`):
none of its 608 common names has a global definition in glibc 2.34's
`libc.so.6`, `libm.so.6` or `libc_nonshared.a`, in `libgcc.a`, or in the
startup objects (glibc's `crt1`, `crti`, `crtn`; GCC's `crtbegin`,
`crtend`).

**Refused: a unit with two different explicit visibilities** (#245,
`Driver.VisAttr`). Refused: a unit whose visibility attributes (GNU
`__attribute__((visibility(...)))` or C23 `[[gnu::visibility(...)]]`)
have more than one value, as `int a __attribute__((visibility("hidden"))),
b __attribute__((visibility("default")));`; also any value other than
default or hidden, an argument that is not string literals, and a
visibility attribute outside the admitted positions (the entry
*Refused: a visibility attribute outside the admitted positions*):
in a type position, where GCC ignores it while the frontend can give it
to the entity (inside a parenthesis of the code, `int
(__attribute__((visibility("hidden"))) x);`, a parameter, a cast; after
a `*`; C23 `int [[gnu::visibility("hidden")]] x;`), and in some positions
GCC honours (C23 `int x [[gnu::visibility("hidden")]];`, refused under
ruling 10). Also refused: an explicit hidden in a unit with an
assembler label (`EXT int v __asm__("real") __attribute__((visibility("hidden")));`,
`EXT` the storage-class keyword for external linkage): GCC 11 emits
the asm-named undefined symbol `real` default, the backend would hide
it; workaround: drop the label, or the attribute. The scan counts
conservatively an `asm` statement after a `)` (`if (c) __asm__("");`)
as a possible label (the slice refuses `asm` statements anyway). GCC accepts the first
(it keeps each symbol's first visibility and refuses only two on one
symbol). The pinned frontend keeps a symbol's last visibility, and the
AST does not say which declaration gave it, so with one explicit
visibility per unit the two agree on each symbol's value (what GCC
emits for it is then the next entry's and the assembler-label rule's
concern). The refusal message
says how to compile such a unit: one value throughout. For definitions,
`LEAN_EXPORT`'s default with `-fvisibility=hidden` for the rest. The
flag does not replace a hidden declaration of a symbol defined in
another unit (its undefined symbol stays default). For this rule alone,
such a declaration can move to a unit whose explicit visibility is
hidden; a checked link then also needs the symbol's definition hidden
in its own checked unit (the next entry), so the choices that link are:
make the definition hidden in its own unit, or remove the declaration's
attribute.
Lean's generated C passes.
Lifted by per-declaration tracking of visibility attributes in a later
PR (a frontend that keeps each declaration's attributes, or the driver
checking per declaration).

**Refused: a definition made hidden only by another unit's hidden
declaration** (#245, `ImageCheck.hiddenByReference`, round 8 of PR
#469). A checked link in which a checked unit *emits* a hidden
undefined symbol for `x` (a reference its code or data keeps), while no
checked unit defines `x` hidden (its definition is another unit's
default one, or foreign, hidden or not), is refused: the reference would
make the linked definition hidden, and GCC, which drops references in
code it discards (`(void)x`, `0 && f()`, `if (0) f();`, an unused
`static inline` body), can leave it default. This is the image check's,
on the emitted symbols; link admission (`C.Linked.WF.visDef`) reads the
source's references, so a unit whose only use is discarded (`(void)&x`)
still needs a checked C unit to define `x` (C17 6.9p5); with a default
definition there it passes admission, emits no hidden reference, and
this check does not apply. Workaround: give the definition the same hidden visibility
(`visibility("hidden")` or `-fvisibility=hidden` in its checked unit),
or drop the attribute from the declaration.

**Known defect: a system-header definition named only by a retained
typed initialiser** (#989). `Slice.prune` reaches definitions through
the flattened initialisers, so it drops a system header's definition
that only a typed initialiser names after the frontend folded its
condition away: `static int *p = &fromheader ? &impl : 0;`, and since
fn-ptr F3a `static F p = fromheader ? impl : 0;` with a header-defined
function `fromheader`. The frontend's check after pruning then reports
the unknown symbol, and the driver reports it as a bug of lean-cc: the
unit is refused loudly, with no output.

**Refused: a hidden reference only in an unused definition of a system
header** (#245, `Driver.prunedHiddenRef`, round 9 of PR #469). The
intake leaves out the unused definitions of system headers with
internal linkage (`Slice.prune`); GCC at `-O0` may emit them (it does
for a static function that is not `inline` and for a static object, the
cases measured, tests/visibility's `pruned-f.c`, `pruned-g.c`; not for
an unused `static inline` one). When such a definition refers to a
symbol the unit declares hidden and does not define, GCC's object can
have the hidden undefined symbol where lean-cc's has none, so the linked
definition's visibility could differ: the unit is refused,
conservatively, also when the unit's kept code refers to the symbol too
(a kept use can be one emission discards, `(void)&x`, `pruned-d.c`).
Workaround: include a header without the definition, or remove its
reference to the symbol. If the definition is `static inline`, every
other declaration of it precedes the definition in the same file, and
no definition GCC emits reaches it, removing the declaration's attribute
also works. Otherwise the reference is refused by the next entry.

**Refused: an external reference in an unused system-header definition
GCC emits** (#245, `Driver.prunedEmittedRef`, round 11 of PR #469).
This applies when the pruning removes a system-header definition that
GCC at `-O0` emits, and that definition refers to a name with external
linkage, whatever the name's visibility. The driver's root set
approximates what GCC emits, conservatively:
- a static function that is not `inline`, or that has a declaration
  after its definition, which could be the first `inline` one (GCC emits
  a body defined before its first `inline` declaration; round 14);
- a file-scope static object;
- every removed definition those reach through internal references: a
  `static inline` helper one of them calls, a function whose address
  one holds (round 12), or a block-scope static of a function they reach
  (round 14). A block-scope static is not a root of its own.
GCC at `-O0` emits the definition, and its call of the name goes
through `R_X86_64_PLT32`. In a position-independent executable that
relocation makes GNU ld localise a hidden definition of the name, in
this unit or another unit, while lean-cc's image keeps it
`GLOBAL HIDDEN`. Under a pragma that optimises the definition
(`#pragma GCC optimize`), GCC can also call a name the source does not
write (`printf_unlocked` lowered to `puts_unlocked`). Refused
conservatively. A `static inline` definition with no declaration after
it that no such definition reaches is still pruned and accepted, because GCC does not emit it
unused. The driver refuses `-fkeep-inline-functions`, which would make
GCC emit it. `-fkeep-static-functions` keeps only the static functions
that are not inline, which the check counts as emitted at every
optimisation level, so it is accepted. glibc's headers and
Lean's `lean.h` have no such definitions. Such a definition with
assembly (an `asm` statement, whose template can call a symbol or make
it weak, `.weak`) is refused whatever it names (round 13), because the
slice checks the assembly of kept bodies only. Workaround: include a
header without the definition, or remove the path from the emitted
definition to the reference, or the reference itself. A function that
is not inline and that nothing emitted refers to can instead be declared
`static inline`, at its definition or at a declaration before it, with
any later prototype moved before the definition or removed.

**Refused: hidden visibility on a library or reserved name** (#245,
`ImageCheck.libraryName`, rounds 9 and 10 of PR #469 and the ruling
before its round 11). The names are:
- the functions of the C17 library (`libraryNames`: Annex B, the
  clauses 7.2 to 7.30, and Annex K's interfaces), with C99's `gets`
  (removed in C11; glibc declares it in older language or feature modes, as -std=gnu99);
- the math functions of `<math.h>` and `<complex.h>`, and those C17
  7.31.1 reserves (`mathNames`, with their `f` and `l` variants);
- the POSIX and glibc functions GCC may call on its own (`bcopy`,
  `posix_memalign`, the `_unlocked` output functions glibc defines,
  `sincos`, `exp10`, `pow10`), and the names only GCC's builtins call
  (`puts_unlocked`, `printf_unlocked`, `fprintf_unlocked`, which glibc
  does not define);
- the string and memory functions whose builtins the frontend lowers to
  calls (`Ast.libcBuiltinNames`: `memchr`, `strdup`, `index`, ...);
- the library's names of `_` and a lowercase letter that GCC, glibc or
  its startup files can bind for a C program (`_exit`, `_setjmp`,
  `_longjmp`, `_mcount`, `_start`, `_init`, `_end`, ..., in
  `libraryNames`);
- the names C17 7.1.3p1 reserves for every use (`reservedName`): a
  leading `__`, or `_` and an uppercase letter (`__stack_chk_fail`,
  libgcc's helpers, `_GLOBAL_OFFSET_TABLE_`). Other names of `_` and a
  lowercase letter are allowed (`_lean_main`, #243), and so, in
  lean-cc, are names matching C17 7.31's future library directions
  (`total`, `string`), which GCC does not call.

The lists are conservative, not GCC's complete set of library builtins.
GCC can discard a call the source writes and lower a loop to a call of
its own, whose undefined symbol is default whatever the declaration's
attribute (GCC 11, measured with `memset` and `memcpy` at `-O2`); and
in a position-independent executable GNU ld makes a hidden definition
local when such a call refers to it.

So lean-cc refuses:
- at intake, an explicit hidden attribute on such a name with external
  linkage, a declaration's too (`Driver.hiddenCallTarget`; GCC ignores
  the attribute of an internal one, and C17 7.1.3p1 reserves the
  library's names for external linkage);
- at the compile, a symbol of the compiled unit hidden under such a
  name, `-fvisibility=hidden`'s definitions included
  (`CUnit.hiddenLibrarySymbol`);
- in the image check, any such name our units make hidden
  (`hiddenCallTarget`).

Workaround: rename the symbol, or leave it default: remove every
explicit hidden attribute on it, a declaration's included, in every
unit, and give its definition `visibility("default")` or compile that
unit without `-fvisibility=hidden`.

**Refused: a hidden definition the linker made local, outside a
dynamically linked executable or beside another symbol of its name**
(#245, `ImageCheck.hiddenLocalUnwitnessed` and `hiddenLocalized`). GNU
ld makes a hidden definition local, in a dynamically linked executable,
in a PIE when an `R_X86_64_PLT32` relocation refers to it and under
`--export-dynamic`; lld always does.
In a dynamically linked executable the image check reads such a local
symbol as our definition when it is a function or object of nonzero
size whose ordinary section index names an allocated, non-thread-local
section holding it and no
other local symbol (section and file symbols aside), no non-local symbol
of `.symtab` and no entry of `.dynsym` has its name, and compares it at
our definition's address (`Elf.File.localCandidate`, `rawSymbols`). It
refuses:
- a localised hidden definition in a static executable (the reader does
  not read a static executable's locals): GNU ld keeps hidden
  definitions global in a static non-PIE link, so this is lld's static
  links (workaround: link with GNU ld, or dynamically);
- one beside another symbol of its name, such as a foreign object's
  file-scope `static` of it (tests/visibility's `fstatic.c` with
  `picinner.c`; workaround: rename one of them);
- a local symbol of the name the rule does not admit (of zero size, not
  a function or object, in an unallocated section, or of a reserved
  section index such as `SHN_ABS`; a thread-local one is not read, and
  the name is reported as having no definition, `hiddenUndefined`);
- a localised candidate whose ELF visibility is protected or internal
  (`visibility`): the linker keeps a hidden definition hidden (lld) or
  makes it default (GNU ld) when it makes it local;
- in a shared object, every localised hidden definition, for now
  (`hiddenLocalized`; the shared-object slice after PIC PR 5);
- in an executable, a name our units define with the default
  visibility that the image defines by a local symbol the reader kept as
  a candidate (`defaultLocalized`): with `--c-unit`, units checked that
  are not the ones linked (without the visibility options they were
  compiled with, `-fvisibility=hidden` say, or with sources whose
  visibility attributes changed since; check with the original
  inputs), or a default definition the linker
  made local, as GNU ld does in a PIE to `api` when a foreign
  object declares it hidden and calls it (tests/visibility's `hider.c`;
  workaround: drop the foreign hidden declaration, or make the name
  hidden in our units too).

**Refused: a link with `-x` (`--discard-all`)** (#244, #245). `-x`
strips the input objects' local symbols, among them the tagged
section-start labels that place our units' pieces, and keeps the hidden
definitions the linker made local (GNU ld 2.41 and lld, measured). The
check cannot tell such a link from one that discarded our units, and a
localised definition is no witness that the labels were not stripped
(`ImageCheck.localWitness`), so it refuses (`allDiscarded`,
`discardUnwitnessed` or `discardDefined` from the driver's link, and
`anchorMissing` from `--c-unit` or `--unit` against a `-x` image;
tests/visibility). Workaround:
link without `-x`, or with `-X`, which keeps them. (Every C unit has
local anchors; a registry unit given by `--unit` whose pieces are all
anchored on global symbols, as `ImageUnits.dynMain`, has none to strip, and
its link with `-x` is checked.)

**Refused: a visibility attribute outside the admitted positions** (#245,
`Driver.VisAttr`, settled ruling 10 of PR #469). The check is an
allowlist, read from the tokens the parser sees (pragmas it lifts looked
through): a GNU `__attribute__((visibility(...)))` at file scope, outside
every parenthesis, not after a `*`, not on a tag and not in a `typedef`;
a C23 `[[gnu::visibility(...)]]` at file scope at the start of a
declaration. Every other occurrence is refused, where GCC ignores it
(and the frontend could give it to the entity) and where GCC honours it
alike. GCC 11's meaning, measured:

| Refused shape | GCC 11 | Workaround |
|---|---|---|
| `int (__attribute__((visibility("hidden"))) x);` (parenthesised declarator) | ignored, warning; `x` default | the attribute at the declaration's start |
| `int *__attribute__((visibility("hidden"))) p;` (after a `*`) | ignored, warning; `p` default | the attribute at the declaration's start |
| `struct __attribute__((visibility("hidden"))) S {...} s;`, `struct S {...} __attribute__((visibility("hidden"))) s;` (on a tag) | ignored on types, warning | the attribute at the declaration's start, or after the declarator |
| after a tag's name, before a pointer declarator, `struct S; struct S __attribute__((visibility("hidden"))) *p;` | honoured: `p` hidden | the attribute at the declaration's start |
| after a tag and a qualifier, `struct S {...} const __attribute__((visibility("hidden"))) s = {1};`, `struct S const __attribute__((visibility("hidden"))) s;` | honoured: `s` hidden | the attribute at the declaration's start, or after the declarator |
| `typedef int T __attribute__((visibility("hidden")));` | ignored, warning | the attribute on the declarations of objects and functions |
| a parameter's, a cast's, one in `sizeof` or `typeof` | ignored, warning | remove it |
| nested in another attribute, `aligned(sizeof(int __attribute__((visibility("hidden")))))` | ignored, warning | remove it |
| in a block, `{ EXT int y __attribute__((visibility("hidden"))); }` (`EXT` the storage-class keyword for external linkage) | honoured: `y` hidden | a file-scope declaration |
| C23 after a declarator's name, `int x [[gnu::visibility("hidden")]];` | honoured: `x` hidden | the C23 attribute at the declaration's start |
| C23 in the type position, `int [[gnu::visibility("hidden")]] x;` | ignored, warning; `x` default | the C23 attribute at the declaration's start |
| a GNU and a C23 specifier side by side, either order | `__attribute__((aligned(4))) [[gnu::visibility("hidden")]] int x;` is an error; the other order honoured | one syntax per declaration |
| a pragma the parser keeps (`GCC diagnostic`) inside a specifier, `__attribute__((_Pragma("GCC diagnostic push") visibility("hidden")))` | an error (`expected ')' before '#pragma'`); a lifted one (`clang diagnostic`) is looked through, as GCC does | the pragma outside the attribute |

`#pragma GCC visibility` is refused by the frontend, so it is no
workaround here. The C23 rows apply once lean-cc admits C23: today its
semantic profiles are C99's and C17's (#473; `-std=c11` maps to C17's)
and it refuses `-std=c2x`, so no C23 attribute is compiled. Lean's generated C passes.
Per-declaration tracking (provenance) would lift the one-value rule
above; lifting the position restrictions also needs the frontend to
agree with GCC on which entity an attribute applies to (a type-position
one to none).

**Temporarily refused: two GNU folds the frontend gets wrong (#980).**
Until lean-c-frontend fixes them, the driver refuses on the source path
(`--compile-frozen` has no tokens to scan), by a scan of the
preprocessed tokens (`Driver/GnuFold.lean`, system headers included; its
docstring gives the exact shapes):
GNU `__alignof__` of an expression that may designate a function declared
`aligned` above 1 (`driver.alignof-function`); GNU `__alignof__` of an
indirection through what may be a cast of an assignment's result
(`driver.alignof-assign`). The pinned frontend `d4fe3bf7` folds some of
each to a value other than GCC's: it applies an `aligned` inside a
parenthesised declarator, which GCC ignores (`void
(__attribute__((aligned(32))) g)(void);` then `__alignof__(g)`,
lean-c-frontend#543), and folds a compound assignment whose offset has
a side effect from the assigned pointer (`*(char *)(p += (i = 0))`,
lean-c-frontend#541; #1417, docs/TRUST.md). The scans also refuse
neighbours whose value is right, which they cannot tell apart without
types and scopes (`__alignof__(g)` with the attribute after the
declarator, `*(F *)g` with a function typedef `F`, `*(char *)(p = q)`,
`*(long *)(p = q)`; the module docstring lists them). TODO: lifted with
the pin of each fix. A third, a statement expression whose last block
item is a declaration GCC skips after an expression statement
(`driver.stmt-expr-decl`), is admitted since the pin folds it as GCC
does (#1135), and so is issue #997's statement expression that ends in
a `fallthrough` attribute statement after an expression statement
(`driver.stmt-expr-attr`; `sizeof (({ 1L;
__attribute__((fallthrough)); }))` is 1, as in GCC 14).

**Newly refused: the dependencies of an unused inline body under another
`__asm__` name of a used symbol.** Since lean-c-frontend 521a0a90 (#184) the
frontend keeps such a body as a shared-name entry
(`sharedFunctions`), and pruning keeps it with the symbol's entry, so
the unit stays well typed; main's frontend discarded it. These of its
dependencies are then kept and refused when outside the slice, although
no expression uses the other name: a system-header `static` function
it alone calls (that function's own refusal, `slice.type` for a
`double` one), and a system-header `static` object it alone reads
(`slice.type` for a `double` one). These refusals are new: main
admitted both. (A string literal in such a body, IntakeTests
`sharedStrSrc` and `prune_shared_names`, was refused the same way
until literal expressions joined the slice; it is now kept and
compiled.) Lifting them means
pruning a shared-name body no call can reach, with its dependencies,
while keeping the unit well typed (#368).

**Newly refused: a foreign function declared `T f();` in a link with a
call through a pointer that passes an argument** (#1437). Such a call may
reach `f` by an address foreign code gives and pass the parameters `f`'s
definition takes, a defined call, so the arity zero its direct calls
show is no contract for it (`ImageCheck.protosOf`, `argCallInd`). The
link then has no contract for `f`, and the link model refuses its
reference (`LinkError.noArity`): `lean-cc` refuses the build, and
`--check-image` asks for `--foreign=f:N`. Main derived `f:0`, so it
rejected a truthful `--foreign=f:1` and kept a definition's seven
INTEGER parameters from the six-INTEGER gate. A call through a pointer
with no argument does not count. Lifting it for builds means reading the
foreign definition's arity from the object, or a build-time
`--foreign`.

**Admitted since the frontend pin of #887: `(void *)0` against a
function pointer** (fn-ptr F3a, #752). `p == (void *)0`, `(void *)0 ==
p` (so `p == NULL` with the `<stddef.h>` `NULL` the host's GCC gives, `((void *)0)`; C17 7.19p3 leaves its spelling to the implementation) and `(F)(void *)0` are admitted:
the pinned frontend converts the null pointer constant by
`nullToPointer`, as C17 6.3.2.3p3 makes it (tests/intake/accept/funptr.c).
Before that pin it gave a `pointerToPointer` between `void *` and the
function pointer type, which the slice refused with its own message; since
fn-ptr F3b-i such a conversion is refused as every conversion between a
function pointer and `void *` is (`slice.conv`, J.5.7).

**Still refused, with an explicit guard: a function pointer as a
`__builtin_memcpy` operand** (fn-ptr F3a, #752). Before F3a it was
refused with every other use of a function pointer type (`slice.type`);
F3a gives it its own guard and message: `__builtin_memcpy(b, fp, 8)`, a
function pointer converted to `void *` or `const void *` as an operand
(`Slice.checkMemcpyPtr`, `slice.conv`). C17 converts a
function pointer to `void *` only by a cast of a null one (6.3.2.3p1,
p4, p8, 6.5.4; the argument's implicit conversion violates 6.5.2.2p2 and
6.5.16.1p1 whatever the value); any other is no C17 conversion (J.5.7
lists it as a common extension, routed to gnu-ext), so it stays refused whatever the value, as every
conversion between a function pointer and an object pointer is; its
message suggests `&fp` when the operand reaches the slice check (under
`-std=c17` the frontend rejects an implicit conversion,
`[conv.incompatible-pointer]`, C17 6.5.2.2p2, 6.5.16.1p1, before it
can) and its outermost conversion, implicit or explicit, is from the
function pointer
(`__builtin_memcpy(b, fp, 8)`, tests/intake/reject/fnptr-memcpy.c, `__builtin_memcpy((void *)fp, b, 8)`,
`__builtin_memcpy(b, (const void *)fp, 8)`); when the function
pointer's conversion is inside another, as `(void *)fp` as the source
is, which the frontend converts again to `const void *`, the inner cast
gets its own J.5.7 message, without the suggestion (a copy of a function pointer object's bytes through `unsigned char`
storage is another matter, docs/C-SEMANTICS.md, *Pointers through
bytes*: `c17-152` for a partly overwritten representation, `c17-157`
for a whole copy's provenance). `Typed`
refuses it too (the operand's conversion needs an object pointer), so
the intake refuses it first. F3a also refused a function pointer as a
variadic argument (`sink(1, f)` for an `int sink(int n, ...)`,
`Slice.checkVaArgs`); fn-ptr F3b-i admits that, with function-pointer
parameters and results.

**Refused since fn-ptr F3b-ii: function types naming twin structures
or unions** (decision-72 case 2). F3b-ii admits function-pointer types
whose signatures hold pointers to structures and unions, at any depth
(`int (*)(struct S *)`; F3a and F3b-i refused them all). It refuses
such a type (`slice.fnptr-twin`) only when an entry it names has a twin
(`Slice.compTwin`) in the unit (`Slice.checkTwins`), or in another unit
of the link that the link check does not find compatible with it
(`CLinkCheck.twinUnitsOK`): another structure or union of one tag and
kind, whatever its members, or, untagged, one with the same member
names, offsets and bit-field layouts, sizes and member types not
compared (`C.CompMatch` asks for one size where C17 6.2.7p1 does not:
a flexible array member against `char d[8]`). That is a coarse
over-approximation of the pairs another unit's single type may be
compatible with: `ldiv_t`- and `lldiv_t`-shaped untagged pairs are refused
though no type is compatible with both, and two units' differing
`struct S`, both named in function types, though no third unit declares
`struct S` incomplete.

**Refused for missing capabilities** (PR #978): a frozen AST document
that does not declare every capability of the pinned encoding
(`sizeof-erased-vm`, `used-externals`), as one from a frontend before
those guarantees, is refused before the round trip and before anything
is written (`Driver/Main.lean`, `tests/driver/frozen-ast.sh`);
regenerating it with the pinned frontend lifts it. The check bounds the
encoding, not the producer: a document from another pin that declares
the capabilities is accepted (docs/LVCC-COMPILE.md, *Frozen units*;
#1134).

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

**Refused: compressed debug sections in the debug-section read-back**
(#990; M11 D1b3b-ii, coordinator ruling Q8 (c), 20 Dec). The checked
link reads the debug sections of its C inputs back, and `--check-image`
reads the image's. Both compare each C unit's compilation unit and DWARF
version with its record (`Driver.DebugRead`). Neither decompresses. A
debug section with `SHF_COMPRESSED` set (`zlib-gabi`; any of the GNU
debug families: `.debug_*`, `.gnu.linkonce.w*`, `.gnu.debuglto_*`), or
one named `.zdebug_*` (`zlib-gnu`), gets its own verdict, "its debug sections are
compressed", in any C input of the checked link and in any image
`--check-image` checks against source records. A link under
`-Wl,--compress-debug-sections` still passes, because its inputs are
uncompressed. `--check-image` of its output is refused when the linker
compressed a debug section (it leaves one uncompressed that compression
would not make smaller). The limit is in completeness only. Lifting it
needs a trusted inflate
(#990).

**Refused: an `ld -r` object of one lean-cc unit and foreign
debug information** (M11 D1b3b-ii). The checked link reads the debug
sections of an input with exactly one unit record as that unit's alone.
A compilation unit that is not that unit's is therefore refused, and so
is a `.debug_info` or `.debug_line` section when the unit has none (a
level-0 unit's `-S` output assembled with `--gdwarf-5`). `ld -r` of such
a unit with a foreign object that has debug information is refused for
the same reason. Two or more lean-cc units in the `ld -r` object remove
that refusal, and so does giving the foreign object to the final link as
its own input. In either case a foreign compilation unit whose root has a
form the reader does not read is still refused, wherever it is read: in
the `ld -r` object at the checked link, and in the image at
`--check-image`.

**Refused under musl's loader: version tables** (MUSL-SH-3). With
`--check-image=FILE --loader=musl` (`Elf.Loader.musl`), the reader refuses a
dynamically linked file or shared object that has a version table or
count: a `DT_VERSYM`, `DT_VERNEED`, `DT_VERNEEDNUM`, `DT_VERDEF` or
`DT_VERDEFNUM` tag, or a section of type
`SHT_GNU_versym`, `SHT_GNU_verneed` or `SHT_GNU_verdef`
(`Elf.File.dynamicErrors`; `ElfTests.dyn_musl_versions`). musl's lookup
reads the version table only for its hidden bit and ignores version
names (docs/TRUST.md, *musl's dynamic loader*, *Lookup*), while the
reader's version checks describe glibc's versioned binding. This is a
restriction, not a requirement of musl: a musl program linked against a
library with symbol versions can load, and the check refuses it. musl's
own `libc.so` defines no versions, so a link against it acquires no
version requirement from it (the link's own objects can still define
versions). Lifting the restriction needs a model of musl's
hidden-bit-only lookup.

**Refused under musl's loader: copy relocations** (MUSL-SH-3). With
`--check-image=FILE --loader=musl`, an `R_X86_64_COPY` is refused
(`Elf.File.dynamicErrors`; `ElfTests.dyn_musl_copy`). musl applies it,
copying from the first eligible definition its lookup finds after the
executable, but the reader does not check that provider. This is the
musl profile's rule (docs/design/MUSL-SHARED.md, the PIE ruling), not a
requirement of musl: for a direct (non-GOT) reference from non-PIC code
to a library's object, as in link-image's `muslcopy`, GNU ld makes one by
default (without `-z nocopyreloc`), and the check refuses it. Lifting it is I14.

**Refused under musl's loader: lookups the reader's walk would treat
otherwise** (MUSL-SH-3). With `--check-image=FILE --loader=musl`, a
file with neither `DT_GNU_HASH` nor `DT_HASH` is refused (musl's lookup
reads one unconditionally), and so is a file in which, for some dynamic
symbol's name, musl's lookup in that file (the name's first entry, if
`find_sym2` accepts it) and the reader's glibc walk find different
entries, or the first entry is undefined with a nonzero value
(`Elf.File.muslLookupDiffers`; `ElfTests.dyn_musl_lookup`,
`ElfTests.dyn_musl_hash`). Examples, each as the name's first entry in
its hash chain: an absolute export of value 0, or an indirect function or
a local entry of nonzero value (which the reader's filter takes and musl
does not), or any entry musl does not accept followed by one the
reader's walk takes. musl can load such files. Lifting the
restriction is I3 and MUSL-SH-5, a model of musl's lookup.

## Refusals kept for agreement with GCC

* **Temporarily refused: GNU `__alignof__` of an expression with a
  comma** (`driver.alignof-comma`, `Driver/AlignofComma.lean`, PR #978).
  The frontend at `a467f1b8` folded the alignment of a comma
  expression from its right operand only:
  `__alignof__(*(char *)(tick(), p))` with `long *p` was 8, where GCC 11
  and 14 and the frontend pin before give 1
  (`tests/intake/driver-reject/alignof-comma.c`). The current pin
  `d4fe3bf7` gives 1 there, but still 8, GCC 14's 1, with a compound
  literal on the left (`((int){0}, p)`) and for a comma with a side
  effect in a compound assignment's offset (`p += (i++, 0)`;
  `alignof-comma-literal.c`, `alignof-comma-effect.c`,
  lean-c-frontend#541 and lean-c-frontend#542; the control without a
  comma, `tests/intake/driver-accept/alignof-no-comma.c`, is 8 in both).
  The driver refuses every `__alignof__` or `__alignof` token whose
  operand has a `,` inside parentheses, brackets or braces, in the whole
  preprocessed unit: a guard broader than the defect (a call's
  arguments, a function type's parameters, GCC's own `(0, p)`). Not on
  `--compile-frozen`, whose AST holds only the folded constant. TODO:
  lifted with the pin of the frontend's fix.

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
  (`Slice.Expr.initPure`), and either the stores (`.store` steps) are out
  of layout order (`layoutDescentAt?`) or such a value names the object and there is a
  zero or string step (`Slice.checkInitOrder`). So `struct P p = {.y = n, .x = 0};`
  is refused though `n` is an ordinary local independent of `p`, and no
  observation changes.
  Lifting the refusal means the semantics adopting the pinned GCC's order for
  these initialisers, and the intake rule then going.
* **An initialiser value that names its object and may read or modify
  an object** (`slice.init-order`, `Slice.compSelfUseAt?`, `Slice.selfReadAt?`).
  Four separate refusals, each with its own lift:
  1. *An initialiser with a member step* (`compSelfUseAt?`: an object
     with a structure or union in it, initialised member by member): any
     such value is refused, the braced list included (`struct S s = {1,
     (s.a = 9, 2)};`, `{1, s.a ? 2 : 3}`), because the pinned frontend
     elaborates a compound literal of the structure's type as the list it
     holds (GNU, `compoundAsList?`), and `struct S s = (struct S){1, (s.a
     = 9, 2)};` gives `s.a == 1` in C17 (the literal is its own object,
     6.5.2.5p4-p6, 6.7.9p13), 9 in the steps with the second value
     evaluated in place (GCC gives 9 too), 1 with it evaluated early
     (`Step.initEarly`). Main
     refused these two, whose write is in a later value; it accepted the
     first-value spelling `struct S { int x, y; } s = {(s.y = 9, 1), 2};`,
     which its hoisting check did not look at, and which this check
     refuses, a deliberate narrowing (C17 6.5.17p2, 6.7.9p19). Lifting it needs the frontend to keep the
     literal's origin in the steps, and then the rules below for
     structures.
  2. *A read of the object*, in an array of scalars: every value naming
     the object that reads it is refused, `{a[1], 1}`, `{1, a[1]}`, a
     variable index (`{1, a[i]}`) and `int a[2] = {1, a[0]};` alike. The
     semantics evaluates an initialiser's values in any order, each just
     before its store or earlier (`Step.initEarly`, C17 6.7.9p23; since
     lvcc #688; a value with the implicit conversion as if by assignment,
     `convAtWrite`, only as the head step), so even a read of an element
     an earlier step stores may come before that store in an unconverted
     value (the test is syntactic, so `long a[2] = {1L, a[0] != 0};`,
     whose converted value is evaluated after the store of `1L`, is
     refused too), and before its store an element holds an
     indeterminate value (no prefill for an array of scalars,
     `Step.initS`, unless another value's write stored it; a structure
     would read the prefill's 0, unless another value's write changed it,
     `Step.initAgg`, where C17 has an indeterminate, possibly unspecified
     value), whose use the semantics makes undefined where C17 gives an
     unspecified value for a multi-byte integer element (`c17-147`:
     copying it into another element is defined, a later use needing its
     value, such as returning it, is not; a character element's read
     picks a byte instead, defined, and is refused all the same). The pinned frontend and GCC 11.5 at
     `-O0` evaluate `{1, a[0]}`'s `a[0]` after the store of 1 and give 1.
     Main refused it as well, for the frontend's hoisting of the value
     before every store (`Slice.checkHoisted`, retired with lean-c-frontend's
     decision 56). Lifting it needs the intake relying on the
     indeterminate-value rules once `c17-147` is lifted (#574), and for
     structures a prefill that keeps the indeterminate bytes of the
     subobjects the initialiser stores; or a proof that the read comes
     after the store in every execution the semantics has. Where a write
     sequenced before the read has written the subobject, in an earlier
     value or in the same one (`{(a[2] = 9, 1), a[2], 3}` reads 9 when
     each value is evaluated in place, as in GCC, and may read `a[2]`
     before the write; `{(a[1] = 9, a[1]), 3}` reads 9 in every order,
     the comma sequencing the read, 6.5.17p2), the refusal stands too (the first for a read
     after an earlier value's write, the second for the read). A value
     that reads another object and only compares the object's address
     (`{1, n + (a != 0)}`) is refused too: the whole value is not pure,
     and `Expr.selfUsesStored` takes no address of the object as a use;
     lifting it means recognising an address test that publishes nothing
     inside an otherwise impure value. Passing the object's address on
     (`{1, f(&a[1])}`) is refused too, and needs more than that: the
     callee may write through the pointer, and `int a[12] = {1,
     put(&a[2]), 0, ...};` with `put` storing 9 gives 9 under the pinned
     GCC (which zeroes the array first and makes no store of the 0) and 0
     in list order, so its lift needs the escape analysis of refusal 4
     and the store agreement of refusal 3 as well. A write's destination
     must be a constant path the path recognizer
     (`Slice.Expr.selfPath?`) takes, a nonnegative index that elaborates
     to an integer constant node under a dereference the frontend marks
     as a subscript: `{1, (a[(int)0] = 9, 2)}`, `{1, (a[1 - 1] = 9, 2)}`
     and `{1, (*(a + 0) = 9, 2)}` are refused, `{1, (a[0] = 9, 2)}` and
     `{1, (0[a] = 9, 2)}` accepted; lifting that needs a value-preserving
     recognition of constant indices and of the dereference spelling
     (6.5.2.1p2).
  3. *A write the pinned GCC may order differently*: a value may write,
     by a simple assignment to a constant path, only elements earlier
     `.store` steps stored (a string step's bytes do not count) or ones a later step stores a value into that
     elaborates to a nonzero integer constant with no conversion node
     (an `.intConst`, for example a literal, an enumeration constant, a folded `__builtin_constant_p`, a `_Generic`
     selecting one; `3U` into an `int` element does not count, though
     its value is 3) (`{1, (a[0] = 9, 2)}` and `{(a[1] = 9, 1), 2}` are accepted),
     since GCC at `-O0` zeroes a large array first and leaves out its
     explicit stores of 0: `int a[12] = {1, (a[2] = 9, 2), 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0};` gives `a[2] == 9` there and 0 in list order
     (tests/intake/reject/init-self-write-zero.c; on main refused for
     the write in the second value, accepted in the first). This is a
     GCC-agreement refusal (decision 43), independent of any prefill.
     C17 fixes the 0 here (6.5.17p2 sequences the write before the
     value 2, and 6.7.9p19 the initialisation of `a[2]` after `a[1]`'s),
     so neither the lowering alone (the target would return 9 for a
     source that returns 0) nor the semantics (it would lose the defined
     execution, `1 / (a[2] == 0)`) can follow GCC's skipped store:
     lifting it needs a proof that the skipped store is unobservable in
     the admitted programs, or a baseline that agrees on the observable
     case.
  4. *A value naming the object that may read or modify an object, after
     a stored value naming it that reads nothing, or after a write*
     (`dirty`): after any stored value naming the object that reads
     nothing (an address, `void *a[2] = {a, (a[0] = 0, (void *)0)};`, and
     conservatively a value computed from one, `{a != 0, (a[0] = 9, 2)}`)
     or after a write, a later value naming the object must itself read
     nothing (`{1, (a[0] = 9, 2), (a[1] = 5, 3)}` is refused; `{1, (a[0]
     = 9, 2), a != 0}` is accepted), since the slice tracks neither pointers stored in the
     object nor which bytes a write to a union member leaves unspecified
     (6.2.6.1p7). Lifting it for values that read nothing of the object
     and only write known scalar elements, as in `{1, (a[0] = 9, 2),
     (a[1] = 5, 3)}` (no pointer stored, no union), needs an argument that
     the writes' orders the semantics has agree with GCC's; lifting it for
     pointer-mediated reads or overlapping union accesses needs that
     tracking.
  A whole-object store (a scalar's initialiser, `int x = x + 1;`) is not
  checked: it has no prefill.
* **GNU range designators whose value reads an object**
  (`slice.range`, `Slice.checkLocal`, `Slice.checkReplicated`). Since
  lean-c-frontend's decision 56 (lean-c-frontend#318) the frontend holds
  a range's value, in a function's body (at file scope it makes none), in
  a `__range.N` temporary when it reads an object, not
  only when it has side effects, both by a syntactic test (an lvalue
  conversion among the operands the frontend's traversal keeps, both arms
  of a conditional included, a fixed-size `sizeof` operand or an
  unselected `_Generic` association not:
  `[0 ... 1] = 1 ? 7 : n, [1] = 2` gets a temporary, refused, though its
  one surviving store reads nothing, C17 6.5.15p4; lifting that is the
  frontend's, testing only evaluated operands): the first surviving store of each
  such leaf assigns its temporary and the leaf's later stores read it, so each such leaf is evaluated
  at most once, while the value's other expression leaves are still
  repeated at each element (`[0 ... 1] = {n++, (int *)16}` holds `n++`
  and repeats the cast). It does so only for a range of more than one element
  (`[0 ... 0] = n` is one store, accepted), with one temporary for each
  such expression leaf of the range's value (`[0 ... 1] = {n, m}` gets
  two, each refused; `[0 ... 1] = s` with a structure `s` gets one of the
  structure's type). The
  pinned frontend mis-elaborates a range nested in such a range
  (`struct R r[2] = {[0 ... 1] = {.v = {[0 ... 1] = n}}};` reads an
  undeclared `__range.0`), which the driver reports as the frontend's
  well-typedness failure before the slice check. The intake has no rule for that
  temporary and refuses the range. So `int a[2] = {[0 ... 1] = n, [1] =
  0};`, which the intake accepted while the frontend repeated such a
  value at each element (one read survived the override), is now
  refused; `int a[4] = {[0 ... 3] = n};`, refused before for its
  replicated reads (`checkReplicated`), is refused for the temporary too
  (`tests/lean/IntakeTests.lean`, the range guards). A range with no
  temporary repeats each leaf of its value at each element (and one with
  a temporary repeats its other leaves), in an
  automatic object's steps (an expression as a store, a string as a
  string step, `{}` as a zero step; a static object's range is in its
  typed initialiser and flattened data); the intake accepts the repeated expression stores only when
  every defined evaluation gives one value within an execution, with
  the choices already made in it (`[0 ... 2] = 1 / 0` is
  accepted: the check does not show an evaluation defined;
  `Slice.checkReplicated`, for an
  automatic object; a static one's typed initialiser is checked
  recursively, `Slice.checkStaticInit`, and its flattened values by
  `Slice.checkGlobal`, so `unsigned long p[2] = {[0 ... 1] = (unsigned
  long)&x};` gets a `slice.init` for each retained pointer-to-integer
  conversion): `[0 ... 1] = 7` is accepted, while `[0 ... 1] =
  (int *)16` (each conversion takes the provenance exposed then) and,
  with floats, a value of floating type other than a constant, or one
  with a floating arithmetic or unary operation, a floating comparison
  or a conversion from a floating operand in it (`[0 ... 1].x = 1.0 +
  1.0`, `[0 ... 1] = (int)1.0`, `[0 ... 1] = (0.0 == 1.0)`, refused
  conservatively, though these have one result; `0.0 / 0.0` may give
  another quiet NaN at each evaluation; `[0 ... 1] = !1.5` is accepted)
  are refused with no temporary. The pinned frontend also holds a range
  of a block-scope `static` object in a temporary when its constant
  value names an object it does not evaluate (`static int a[2] = {[0
  ... 1] = 0 && n};`, and `1 ? 3 : n`, which GCC accepts): the frontend
  refuses it (`initializer element is not constant`), and with both
  elements overridden (`[0] = 1, [1] = 2`) the intake refuses the
  leftover temporary (`slice.range`); `{0 && n, 0 && n}`, `[0 ... 0] = 0
  && n` and the file-scope range elaborate and pass `Slice.check`. The source driver refuses those of
  these that elaborate (the frontend's error comes first for the others)
  earlier, `driver.bool-init` (an identifier in the static initialiser of
  an integer object, `Driver.BoolInit`), the overridden range before its
  `slice.range` and `unsigned long p[2] = {[0 ... 1] = (unsigned
  long)&x};` before its `slice.init`s: the verdicts above are the
  frontend's and `Slice.check`'s on the elaborated unit. Lifting the
  frontend's refusal means the frontend introducing range temporaries
  only for runtime initialisation, and admitting the programs means
  lifting `driver.bool-init` as well. A range temporary can also outlive
  its initialiser's erasure: `int f(int n) { return sizeof((int[2]){[0
  ... 1] = n}); }` keeps `__range.1` among the locals with no access to
  it left (C17 6.5.3.4p2: the operand is not evaluated) and is refused
  for it (`slice.range`); lifting that is the frontend dropping (or the
  intake recognising) a temporary nothing accesses; the same holds for a
  range whose stores the overrides all drop (`struct P a[2] = {[0 ... 1]
  = s, [0] = {3}, [1] = {4}};`, refused for its temporary alone, which
  gets no `slice.init` advice). Removing an unused temporary suffices
  only when the initialiser was erased or every store of the range was
  replaced; a partial override of a braced range's elements also needs the
  surviving values and effects shown to agree with GCC, or the recorded
  divergence (C-SEMANTICS, *Known imprecisions*) carried into the
  admitted programs: with `struct P { int x, y; }`, `{[0 ... 1] =
  {bump(), 7}, [0].x = 2, [1].x = 3}` has a dead temporary, yet its steps
  store 7 into both `y` members, which GCC 11.5 at `-O0` leaves zero, and
  `{[0 ... 1] = {bump(), 7}, [0].y = 5, [1] = {3, 4}}` has a live one
  whose steps call `bump()`, which GCC does not (each gets exactly one
  `slice.range`). That is a smaller lift than a live
  temporary's: lifting the refusal of a temporary that is accessed means
  admitting it: its assignment in the first surviving store and its
  reads in the later ones, with the temporary named by nothing else, and
  for a structure-valued range the whole-structure assignment and reads
  as well; lifting the
  second needs the replicated value shared, or shown safe to repeat:
  one result, and the same definedness, effects and observable state and
  future behaviour as a single evaluation (not equal memory records: a
  repeated pointer comparison records an equal constraint twice; a direct AST client's `(ticks++, 7)` has one result but
  increments twice).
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
