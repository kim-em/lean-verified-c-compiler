# Failure census

PLAN.md (*The compiler*, *Failure census*) asks for every error branch
of the compiler to be listed here, each either a documented rejection
decided by a source predicate that is a premise of the totality theorem,
or proved unreachable. The totality theorem is about
`VerifiedCC.Compile.compileUnit` (`VerifiedCC/Compile/Pipeline.lean`);
its statement is `Main.TotalStatement` (`Main/Correctness.lean`), and
`Main.total_of_passes` (`Main/Compose.lean`) proves it from the lanes'
totality lemmas.

Status: **milestone 3, in progress.** The census is of the code at this
commit; each lane updates its rows when its pass lands, and a new error
branch is added here in the same change that adds it.

## Error type

Every error of `compileUnit` is a `CompileError`
(`VerifiedCC/Compile/Error.lean`):

* `rejected reasons`: the unit is outside the supported source domain,
  each reason from a named source predicate;
* `internal pass msg`: proved unreachable on accepted units (or a
  placeholder of a pass not yet written, below).

No other failure is representable (COMPILER-ARCH.md, decision D5):
`linearise` and `select` are total functions with no error type, and the
`Backend` interface (`Backend/Target.lean`) gives only `emit` an error
branch; between the passes, the pipeline's decidable checks (rows 6 to
8) are internal errors, so that correctness may assume what they check
and totality owes it.

## Branches

| # | Where | Branch | Kind | Discharged by |
|---|---|---|---|---|
| 1 | `Compile/Lower.lean`, `lower` | `.rejected (Slice1.check p)` when the check finds a reason | documented rejection | the premise `Slice1.InSlice1 p` (`(check p).isEmpty = true`, decidable, independent of the compiler; `Frontend/Slice1.lean` documents every reason) |
| 2 | `Compile/Lower.lean`, `lower` | `.rejected` for `Bounds1` (every function type at most six parameters, objects below `2 ^ 62` bytes; COMPILER-ARCH.md, section 3.1) | documented rejection | the premise `Bounds1 p` (`Frontend/Bounds1.lean`) |
| 2a | `Compile/Lower.lean`, `lower` | `.rejected` for `Names1` (symbols are ASCII identifiers, not `_GLOBAL_OFFSET_TABLE_` or `__vcc_…`, distinct) | documented rejection | the premise `Names1 p` (`Frontend/Names1.lean`; docs/C-SEMANTICS.md, *Implementation limits of totality*) |
| 3 | `Compile/Lower.lean`, `lower` | `.internal "lower"` | **placeholder** (lane A) | removed when the lowering lands; `Lower.total` then shows the success of `lower` on accepted units |
| 4 | `Backend/X64/Emit.lean`, `emit` | `.internal "emit"` | **placeholder** (lane E) | removed when emission lands |
| 5 | `Backend/X64/Emit.lean`, `emit` | `.internal` when the asm library's `Program.check` (and `checkCodeModel .nonPic`) reports a problem | proved unreachable | `emit_check` (lane E): the checker accepts every emitted program; with it `Emit.total` |
| 6 | `Compile/Pipeline.lean`, `checkLowered` | `.internal "pipeline"` when the unit lacks `Frontend.Typed1` or `Proof.Progress.Scoped1` | proved unreachable | the totality premise: `WellTyped` is to imply both (`total_of_passes`, hypothesis `intake`; lane A's lowering also checks `Typed1`) |
| 7 | `Compile/Pipeline.lean`, `checkLowered` | `.internal "pipeline"` when the lowered unit is not `Lc.Ok` | proved unreachable | `Lower.total` (lane A) gives `Lc.Ok` of the lowering |
| 8 | `Compile/Pipeline.lean`, `checkLinearised` | `.internal "pipeline"` when the linearised unit is not `ShapeExtra` (lane D) | to be proved unreachable | `total_of_passes`, hypothesis `lin_checks`: owed from the lowering (lanes A, B, D) |
| 9 | `Compile/Pipeline.lean`, `checkLinearised` | `.internal "pipeline"` when the linearised unit fails `progExtra` (lane C's `Bridge.ProgOk` beyond `Cfg.Ok`: slots of positive size and of an alignment dividing 16, calls agreeing with their signatures, returned values of the result type) | to be proved unreachable | `lin_checks`: the calls and returns from `Lc.Ok`'s `Stmt.check` through linearisation, the slot sizes from the lowering, the slot alignments from the first slice's natural alignments (`Slice1.checkAlign`; lanes A, B) |

Totality is stated for unit tags the asm library accepts
(`Opts.TagOk`, a premise of `TotalStatement`: a plain label starting
with a letter or `_`, not `__vcc_…`); the driver chooses them (`u1`,
`u2`, …). A tag that is not is a driver error, not a branch of the
compiler's census.

The source predicates of the totality premise (`Accepted`) are the
frontend's `WellTyped` (lean-c-frontend milestones 5 and 6), `InSlice1`
(row 1), `Bounds1` (row 2) and `Names1` (row 2a): `Main.TotalIntakeStatement`. None is equivalent to "the compiler
succeeds": each is a decidable predicate on the AST, stated without the
compiler. A new predicate needs a stated reason here and in
COMPILER-ARCH.md (*Open points*).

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

Until rows 3 and 4 are replaced, `compileUnit` fails with an internal
error on every unit in the slice; the driver still reports that code
generation for C is not implemented, and the milestone-1 placeholder
backend (`Skeleton/Backend.lean`) builds the fixtures. No theorem
mentions the placeholders.
