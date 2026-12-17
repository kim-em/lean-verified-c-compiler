# As defined as C17, within an explicit profile: design

Status: **design note** for decision 51:a (2026-12-17), in two parts.
This part fixes the principle, the convention for "more defined than
C17" (applied in docs/C-SEMANTICS.md), the profile record (landed as
#232) and how the work is split into PRs. The design of typed blocks,
abstract bytes, bit-fields under the new bytes, atomic aggregates, the
`restrict` association rule, what is left for later, and the PRs that
implement them (3 to 5b), with which proofs they break, is the stacked
design PR, #280, which extends this note. Shared definitions
(`Mem`, `Block`, `AByte`) are restructured only after that part is
approved.

Inputs:
- `.decisions/resolved/51-as-defined-as-c17.md`, and the design audit of
  2026-12-17 (`.decisions/design-audit-2026-12-17.md`, sections P4, P5 and
  the concurrency note);
- PLAN.md (*The source semantics*, *Memory*, *Effective types*; *Language
  scope*), `docs/C-SEMANTICS.md`, `docs/PROFILE.md`, `docs/DRIVER.md`;
- C17 (N2176), cited, like docs/C-SEMANTICS.md, by N1570's clause and
  paragraph numbers (its opening: C17 changes nothing used here), which N2176 numbers differently in places (6.7.3 among
  them: N1570's 6.7.3p6 and p9, cast-away qualifiers and array element
  qualifiers, are N2176's p7 and p10), except where docs/C-SEMANTICS.md's
  opening lists a C17 number (7.17.7.4p2 here is C17's, which compares
  memory contents; N1570's p2 compares values): 3.14, 5.1.2.4p4 and p25, 6.2.5p20 and p26, 6.2.6.1p4–p7,
  6.2.6.2p1–p2, 6.4.5p7, 6.5p2, 6.5p6–p8, 6.5.2.3p3 and p5, 6.5.2.5p7,
  6.7.2.1p11–p18, 6.7.3p6 and p9, 6.7.3.1, 6.7.9p10, 6.8.5p6,
  7.17.7.4p2–p4 (with its NOTE), 7.24.2.1;
- the open PRs that touch the same definitions: #165 (atomics), #162
  (a non-volatile access to a volatile byte is undefined), #217 (bit-level
  footprints), #222 (`const` and `restrict` in the intake), the
  eval-order-nondet branch (deferred stores, `PendStore`), #149 (the
  concurrency note), and decision 49:d (one list of static objects, with
  mergeable storage; strings PR-A, not yet open).

Queued items this design absorbs (not to be done separately):
const-members, volatile-members-latent, struct-inherited-volatility,
init-inherited-vol, atomic-aggregates (with `AggsLaidOut` checking the
non-atomic type), cas-padding, per-bit determinacy, m10-memory-location
(as a type-derived attribute). Pointer subobject provenance (decision 52)
is a later task that builds on this one (the stacked design PR).

## 1. The principle

The C semantics is **exactly as defined as C17, within an explicit
profile**. Everything C17 leaves undefined or unspecified is either:
- undefined or unspecified in the semantics too; or
- fixed by the **profile**, a named record whose fields are the choices
  GCC makes selectable by flags (strict aliasing, FP contraction, loop
  termination, signed overflow, `restrict`); or
- fixed by the semantics in the more defined direction, **with the
  optimisation it forbids written next to it** (section 2), so that the
  cost is visible and the choice can be revisited.

The representation (typed blocks, tagged bytes, per-byte effective
types) is chosen so that every such choice can later be made exactly as
C17 makes it without another change to `Block` or `AByte`. This task
enforces none of the new rules (strict aliasing, `restrict`, FP
contraction, 6.8.5p6): each is a later PR that adds a second constructor
to a profile field and the rules that read it.

## 2. Part 1: the convention for "more defined than C17"

Every entry of `docs/C-SEMANTICS.md` that defines what C17 leaves
undefined, or fixes what it leaves unspecified (outside GCC's documented
implementation-defined choices, docs/PROFILE.md), ends with one sentence
of this form:

> *More defined than C17 (clause): forbids* <the optimisation>.

or, where no optimisation is affected,

> *More defined than C17 (clause): forbids no optimisation* (<why>).

The convention is stated once in a new subsection *Conventions* near the
top of `docs/C-SEMANTICS.md`, next to the existing paragraph on
implementation-defined choices, with the reverse marker for completeness:
an entry that is **less** defined than C17 (spurious undefined behaviour)
stays under *Restrictions* or *Known imprecisions*, as today, and says
"less defined than C17". A part of an inventoried entry in that
direction (undefined where C17 is defined, or an outcome C17 excludes)
is not only annotated (decision 72): it names the tested intake refusal
that keeps such programs out, or a blocking follow-up refusal PR
("*Less defined than C17 (clause): kept out by*" or "*: blocking*"),
and *The profile and its costs* lists these in their own table. A new section *The profile and its costs* lists
every "more defined" entry in one table (choice, clause, forbidden
optimisation, profile field if any, link to the entry), so a reader sees
the whole cost of the current semantics in one place.

Today's text has 46 occurrences of "more defined" or "safe direction",
for about 43 distinct entries; some entries say "model choice" without
either phrase, and PR 1 finds those too (by clause: every citation of
6.2.6.1p6, 6.3.2.1p2, 6.4.5p7, 6.5p7, 6.5.6p8, 6.7.9p10, 6.8.5p6 and
J.2 is checked). Representative rows:

| Choice now | C17 | Forbids |
|---|---|---|
| effective types not enforced | 6.5p7 | type-based alias analysis (GCC's `-fstrict-aliasing`, on at `-O2`) |
| `restrict` ignored | 6.7.3.1 | restrict-based alias analysis (vectorising a copy loop, or hoisting a load past a store, where `restrict` would supply the disjointness proof) |
| no FP contraction | 6.5p8 | contraction that changes the separately rounded result, such as an FMA over an inexact product (GCC's default for GNU C is `-ffp-contract=fast`); a fused instruction proven to give that result stays allowed |
| side-effect-free infinite loops kept | 6.8.5p6 | deleting such loops; hoisting that assumes termination |
| uninitialised register-class read not undefined | 6.3.2.1p2 | deleting the path that makes such a read, even when the value read is discarded or only copied (an SSA `undef` value stays allowed) |
| padding and union tails zeroed at static and aggregate initialisation | 6.7.9p10, 6.2.6.1p6 | eliminating the zeroing stores; cheaper aggregate initialisation |
| padding kept by a member store | 6.2.6.1p6–p7 | a store wider than the member that changes the padding (or a union's other bytes) next to it, when a character read can observe them |
| bounds are the whole object | 6.5.6p8, J.2 | field-sensitive alias analysis; `__builtin_object_size(p, 1)` (decision 52) |
| string literals distinct | 6.4.5p7 | merging literals (decision 49:d) |
| the evaluation orders #229 leaves fixed (volatile, bit-field and aggregate stores, a compound literal's pending stores, late compound reads, stores through unresolved pointers; ordinary scalar stores and eligible compound reads are free, `Red.defer`, `Red.compoundRead`) | 6.5p2, 6.5.16p3, 6.5.2.4p2 | the schedules listed under C-SEMANTICS *Deferred stores and early reads* and *Known imprecisions* |
| a bit-field's indeterminate bits made determinate | 6.2.4p6, 6.7.9p10 | treating a later use of the field as a use of an indeterminate value (the stacked design PR removes it) |

PR 1 is documentation only: it applies the convention to every entry and
adds the table. Later PRs of this task update the rows they change.

## 3. Part 2: the profile

### 3.1 The record

A new module `VerifiedCCSpec/C/Profile.lean` (no imports beyond Lean
core):

```lean
/-- Effective types (C17 6.5p6–p7). -/
inductive Aliasing where
  /-- Not enforced: an object may be accessed through an lvalue of any
  type (`-fno-strict-aliasing`). -/
  | unchecked
  deriving DecidableEq, Repr, Inhabited

/-- `restrict` (6.7.3.1). -/
inductive Restrict where
  /-- Ignored: a `restrict`-qualified pointer is an ordinary pointer. -/
  | ignored
  deriving DecidableEq, Repr, Inhabited

/-- Contraction of floating expressions (6.5p8, 7.12.2). -/
inductive FpContract where
  /-- None: every operation rounds (`-ffp-contract=off`). -/
  | off
  deriving DecidableEq, Repr, Inhabited

/-- Iteration statements that do not terminate (6.8.5p6). -/
inductive LoopProgress where
  /-- Kept: a side-effect-free loop that does not terminate diverges. -/
  | preserved
  deriving DecidableEq, Repr, Inhabited

/-- Signed integer overflow (6.5p5). -/
inductive SignedOverflow where
  /-- Undefined (GCC's default, `-fno-wrapv`). -/
  | undefined
  deriving DecidableEq, Repr, Inhabited

/-- The profile of a translation unit: the choices C17 leaves to the
implementation that GCC makes selectable by flags. -/
structure Profile where
  aliasing : Aliasing
  restrict : Restrict
  fpContract : FpContract
  loops : LoopProgress
  overflow : SignedOverflow
  deriving DecidableEq, Repr, Inhabited

/-- Today's only profile. -/
def Profile.base : Profile := ⟨.unchecked, .ignored, .off, .preserved, .undefined⟩
```

The field inductives derive `DecidableEq`, `Repr` and `Inhabited`, so
`Profile` can derive them, and `Compile.Opts`, which derives `Repr` and
`Inhabited`, keeps both with a `profile` field that has no default.

Each field has one constructor: the profile supports exactly today's
choices, and an unsupported choice cannot even be written. Each
inductive's doc comment names the constructors planned for it
(`Aliasing.effective`: 6.5p7 enforced; `Restrict.enforced`: 6.7.3.1p4;
`FpContract.within`: contraction inside one expression, 6.5p8;
`LoopProgress.assumed`: 6.8.5p6; `SignedOverflow.wraps`: `-fwrapv`).
Adding one is a later PR: the new constructor, the rules that read the
field, and the driver flag that selects it.

Decision 70 (option b, subject to a pending check) will add a field
`std` (`C99 | C11/17`, C23 later), read by a few rules (`INT_MIN %
-1`, undefined in both editions, and the C11-only 6.3.2.1p2 and
6.8.5p6) and
indexing the choice oracle's `Allowed`; nothing in this design assumes
a single edition, and "C17" here is that field's `C11/17` value.

### 3.2 Where it lives in the semantics

The profile is per unit (GCC's flags are per translation unit, and a
link may mix units compiled with different flags):

```lean
structure Linked where
  target : Target
  units : List Program
  /-- The profile of each unit, by its index in `units`. -/
  profile : Nat → Profile
```

A function rather than a list beside `units` needs no new conjunct of
`Linked.WF` (a list would need its length to agree with `units`', and
every proof of `WF`, the driver's link check among them, to show it),
and `Linked.link` composes it by shifting the second program's indices
by the first's length. `Correctness.lean` builds it from the `Opts` of
each unit (`srcOf`: `fun u => (units[u]?.map (·.1.profile)).getD
Profile.base`). No rule reads it yet: with one value per field there is
nothing to decide. The rules that will read it get the current unit from
the context (`Ctx.act.unit`), as they get its composite table now,
except where C17 ties the choice to a declaration rather than to the
code running (a `restrict` association: its rule is in the stacked
design PR, #280). The
semantics stays one relation, parameterised by the program, so no
`Red`/`Step` signature changes, and every existing `L.units[u]?` use
stays as it is.

### 3.3 Options, driver and the statement

`Compile.Opts` gets a field `profile : C.Profile` (no default;
`VerifiedCCSpec/Compile/Error.lean` imports `C.Profile`). The driver sets
it from the flags it records (`Driver/Flags.lean`, `Codegen`): each flag
of the five families is classified by the profile it selects.

| Flags | Field | Selects | Verdict |
|---|---|---|---|
| `-fno-strict-aliasing` | `aliasing` | `unchecked` | accepted (as now) |
| `-fstrict-aliasing`, `-O2` and above | `aliasing` | `unchecked`, which refines the requested profile (it defines more programs) | accepted (as now) |
| `-ffp-contract=off`, `-ffp-contract=on` | `fpContract` | `off` (for `on`, a refinement: it allows fewer results) | accepted (as now) |
| `-ffp-contract=fast` | `fpContract` | `off`: requested contraction, compiled under the stricter `off`, sound by refinement | accepted (newly; Q5) |
| `-fno-wrapv`, `-fstrict-overflow`, `-fno-trapv` | `overflow` | `undefined` | accepted (as now) |
| `-fwrapv` | `overflow` | unsupported (`wraps`: signed `+`, `-`, `*`) | rejected (as now), the reason naming the missing `wraps` |
| `-ftrapv` | `overflow` | unsupported (a trap on overflow of signed `+`, `-`, `*` is no planned value) | rejected (as now), the reason saying so |
| `-fwrapv-pointer` | none (pointer arithmetic is no field of the profile) | unsupported | rejected (as now), the reason saying no field covers it |
| `-fno-strict-overflow` | both of the above | unsupported | rejected (as now) |
| `-fno-wrapv-pointer` | none | C17's own choice | accepted as a default (as now), selecting no field |
| `-fno-finite-loops` | `loops` | `preserved`, the flag's own choice | accepted (newly) |
| `-ffinite-loops` | `loops` | `preserved`: requested GCC's assumption that every loop with an exit takes it (broader than 6.8.5p6: also for a constant controlling expression), compiled under the stricter `preserved`, sound by refinement; the planned `assumed` is 6.8.5p6 only and does not implement the flag | accepted (newly; Q5) |

So three verdicts change, all to accepted: `-fno-finite-loops` (which
selects `preserved` itself, and which the driver did not know), and, by
Q5, `-ffp-contract=fast` and `-ffinite-loops`, since the supported
profile is more defined than what they ask for, so the output is one of
the behaviours the requested semantics allows. Both ask for more than the
planned values give: `fast` contracts across statements, beyond
`within` (6.5p8), and GCC's `-ffinite-loops` assumes that a loop with an
exit takes it whatever its controlling expression, beyond 6.8.5p6's
`assumed`; neither is sound to select later as those values. The rejection messages
for `-fwrapv` and its kin name the missing constructor, `-ftrapv`'s says
that no value traps, and `docs/DRIVER.md` gets the table. The tests
follow: `tests/lean/DriverPlanTests.lean` replaces its `-ffp-contract=fast`
rejection with a check of the profile each of these flags selects, and
`tests/driver/flags.sh` moves `-ffp-contract=fast` from the rejected
flags to the accepted ones, with both loop flags, `-fstrict-aliasing`
and `-ffp-contract=on`.

**The statement change** (Correctness.lean, waits for Kim):

```diff
 merely under its name. The main theorems are about the x86-64
-instance, `Target.x86_64_linux` (docs/TRUST.md, *Target genericity*). -/
+instance, `Target.x86_64_linux` (docs/TRUST.md, *Target genericity*).
+Each unit is under the semantic profile its options select
+(`Opts.profile`, a `C.Profile`; a unit index past the list has none,
+and is given `C.Profile.base`). -/
 def srcOf (T : Target) (units : List (Opts × Ast.Program)) : C.Linked :=
-  { target := T, units := units.map (·.2) }
+  { target := T, units := units.map (·.2),
+    profile := fun u => (units[u]?.map (·.1.profile)).getD C.Profile.base }
```

Nothing else in Correctness.lean changes. PR 2 (#232, merged as
69306c5b6) has exactly this on top of #223's target parameter: the
`profile :=` field Kim approved (decision 58:a) and the docstring
sentence carrying the approved docstring's content (coordinator ruling
(a) on the merge with #223). `WF` is unchanged. The statement-deps
goldens change (new constants `C.Profile`, the five inductives,
`Profile.base`, `Opts.profile`, `Linked.profile`). The proofs that state
facts of `Proof.Lower.srcL ps` (`fun _ => Profile.base`) and use them at
`srcOf units` (`Main/Compose.lean`'s `chain_form`) rely on the two being
definitionally equal: they are while every field has one value (each
field type has one constructor and no arguments, so any two values are
definitionally equal by structure eta). The PR that adds a second value
must make `srcL` take the profile (as `strs_nil_of_lower`, `lower_syms`,
`resolve_refOf`, `ofAbiRet_lc` and `ofAbiRet_c` already do in #232).

## 4. Migration order and PRs

Each PR is "TRUSTED", semantics first where it adds rules (the intake
keeps refusing what is not yet compiled), with its own Codex rounds,
mutants for the rules it adds or changes, and the full gate once on its
final head. The design of PRs 3 to 5b, with what each breaks, is in the
stacked design PR, #280.

| PR | Content | Waits for |
|---|---|---|
| 1 | the convention, applied to every entry; *The profile and its costs* tables (this PR) | approval |
| 2 | `C.Profile`, `Linked.profile : Nat → Profile`, `Opts.profile`, the driver's classification, the `srcOf` change (landed as #232) | approval; Kim, for the statement |
| 3 | typed blocks | the stacked design PR; #162 |
| 4 | abstract bytes (`AByte`) | PR 3 |
| 5 | atomic aggregates in the semantics; the intake still refuses them | PR 4; #165 |
| 5b | admitting the supported atomic aggregates, with libatomic's entry in docs/TRUST.md | PR 5; a lean-c-frontend change |

### Open

**Blocking refusal follow-ups** (decision 72: a part of an inventory
entry less defined than C17 with no tested intake refusal):
- a driver test that `lean-cc` refuses `__atomic_is_lock_free` in
  source before elaboration (`frontendProfile` without atomics), for
  c17-69's folded lock-free query; blocking, in the decision-72 audit
  PR (to be opened).
- planned (milestone 10, #149): the profile's other stated restrictions
  (a non-self `thrd_join` of a thread another join is waiting on, a use of a pointer to an automatic object
  that a thread-ending call, `thrd_exit` or a foreign one, retired
  early); blocking, on the
  follow-ups that CONCURRENCY.md 12 lists for them.

- planned (milestone 10, #149): a call on a mutex or condition variable
  whose bytes the program overwrote while live is `wrong`, as is a
  pending call's later phase on it (C17 does not
  say whether the overwritten object still represents one, 7.1.4p1),
  as is a call on a byte copy of one before an initialisation (7.26.1p4);
  blocking, on #414, which relaxes it only if a real program needs it.
- planned (milestone 10, #149): a stream call's accesses to caller
  objects are not ordered by the stream's lock, though the pinned glibc
  makes some of them under it (7.21.2p7–8; CONCURRENCY.md 2.6);
  blocking, on #420.
- planned (milestone 10, #149): the stream reads and writes the pinned
  glibc completes without the stream lock (a zero-size `fread` or
  `fwrite`, `fgets` or `fgetws` with `n` of 1, `ungetc(EOF, s)`,
  `perror` on its temporary-stream path) give no 7.21.2p8 edge
  (CONCURRENCY.md 2.2); blocking, on #422.
- planned (milestone 10, #149): `ungetwc(WEOF, s)` wide-orients an
  unoriented stream, following the pinned glibc, where C17 leaves it
  unchanged (7.29.3.10p4; CONCURRENCY.md 2.6); blocking, on #423.

**Open for the inventory** (docs/C-SEMANTICS.md's annotations and
cost table): complete the inventory with a mechanical check where
possible. Review cannot make it complete; cases found later where the
semantics is more defined than C17 are added in batches, without a
review cycle of their own (coordinator, 2026-12-17).

## 5. Questions for the coordinator

Rulings (coordinator, 2026-12-17): Q4 per unit; Q5 (b), accept both
flags as refinements (section 3.3). The questions on typed blocks,
mergeable storage, effective-type tags and libatomic (Q1, Q2, Q3, Q6)
and their rulings are in the stacked design PR. The questions as asked:

- **Q4. Profile granularity.** Per unit (recommended, as GCC's flags are)
  or one per link.
- **Q5. Flags that a supported profile refines.** `-ffp-contract=fast` and
  `-ffinite-loops` request less defined semantics than the one lean-cc
  implements, so accepting them would be sound. (a) Keep today's
  verdicts (recommended for this task: no driver behaviour changes);
  (b) accept them as refinements in PR 2.
