# As defined as C17, within an explicit profile: design

Status: **design note** for decision 51:a (2026-12-17). It adds no Lean
code; PR 1 (#228) and PR 2 (#232), the convention and the profile record,
have landed, and the representation changes below (PRs 3 to 5b) have no
code yet. It fixes the representation of a C17 profile, of typed blocks
and of abstract bytes, the order of the migration, which proofs it breaks
and by how much, and how the work is split into PRs. Shared definitions
(`Mem`, `Block`, `AByte`, `Linked`, `Opts`) are restructured only after
this note is approved.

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
- #162 (a non-volatile access to a volatile byte is undefined), merged
  into main as e42e9e881: its volatile ranges, its documented
  stricter-than-C cases (unreachable through the intake) and c17-124
  are main's baseline for PR 3 and PR 4, and PR 3 replaces the ranges
  as section 4.4 says;
- main's baseline from the PRs that touch the same definitions, all
  merged: #165 (atomics), #217 (bit-level footprints), #222 (`const` and
  `restrict` in the intake), #212 (initialiser store order) and #229
  (evaluation orders: deferred stores, `PendStore`); and the work still
  open: #149 (the concurrency note) and decision 49:d (one list of static
  objects, with mergeable storage; strings PR-A, not yet open).

Queued items this design absorbs (not to be done separately):
const-members, volatile-members-latent, struct-inherited-volatility,
init-inherited-vol, atomic-aggregates (with `AggsLaidOut` checking the
non-atomic type), cas-padding, per-bit determinacy, m10-memory-location
(as a type-derived attribute). Pointer subobject provenance (decision 52)
is a later task that builds on this one (section 8).

## 1. The principle

The C semantics is **exactly as defined as C17, within an explicit
profile**. An execution C17 defines stays defined, with one of the
outcomes C17 allows where it leaves the result unspecified (a character
read of unspecified padding gives some byte, never `wrong`). Everything
C17 leaves undefined, and every choice among unspecified outcomes, is
either:
- undefined in the semantics too, or left open among C17's outcomes; or
- fixed by the **profile**, a named record whose fields are the choices
  GCC makes selectable by flags (strict aliasing, FP contraction, loop
  termination, signed overflow) and `restrict`, which GCC always
  exploits and which 6.7.3.1p6 lets a translator ignore (no flag
  selects it); or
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
| the loops 6.8.5p6 lets an implementation assume terminate are kept (a controlling expression that is not a constant expression, and no I/O, volatile access, synchronisation or atomic operation in the body) | 6.8.5p6 | deleting such loops; hoisting that assumes termination (`while (1) {}` and a loop on a volatile flag are outside p6, so keeping them costs nothing) |
| uninitialised register-class read not undefined | 6.3.2.1p2 | deleting the path that makes such a read, even when the value read is discarded or only copied (an SSA `undef` value stays allowed) |
| padding and union tails zeroed at static and aggregate initialisation | 6.7.9p10, 6.2.6.1p6 | eliminating the zeroing stores; cheaper aggregate initialisation |
| padding kept by a member store | 6.2.6.1p6–p7 | a store wider than the member that changes the padding (or a union's other bytes) next to it, when a character read can observe them |
| bounds are the whole object | 6.5.6p8, J.2 | assuming that an access through `s.a + i` stays inside `s.a`: field-sensitive alias analysis, or taking `__builtin_object_size(p, 1)` as an access bound (answering the builtin stays allowed; decision 52) |
| string literals distinct | 6.4.5p7 | merging literals (decision 49:d) |
| the evaluation orders #229 leaves fixed (volatile, bit-field and aggregate stores, a compound literal's pending stores, late compound reads, stores through unresolved pointers; ordinary scalar stores and eligible compound reads are free, `Red.defer`, `Red.compoundRead`) | 6.5p2, 6.5.16p3, 6.5.2.4p2 | the schedules listed under C-SEMANTICS *Deferred stores and early reads* and *Known imprecisions* |
| a bit-field's indeterminate bits made determinate | 6.2.4p6, 6.7.9p10 | treating a later use of the field as a use of an indeterminate value (kept through PR 4, section 6; a later PR retires it, section 9) |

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
field, and the driver flag that selects it, for the fields GCC selects
by flags; `Restrict.enforced` has no GCC flag, and its PR settles how
it is selected (it is the profile matching GCC's use of `restrict`,
while `ignored` stays allowed by 6.7.3.1p6).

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
code running: a `restrict` association lasts for the execution of the
pointer's associated block (6.7.3.1p2, p4), calls into other units
included, so `Restrict.enforced` is read from the declaring unit's
profile and recorded with the association, not from the callee's.
An object the environment defines in a closed execution (`extern int
*restrict p;` with no unit's definition: `InitBlock.objEnv` asks
`L.objDefs p = []`) has a known block, `main`'s, but no defining unit
to select the profile: its association is not enforced, whatever the
declaring units' profiles, as for the environment's objects in an open
execution, and that is more defined than C17, named under the
convention, until the environment's objects carry a profile. An
object a unit defines has one profile whatever its declarations: when a
file-scope `int *restrict p` is defined in one unit and declared
`extern` in others with other profiles (`Linked.objDecls` keeps them
all), the profile is that of the unit holding its definition (the
declaration that allocates it), independent of link order, and every
access through `p` or by name, in whichever unit, is checked under
that one profile, against the association of each execution of the
associated block that is active (one per execution, below). The
declaration and the associated block are two facts: the declaring unit
selects the profile, and the associated block sets the obligation's
lifetime. Obligations are keyed by the restricted object and the
execution of its associated block, not by the object alone: for a
block-scope `static int *restrict p` in `void f(int n) { static int
*restrict p = &g; if (n) { *p = 1; f(0); } else g = 2; }`, the outer
call's association is still active during the inner call, whose `g =
2` violates it (6.7.3.1p2, p4, p5), while the inner call's own
execution has its own. The same holds of a file-scope `int *restrict
p`, whose associated block is `main`'s: a recursive call of `main` is a
second execution of that block, with its own association, while the
outer execution's stays active. The declaration is the one that provides a means of
designating the restricted pointer (6.7.3.1p1, p2, p12), the object's,
not the member's: for a file-scope `struct S { int *restrict p; };`
and a local `struct S s = {x};`, `s.p`'s association belongs to `s`'s
block, so `*s.p = 1; *x = 2;` there is checked. For a block-scope
declaration without `extern`, or a parameter, it is the block that
declares the object (or the function body); for a file-scope `int *restrict p`, and for a block-scope
`extern int *restrict p;` (which 6.7.3.1p2 excludes from the block
rule), it is the block of `main`, whichever unit declares `p` and
whichever defines `main`. The association lasts as long as the
automatic objects of that block (6.7.3.1p5), so it ends when `main`
returns: the `atexit` callbacks that `Closed.lean`'s `mainRet` runs
after the return are outside it (5.1.2.2.3 and its footnote tell
returning from `main` apart from calling `exit` in it), and a callback
modifying a global both through a file-scope `restrict` pointer and by
its name is not undefined on that ground. A call of `exit` inside
`main` leaves `main`'s block active, so the association covers the
exit processing that call starts. That needs `main`'s activation to be
known. In an open execution it is not: `C.openInit` starts with the
environment in control, `main` (if any) is the host's, and
`Step.callIn` records no foreign caller's activation, so the same
callback can run inside a foreign `main` or in an `atexit` handler
after it returns. There, the file-scope and block-scope `extern`
associations are not enforced (`Restrict.enforced` read as off for
them, whatever the profile), and the open semantics is more defined
than C17 for them, named under the convention, until the environment's
`main` lifetime is part of the open state; block-scope and parameter
associations, whose blocks the semantics runs, are enforced as in a
closed execution. An active association does not see what a foreign
callee does: `EnvOp.read` and `EnvOp.write` record an address and
bytes, not the pointer an access is based on, so in `f(int *restrict
p)` calling `foreign(p)`, a foreign read through the argument and one
through the name of the same object look alike. The environment's
accesses are therefore never a `restrict` violation (each is taken as
based on whichever restrict pointer it could be); only the accesses the
semantics makes itself are checked, and of those only the ones whose
based-on relation the semantics knows. An environment write still
counts as a modification of the object for the obligation (6.7.3.1p4:
modified "by any means"): `EnvOp.write` marks the bytes it writes
modified within every active association, so in `f(int *restrict p)`
reading `*p`, then calling a foreign function that writes through `p`,
then reading the same global through its name, with `p` pointing to
that global, the two compiled reads conflict as C17 says; only the
foreign access's own based-on check is skipped. A pointer that reaches compiled
code from the environment (a callback's arguments, rebuilt from ABI
addresses by `Step.callIn`'s `OfAbiList`, a foreign call's result, or
bytes the environment wrote) has an unknown relation: `foreign(p)`
may forward `p` to a compiled callback, whose read of `*q` is then
based on `p`, and the address alone cannot tell forwarding from an
independent route. The same holds for a pointer formed from an
integer (`Conv.intToPtr`), or decoded from integer bytes
(`Mem.Decode.ptrInts`, as after an `unsigned char` loop copies the
representation of an `int *restrict p` into `int *q`: `Mem.Decode.int`
exposes and reads the fragments as integers, and `q`, still based on
`p` by 6.7.3.1p3, is decoded from them, so `*p = 1; *q = 2;` is no
violation): the integer may have crossed the boundary
(`OfAbi.int`: `(int *)foreign_bits(p)` where the foreign function
returns `p`'s address as a `uintptr_t`, which is based on `p`,
6.7.3.1p3) or been computed in compiled code, and an integer carries
no based-on information, so such a pointer has an unknown relation to
every association active when it is formed. Accesses through such a pointer are taken as based
on whichever restrict pointer they could be, so they are no violation
either. The uncertainty is per association: it covers only associations
active when the pointer arrived, whose relation the boundary hides.
It never covers the restricted pointer object itself: an access through
an lvalue formed from a load of `P` (`*P`, `P[i]`, `P->m`) is based on
`P` whatever bytes `P` holds (6.7.3.1p3), so when a foreign helper
writes `&g` into a restricted parameter `p` through `&p`, the compiled
`*p = 1; return g;` sets up `p`'s obligation and is a violation, though
the value's origin is unknown. A pointer value loaded through such an
lvalue is not thereby based on `P`: for `int **restrict p`, `p` and
`p + 1` are based on `p`, but `*p` and `p[1]` are not (6.7.3.1p3 and
its footnote: "based on" follows `P`'s own value, not that of an object
referenced through it), so the load of `*p` is an access based on `p`
to the pointer object `*p`, while `int *q = *p; *q = 1; return g;` with
`*p == &g` sets up no obligation for `p` over `g`; dependencies are not
propagated through the loaded value, and the enforcing PR tests this
case beside the direct one. An
association compiled code makes afterwards from such a pointer keeps
its known dependencies, so in a callback `cb(int *restrict q)` called
with `&g`, `*q = 1; g = 2;` accesses `g` through `q` and independently
by name, and that is a violation as in a closed execution (6.7.3.1p4):
the access by name is not based on `q`, and the access through `q` is.
Taking an unknown access (the environment's, or one through such a
pointer) as based on whichever restrict pointer it could be only keeps
it from being a violation itself and from conflicting with an
obligation a known access set up; it never sets one up. An obligation
for `P` (an object accessed through an lvalue based on `P` and modified)
needs a known access based on `P`; an unknown write still counts as the
modification. The object `X` is the one the access through `P`
designates, and an obligation is recorded over its value bits (a
bit-field's own bits, as `bfTouch` has them, the value bits of `X`'s
scalar leaves for any other access, which leave out a leaf's own
padding as `PadAt.flt` and `PadAt.cplx` give it, so byte 10 of a
`long double` member is not among them; padding is no part of the value, 6.2.6.1p6,
so a write that touches only `X`'s padding does not modify `X`: after
`struct S tmp = *p` with `p` pointing to `struct S { unsigned char c;
int n; } g`, `((unsigned char *)&g)[1] = 42` writes padding byte 1 and
is no violation, while a character write to a byte of `g.n` is one): an access by the semantics in the same block execution,
earlier or later, whose bits overlap them accesses `X` too, whatever
its lvalue type, character lvalues and the builtin `memcpy`'s reads and
writes included (6.5p7 lets them access `X`). The check runs over the
execution's recorded accesses when the obligation becomes known, so
`int old = g; *p = 1; return old;` called with `&g` is a violation
through the earlier read, and with `p == &g`, `*p = 1; return
*(unsigned char *)&g;` is one through the later read. An access to a
sibling member whose bits are disjoint from `X`'s accesses another
object and is no alias of it: `p->a = 1; g.b = 1;` for adjacent
one-bit fields of one byte, with `p == &g`, touches two objects, not
one. So when `f(int *restrict p)` is called with `&g`, never
uses `p`, and foreign code independently obtains `&g` and passes it to
a callback that writes through it before `f` writes `g` by name, there
is no obligation for `p` and no violation, as in C17. The association
also records, from `P`'s declaration, whether the type `P` points to is
`const`-qualified: when it is, an object accessed through an lvalue
based on `P` and modified in the block, by any means, is undefined
(6.7.3.1p4), so `const int *restrict p = &g; *(int *)p = 1; return
*p;` for a non-`const` `int g` is undefined though every access is
based on `p`. Two more parts of 6.7.3.1p4 are checked. Once a known access based on
`P` has set up the obligation for `X`, every access that modifies `X`,
by any means (an environment write included, whose own provenance is
still not checked), also counts as modifying `P` itself, so the
bookkeeping marks `P`'s own object modified for every association that
covers it (a compiled read of `*q` followed by a foreign write to `g`
modifies `q` too). The obligation can be set up after the write (6.7.3.1p4
holds over the whole block execution), so each modification is recorded
with the associations active when it happened, and the inferred
modification of `P` is checked against those, not only the ones active
when the obligation is discovered: with an outer `int *restrict q = &g`
and an inner block running `int *restrict *restrict p = &q; int *old =
*p; foreign(q);`, where `foreign` writes `g` through its argument, a
read of `*q` after the inner block exits completes `q`'s obligation,
and the write, made inside `p`'s block execution, then counts as a
modification of `q` there, where `q` was read through `*p` and by name,
a violation of `p`'s association: with `int *restrict q = &g; int *restrict
*restrict p = &q;`, a read of `*p` followed by `*q = 1` violates `p`'s
association, since the write to `g` modifies `q` and `*q` reads `q`
by name, not through `p`. And each association records the block
execution it belongs to, and the transfer condition is part of the
obligation: when `P` is assigned a value known to be based on another
restrict pointer `P2`, and `P` is used, anywhere in that execution of
its block, before the assignment or after it, to access an object that
is modified during the execution (the obligation above; `*q = 1; q =
p;` triggers it through the earlier write to `*q`, though `q` is not
used afterwards), so the check is made against the whole block
execution, at whichever event completes the condition: the assignment,
a later access through `P`, or a later modification of the accessed
object by any means (in `q = p; int old = *q; foreign(q);` a foreign
write through the argument completes it, though it is no known
based-on access, since section 3.2 counts it as a modification),
the behaviour is undefined unless `P2`'s block began before `P`'s (an
outer-to-inner transfer) or ended before the assignment. So in the
body of `f(int *restrict p)`, `int *restrict q; q = p; *q = 1;` is
undefined (both belong to one execution of `f`'s block, as in p11's
example, and `*q = 1` modifies the object it accesses), `int *restrict
q; q = p; return *q;` is defined when nothing modifies `*p` during the
call, and `{ int *restrict q = p; *q = 1; }` in a nested block is
defined. A value of
unknown relation (above) is no such transfer. The unknown accesses
above are more defined than C17,
named under the convention, until the boundary carries based-on
information. The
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
| `-fstrict-aliasing`, and `-O2`, `-O3` and `-Os`, which enable it | `aliasing` | `unchecked`, which refines the requested profile (it defines more programs) | accepted (as now) |
| `-ffp-contract=off`, `-ffp-contract=on` | `fpContract` | `off` (GCC 11 to 13, the baseline's 11.5 among them, treat `on` as `off`; from GCC 14 `on` contracts within an expression, and `off` is a refinement of it: it allows fewer results) | accepted (as now) |
| `-ffp-contract=fast` | `fpContract` | `off`: requested contraction, compiled under the stricter `off`, sound by refinement | accepted (newly; Q5) |
| `-fno-wrapv`, `-fstrict-overflow`, `-fno-trapv` | `overflow` | `undefined`, for today's flag sets, in which `-fwrapv` is rejected (`-fno-trapv` only turns trapping off: once `wraps` exists, `-fwrapv -fno-trapv` selects `wraps`, as in GCC) | accepted (as now) |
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

## 4. Part 3: typed blocks

### 4.1 Layering

The attributes are needed by `Mem.Store` (writability), so the layout
functions must sit below `Mem.lean`. Today `objSize` and its helpers live
in `Value.lean`, `fltFmt` in `Float.lean`, `cplxFmt` in `Complex.lean`
(which `scalarSize` and `scalarAlign` call for complex types since #167)
and `FFmt` in `Mem.lean`, and `Value`, `Float` and `Complex` import `Mem`. A new module
`VerifiedCCSpec/C/Layout.lean` (imports `CFrontend.Ast.Program` only)
takes, unrenamed: `atomicScalarOk` (which `scalarSize` and
`scalarAlign` call), `FFmt`, `FFmt.bytes`, `fltFmt`, `cplxFmt`, `scalarSize`,
`scalarAlign`, `compSize`, `compAlign`, `memberOf`, `objSize`, `objAlign`,
`layoutSize`, `memberCovers`, `fmtBytes`, `PadAt`, `LaidOut`; and the new
definitions below. `Mem.lean` imports it. Names and namespaces do not
change, so proofs see the same constants (only import lines move); the
statement-deps goldens record each constant's module, so their lines
for the moved constants (`objSize`, `FFmt`, `LaidOut`, `PadAt` and the
rest) change, a golden update with no change to the theorems' text.
The moved helpers keep their behaviour: `layoutSize` and
`memberCovers` still give no size for `.enum`, so `PadAt` and today's
callers are unchanged, and the typed attributes size an enumerated
member through an enum-aware layout that reads `ObjType.enums` (the
compatible integer type, 6.7.2.2p4), a new definition of `Layout.lean`. `Subobject.lean` keeps its computable `subobject` and
`bfSubobject` for the initialisation steps; an untrusted lemma ties them
to the relation `Sub` below.

### 4.2 The declared type

```lean
/-- The declared type of an object (C17 6.5p6), with the tables that
interpret it: the unit's composite and enum tables, and the unit they
are from (`Linked.CompatBy` tells two same-tag, same-layout entries of
one unit from matching entries of two units, which equal tables cannot
recover). -/
structure ObjType where
  target : Target
  unit : Nat
  comps : Array Composite
  enums : Array EnumInfo
  type : QualType
```

Carrying the tables makes every attribute a function of the block alone
(no `Linked`, no unit index at `Mem.Store`), and the enum table removes
#162's two enum cases (an enumerated member has a size).

`Block` changes:

```lean
inductive BlockKind where
  /-- An object. `writable` is `false` only for storage whose declared
  type is not available to the model (`ty = untyped` or `unknown`) and
  that is read-only all the same (`EnvStatic`'s read-only blocks, `ty =
  unknown`: a foreign `static const int` has a type the model does not
  know), and, until strings PR-A introduces `mergeable`, for a string
  literal's block (`StrBlock`, `ty = declared char[N]`), whose type is
  not `const` but which 6.4.5p7 keeps from being written: a `declared`
  block's `const` otherwise comes from its type (`ConstAt`). -/
  | object (writable : Bool)
  /-- Mergeable read-only storage (decision 49:d): a string literal
  (6.4.5p7) or a file-scope compound literal of `const` type (6.5.2.5p7),
  both initialised once, before the program starts. Writing
  it is undefined because of the kind. How such blocks are merged is
  strings PR-A's design (decision 49:d), not this note's: this note
  gives the storage kind only. What merging needs, found in this note's
  review: (1) one occurrence-to-block map, chosen at startup and kept in
  the state, read both by the startup image's relocations
  (`initItemBytes` through `Linked.resolve`, today pure, from
  `Linked.strBlock`'s occurrence index) and by `Red.stringLit`, so that
  two merged `"x"` are one block everywhere (`p == q`, `p - q == 0`);
  (2) for suffix merging, a byte-agreement exception in `Mem.Consistent`
  and `ValidAddr` for overlapping mergeable blocks, and a rule in
  `Mem.IntToPtr` for an address that several exposed literals cover (a
  start inside another block, not the one-past case of `IntToPtr.two`),
  with the arrays distinct (subtraction across them undefined, 6.4.5p7
  with 6.5.6p9). Its type stays as declared (`char[N]`, or the wide
  literal's element type). -/
  | mergeable
  | function (unit : Option Nat) (sym : String)

structure Block where
  ...                                       -- size, align, contents, alive, addr, exposed, born, died, shared
  kind : BlockKind                          -- default removed
  owner : Owner
  /-- The declared type: `declared O`; `untyped` for storage with no
  declared type, where 6.5p6's rules apply (allocated storage,
  `alloca`, the program's argument strings) and for a function; or
  `unknown` for the environment's private static storage, whose type
  exists but is not known, so a store sets no effective type there and
  accesses are not checked (section 4.5). -/
  ty : DeclTy                    -- `declared (O : ObjType) | untyped | unknown`
  /-- The effective type of each byte of storage with no declared type
  (6.5p6), as a type, an offset in it and the identity of the object
  occurrence the tag belongs to (a counter value), so a whole-object
  copy is told apart from halves of two objects of the same type copied
  through character views. A store setting an effective type takes a
  fresh occurrence. A copy re-bases it: a byte tagged `(T, i, o)` copied
  to offset `d` of block `b` gets the occurrence for the key `(o, k, b,
  d - i)`: the source occurrence, the source subobject the tag is
  re-based to (`k`, its member designation in `o`'s object, the path
  of members and indices, which tells apart union members `x` and `y`
  of one offset and type; the whole object when the tag is not
  re-based), the destination block's identity
  and where the copy's `T` starts in it, `d - i` as an integer (`Int`:
  a chunk copied below the start of its subobject's image has a negative
  start, so source bytes 4 and 5 copied to destination bytes 0 and 2
  give the two keys −4 and −3, not one; not an address, which a freed
  and reused block could share), fresh on that key's first use and the
  same for every later byte of it. So chunks of one subobject copied
  separately reunite, while the first half of `x` and the second half
  of `y` from one `struct O { struct I x, y; }` occurrence stay two. So a whole
  copy, by `memcpy` or byte by byte, is one occurrence; two copies of
  one `S` are two; and an object assembled from the first half of one
  copy and the second half of the other has two, so it takes the
  run-by-run check (Open for PR 5, the enforcing PR). Representation only: every
  allocation sets `fun _ => none`, and no rule sets or reads it until the
  PR that first enforces 6.5p7 (`Aliasing.effective`) makes the stores,
  `memcpy` and a compare-exchange's write-back maintain it (coordinator
  ruling on Q3: unread tracking would be trusted logic no mutant can
  kill). -/
  eff : Nat → Option (ObjType × Nat × Nat)
```

`Mem.alloc m size align ty kind owner` takes all of them, with no
defaults (the brief's rule for trusted structures; the existing defaults
of `kind` and `owner` go too, since `kind` changes shape). Allocation sets
`eff := fun _ => none`. #162's `Block.volatile : List (Nat × Nat)`
disappears (section 4.4).

Read-only-ness of literals and mergeability (decision 49:d) are not
functions of the type: two distinct `static const int` objects with equal
values must still compare unequal (6.5.9p6), and a string literal's type
is `char[N]` (6.4.5p6), which must stay faithful because types feed
effective types, `_Generic` and compatibility. They are properties of the
storage, so they are a `BlockKind` constructor, `mergeable` (coordinator
ruling on Q2; strings PR-A introduces it). A string literal's block and a
`const` compound literal's have that kind and their declared types,
for file-scope literals only: a block-scope literal is initialised again
each time its expression is evaluated (6.5.2.5p16, a backward `goto` or
a loop), so two that agreed when placed can come to differ, and an
overlap once observed would leave one address with two contents. Bytes
that agree for the whole shared lifetime are what overlap needs, and
only storage initialised once before the program starts has them. A
block-scope `const` compound literal is an `object true` block whose
bytes are read-only through `ConstAt`. (This narrows the Q2 ruling's
"const compound literals" to file scope, for this reason; coordinator
accepted, with a *Known imprecisions* entry.) The pinned frontend lowers
a file-scope compound literal to a synthetic static object, not a
`.compoundLit` node, so `Red.litStart*` never sees one; the
classification belongs to the startup site (`InitBlock.objUnit`), which
must tell such an object from a named `static const` one, whose address
must stay distinct. Until the frontend marks its synthetic objects (a
request to lean-c-frontend), they are `object true` blocks like named
ones: not mergeable, which is only more defined.
Per-byte writability is "the kind allows writes ∧ ¬`ConstAt`"
(section 4.3).

### 4.3 Subobjects and per-byte attributes

One relation describes where the subobjects of an object of type `O.type`
and `n` bytes are, with the qualifiers each inherits (6.5.2.3p3: a member
of a qualified structure or union has the qualified type; 6.7.3p9: the
qualifiers of an array type are its element type's):

```lean
/-- `Leaf O n j o t q`: byte `j` of an object of type `O.type` and size
`n` lies in its subobject of type `t` at offset `o`, whose qualifiers,
with those of every structure, union and array enclosing it, are `q`, and
that is a leaf: a scalar (or atomic) object, a named bit-field (the bytes
holding its bits, `memberCovers`), or the padding of the innermost
structure or union covering `j`, per bit (a bit no member covers, so a
byte partly occupied by bit-fields has a padding leaf, with the
enclosing qualifiers, for its other bits: in `struct S { unsigned a:1;
} s = {0};` bits 1 to 7 of byte 0 are padding of `S`, unqualified, so
`ConstAt` is false there and a character store to byte 0 is
writable). A byte of a
union has a leaf through each member covering it, and, for each bit
some member does not cover (attributes are tested per bit, `LeafBit`),
also one for the union's own representation (an `unsigned char` view
of the union, with the union's qualifiers), so a bit beyond a shorter
member keeps an unqualified candidate, while a bit every member covers
has only the members' leaves (in `union { const int a; }` the bytes of
`a` stay `const`; in `union { volatile unsigned a:2; unsigned b:1; }`
the second bit, which `b` leaves as padding, is not volatile, so a
`memcpy` of `u = { .b = 1 }` stays defined): for `union U { unsigned char c; volatile
unsigned char v[2]; } u = { .c = 1 };`, the byte beyond `c` has the
`v[1]` leaf and the representation leaf, so `VolatileAt` is false there
and a `memcpy` of `u` (6.2.6.1p7: that byte's value is unspecified)
stays defined. A union member's own leaves still decide an access that
designates it. The elements of an
array of unknown size (a flexible array member, `extern int a[];`) are
those that fit in `n`. A flexible array member's bytes inside the
structure's size (`struct S { _Alignas(8) int n; volatile unsigned char
data[]; }` has size 8, `data` at byte 4) are also padding of the
structure, as `PadAt.fam` reads them (6.7.2.1p18 ignores the member in
the whole-structure view), so they keep an unqualified padding leaf
beside the element leaves: `VolatileAt` is false there and a plain
`memcpy` of a declared `struct S` stays defined. That copy is a byte
copy (7.24.2.1), not the whole-structure view of 6.7.2.1p18, and its
bytes 4 to 7 are also `data[0]` to `data[3]`, which C17 makes volatile
objects read through a non-volatile lvalue (6.7.3p6): taking the
padding witness there is more defined than C17, named under the
convention with the other every-leaf cases (it forbids treating such a
copy as unreachable), until decision 52's designation tells the copy of
`s` from an access to its elements. An access that designates `data`
is decided by the element leaves: a store through a known designation
of an element (`*(unsigned char *)&s.data[0] = 1` for `const unsigned
char data[]`, with the cast keeping `Red.member`'s path; a plain
`s.data[0] = 1` already violates the constraint of 6.5.16p2) checks that
element's qualifiers, so it is undefined (6.7.3p6), and `WritableAt`'s every-leaf reading, with
the padding leaf making it writable, is the fallback for an access whose
designation is lost or that is of the whole structure. -/
inductive Leaf (O : ObjType) (n : Nat) : Nat → Nat → QualType → Quals → Prop
```

The attributes of a byte are what holds **of every leaf covering it**
(the same reading as `PadAt`, for the same reason: in a union, a byte of
a `const` member is also a byte of its other members). The leaves of a
union's members are alternatives, but bit-fields of one structure that
share a byte all exist at once, so the attributes are of bits: `Leaf`
gives, for a bit-field, the bits it holds, and an attribute holds of bit
`k` of byte `j` when it holds of every leaf covering that bit (the byte's
padding bits, and a byte of a non-bit-field leaf, are covered as a
whole). A write is then checked on the bits it writes: a character store
writes all eight, so in `struct { unsigned a:1; const unsigned b:1; }` it
writes `b`'s bit and is undefined (6.7.3p6), though `a` covers the byte
too; a bit-field store writes its own bits only. Volatility of an access
is judged the same way, on the bits it reads or writes:

```lean
-- `LeafBit O n j k o t q`: bit `k` of byte `j` lies in leaf `(o, t, q)` (from `Leaf`)
def ConstAt (O : ObjType) (n j k : Nat) : Prop := ∀ o t q, LeafBit O n j k o t q → q.const
def VolatileAt (O : ObjType) (n j k : Nat) : Prop := ∀ o t q, LeafBit O n j k o t q → q.volatile
def AtomicAt (O : ObjType) (n j : Nat) : Prop := ∀ o t q, Leaf O n j o t q → ∃ b s a, t.ty = .atomic b s a
/-- `[lo, hi)` is a memory location (3.14) of the object: the bytes of
a scalar leaf, of an atomic object (as a whole, aggregates included: a
model choice, 6.5.2.3p5 makes its members inaccessible), of a maximal
run of adjacent bit-fields of nonzero width of one structure, or of a
union's bit-field member of nonzero width on its own (`union { unsigned
b:1; } u`: `u.b` is a maximal sequence, 3.14; a union's overlapping
alternatives are never consecutive members of one run). A location is
its designation (the path of members and indices, as a tag's `k`) and
the bits it covers in each byte, not only its byte interval: in
`union { unsigned a:1; unsigned b:2; }` both bit-fields span `[0, 1)`
and are two locations. How accesses to overlapping alternatives
conflict (3.14, 5.1.2.4p4) is the concurrency milestone's (#149). -/
inductive MemLoc (O : ObjType) (n : Nat) : List Nat → Nat → Nat → (Nat → BitVec 8) → Prop
```

and the block-level forms, with the untyped case:

```lean
def Block.ConstAt (blk : Block) (j k : Nat) : Prop :=
  match blk.ty with | .declared O => C.ConstAt O blk.size j k | .untyped | .unknown => False
/-- The bits `mask j` of each byte `j` in `[off, off + n)` may be written
(`mask j = 255` for a byte store, the field's bits for a bit-field). -/
def Block.WritableAt (blk : Block) (off n : Nat) (mask : Nat → BitVec 8) : Prop :=
  blk.kind = .object true ∧ ∀ j k, off ≤ j → j < off + n → (mask j).getLsbD k → ¬ blk.ConstAt j k
-- likewise Block.VolatileAt, Block.AtomicAt, Block.MemLoc
```

These are `Prop`s defined by an inductive relation, so no fuel is needed
(#162's `volTable` iterates with fuel), and `Decidable` instances are not
part of the trusted text (tests prove membership with witnesses; the
compiler computes its own tables and proves them equal).

Why "every leaf": an access through an lvalue refers to one of the
subobjects at its address (6.5.2.3, 6.7.3p6). With pointers that carry
only a block and an offset, the semantics cannot always tell which; taking
the attribute that holds of every leaf makes it undefined only when
every reading makes it undefined (a rejection implies that every
designation rejects; the converse fails, as the example of witnesses
across layouts below shows). This is more defined than C17 in two
cases, both written down under the convention: an access through a
type-punned or character lvalue to a byte that only some leaves make
`const` or `volatile`: for `volatile`, when the designation is actually
lost (a pointer to `u.v` for `union { int i; volatile int v; } u` saved
and then used through `int *`, where 6.7.3p6 makes it undefined); for
`const`, whenever an overlapping leaf is writable, known designation or
not (below). Where the
expression still supplies the member, the designation-based check
decides, as #162 has it: `*(int *)&u.v` is undefined, since `namedObj`
and `ptrObj` recover `u.v` through the qualification cast and
`RedUB.volObj` uses it (`VolTouch`), and PR 3 keeps that recovery, so
the overlapping `u.i` does not hide a known volatile access. For
`const` main has no designation check (its check is the block's), and
PR 3 adds none: for `union { const int x; int y; } u`, the store
`*(int *)&u.x = 1` and the copy `memcpy((void *)&u.x, &src, sizeof u.x)`
take the every-leaf rule though the expression names `u.x`, and pass
(c17-6, c17-15). The cost is the same for this
case and for the whole copy across layouts below: a compiler may not use
6.7.3p6 to eliminate a path that makes such an access, whether or not
today's optimisers try. Decision 52's subobject provenance makes them exact (section 8).
The attributes are per bit, so one access can take its witnesses from
different layouts: for overlapping union members laid out as `{ const
int a; int b; }` and `{ int a; const int b; }`, a character copy over
the whole of either writes a `const` subobject under each designation,
yet every bit has a writable witness in one layout or the other, so
`WritableAt` accepts the copy. This is part of the same conservative
interim, named under the convention: it forbids treating such a copy as
unreachable, and decision 52 makes it exact.

### 4.4 What each attribute is used for, and the folded items

- **Writability** (`Block.WritableAt`): `Mem.Store`, `Mem.StoreAgg`,
  `Mem.CasWriteBack` (#165), `EnvOps.write`, the deferred store of
  #229 (`Red.pendFire` checks it when the store is made),
  and every rule that writes bytes directly, not through those
  relations (`Red.memcpy`, which checks `blkd.isWritable` and calls
  `Mem.setBytes`, and the other `setBytes` callers in `Expr.lean`, the
  bit-field stores of `BitField.lean`), ask it of the bits written when
  the write is a modification, in place of `blk.isWritable`. A
  compare-exchange is the exception: it asks it of the whole atomic
  operand's range on failure too (`AtomicStep.casFail`, as today), though
  a failure writes only `*expected`, so a declared `const _Atomic int`,
  now `object true`, is still rejected as the operand. The
  exemption is by what the write is, not by which relation makes it: a
  write that initialises an object (6.7.9: initialisation is not
  modification) asks no `WritableAt`, whether it goes through
  `Initialise`/`InitAgg` or writes bytes directly, so `Red.litZero`,
  `Red.litZeroAgg`, `Red.litString`, `Red.litStartAgg`, the prefill of
  `Step.initAgg` and the bit-field initialisation rules (`Step.initBF*`,
  `Red.litBF*`) keep writing into `const` subobjects
  (`((const struct S){ .text = "x" }).text[0]` for `struct S { char
  text[4]; }` is initialised as today); the kind check of these rules
  stays as it is (PR 3 replaces every use of `isWritable`, so
  none is left to check the kind alone). `EnvBadOps` changes with
  `EnvOps`: an environment write that `WritableAt` refuses is a contract
  violation, as a write to a read-only block is today. A copy of zero
  bytes (`Red.memcpyZero`) writes no bits, so only `WritableAt`'s
  per-bit quantifier is vacuous over its empty range (its kind conjunct
  is not: a string literal's block, `.object false` or `.mergeable`,
  still fails it); the rule does not ask `WritableAt` and keeps checks
  of its own (7.1.4p1, 7.24.1p2): the storage kind allows writes,
  `ZeroArg`, and the pointer is valid (today's one-past and
  ambiguous-pointer cases). Its only constness check is one
  conservative, object-level rule:
  a zero-length copy is undefined only when every object the pointer
  may designate is read-only storage, judged by its bytes, not by the
  qualifier of its own type: an object counts when `ConstAt` holds of
  all its bits, so an array of `const` elements (`const int a[2]`,
  which 6.7.3p9 gives no qualifier of its own) counts, and
  `memcpy((void *)&a, src, 0)` stays undefined as it is today
  (`constObj` recurses into elements). With a block and an offset only, a pointer
  one past a writable subobject, a pointer to a `const` one after it, a
  pointer to an enclosing object and one to its first member, and an
  interior byte pointer can coincide, so `memcpy((void *)&x, src, 0)`
  for a `const int x` stays undefined while `memcpy(s.a + 1, src, 0)`
  and `memcpy(&s, src, 0)` for a structure with a `const` member are
  defined; how the candidates are enumerated is Open for PR 3. That is
  more defined than C17 for a pointer to a `const` member itself, named
  under the convention; decision 52's designated subobject makes it
  exact.
  `Step.initAgg`'s prefill changes with this. On a re-entry in the
  same lifetime, in PR 3 it zeroes, before the initialiser's steps, only
  the bytes outside the mask that are indeterminate (below), and
  determinate bytes keep the previous pass's values: the member stores
  keep the padding and a union's bytes beyond the stored member as
  every member store does (c17-9's choice; 6.2.6.1p6, p7 make them
  unspecified) when this initialisation has written them, and zero them
  otherwise: the store of a union member zeroes the bytes beyond it,
  and the first store into a structure its padding, that no write since
  the initialisation began has touched, bit by bit (the step tracks the
  bits the initialisation has written, since `Mem.BFWrite` writes a
  field's bits and not its byte's padding bits: on re-entry to `struct
  S { unsigned a:1, b:1; } s = { (s.b = 1, 1), 1 };` after a character
  store set bit 7 of byte 0, bit 7 is zeroed and byte 0 reads `0x03`,
  as on main). That keeps c17-12's zero once the member stores have
  run, where main's prefill gives it; before them, an initialiser that
  reads such a byte sees the previous pass's value where main's prefill
  gives 0 (below: in `union U { unsigned char a, bytes[2]; } u = {
  u.bytes[1] };` it reads 42), a change from main that C17 requires
  (6.2.4p6, 6.8p3), on paths that `slice.goto-reinit` and
  `slice.jump-init` refuse today, so no accepted program sees it
  (c17-11's *Less defined* tag, which this change removes): after `union { unsigned char c, bytes[2]; } u = {
  .c = 1 };`, a store of 42 to `u.bytes[1]` and a jump back to the
  declaration, the second pass leaves byte 1 zero, as on main, so `1 /
  (42 - u.bytes[1])` stays defined; c17-12's retirement is its own PR
  (section 9). A backward `goto` keeps the object alive
  (6.2.4p6), so an initialiser sees the previous pass's bytes (for
  `union U { unsigned char a, bytes[2]; } u = { u.bytes[1] };`, after a
  pass that stored 42 in `u.bytes[1]`, the initialiser reads 42, and
  the store of `a` then zeroes the tail, which this initialisation has
  not written), and an initialiser's own write into
  those bytes survives the member store (`union { unsigned char c,
  bytes[2]; } u = { (u.bytes[1] = 1, 0) };` keeps 1 in byte 1, so `1 /
  u.bytes[1]` stays defined, as on main). On
  the first entry into fresh storage, when nothing has written the
  object's bytes in its lifetime, today's prefill stays: every bit of the object outside its volatile
  scalar leaves is zeroed before the initialiser's steps (a volatile
  aggregate's padding is no leaf: it is zeroed by a plain write with no
  event, padding being no scalar object, so `((volatile unsigned char
  *)&v)[1]` for `volatile struct S { char c; int n; } v = {1, 2};` reads
  a defined 0, 6.2.6.1p6). The mask is
  derived recursively along the initialiser's paths: at a union, the
  alternative the initialiser selects (its designated member, or the
  first named one) is followed, and the scalar leaves of every
  volatile-qualified subobject on the selected alternatives (its own
  qualifiers or inherited ones, however deep) are masked. Where a union
  is initialised by a whole value (`.u = make_u()`, an expression of the
  union's type rather than a brace list), no alternative is known:
  `Step.initAggV` stores a representation, and `Val.agg` carries no
  active member (6.7.9p13 stores the value; 6.2.6.1p7 is about the
  union's other bytes), so every
  bit of the union that a volatile scalar leaf of any member covers is
  masked (so the non-constant-initialiser refusal below covers it).
  Where an alternative is selected and a bit lies beyond it (an
  inactive tail), nothing is masked: like a volatile aggregate's
  padding, the tail is no scalar leaf of what the initialiser stores, so
  it is zeroed by the plain write, with no event, and reads as a defined
  unspecified value (6.2.6.1p7), as today's prefill makes it. So in
  section 4.3's `union U { unsigned char c; volatile unsigned char
  v[2]; } u = { .c = 1 };` byte 1 is zeroed and readable, and so is
  byte 1 of `volatile union { unsigned char c, a[2]; } u = { .c = 1
  };`, read as `((volatile unsigned char *)&u)[1]`; with
  `{ .v = { 1, 2 } }` neither byte of `v` is prefilled; and in `union {
  int plain; struct { volatile int x; } s; } u = { .s = { .x = 1 } };`
  the bytes of `s.x` are not, though `s` is not volatile and `plain`
  makes `VolatileAt` false there. The eventful stores are then the
  only writes to a volatile subobject. The rest is zeroed, covered by a step
  or not, so an initialiser reading any of them sees a defined zero
  (`struct S { char c; int n; } s = { ((unsigned char *)&s)[1] == 0, 0
  };` reads padding byte 1 as 0, and `struct S { unsigned char x; } s =
  { ((unsigned char *)&s)[0] == 0 };` reads byte 0 as 0; C17 gives
  unspecified values there, the address being taken, so 6.3.2.1p2 does
  not apply). A volatile member's bytes are not zeroed, so the prefill
  makes no silent volatile write; a non-volatile read of them is
  undefined anyway (6.7.3p6), except through a non-volatile alternative
  that shares them (`VolatileAt` false there): in `union { volatile
  unsigned char v; unsigned char c; } u = { .v = *(&u.c) + 0 };` the
  initialiser reads `c`, which today's prefill makes a defined 0 and the
  mask would leave indeterminate. A volatile read of a
  masked byte is the same case: in `struct S { volatile unsigned char x;
  } s = { *(&s.x) };` today's prefill gives the read 0, and with the mask
  `VolStep.load` has no byte to report, so the read is `Step.volUB`,
  though the address is taken (no 6.3.2.1p2) and `unsigned char` has no
  trap representation. PR 3 therefore keeps all such cases out
  by refusal: the intake refuses an automatic object's initialiser that
  is not a constant expression throughout when the object has a masked
  byte (a less-defined tag in C-SEMANTICS names it, and a test pins the
  judgement itself, by its own reason or a direct test of the
  judgement, not by refusal alone, which today's volatile gates already
  give; a constant initialiser of the same object is the control at
  that judgement),
  so no accepted initialiser can read a masked byte, volatilely or
  through a non-volatile alternative (static initialisers are
  constant). A volatile read that reports an unspecified byte without
  writing the object would let a later PR lift the refusal. Main refuses every
  such program today, so the refusal takes nothing main accepts: the
  intake admits no `volatile` member of a structure or union
  (`Slice.memberOk`, `volatileHeld`) and no `volatile` object
  (`sliceQuals`). Had main accepted one, PR 3 would keep main's
  behaviour for it instead (coordinator, 2026-12-17). Only an initialiser reached after the
  object's bytes have been written in its lifetime writes no prefill of
  determinate bytes: a re-entry (a backward `goto`
  reaching the declaration again), and a first run after a jump past
  the declaration and a store into the object (`goto set; init: ;
  struct S { int x; } s = { s.x }; return s.x; set: s.x = 42; goto
  init;` returns 42, 6.2.4p6, 6.8p3, which a prefill would make 0).
  Such a run still zeroes, before the initialiser's steps, every byte
  outside the mask that is indeterminate when it starts (in PR 4, every
  byte with an `.indet` bit), as today's prefill does; only determinate
  bytes keep their earlier values until the member stores. So after a
  jump past `struct S { unsigned char a; int b; } s = { ((unsigned char
  *)&s)[1] == 0, 0 };`, a store `s.b = 42` and a jump back, the
  comparison reads padding byte 1 as 0, as on main, not an indeterminate
  byte: C17 gives it an unspecified value (6.2.6.1p6), and the zero is
  the choice c17-11 and c17-44 name. The intake refuses these jumps
  anyway (`slice.jump-init`, `slice.goto-reinit`).
  The semantics tells them apart by a per-object fresh flag, set when
  scope entry allocates the block and cleared by any store into the
  block or by the end of its initialisation, not by whether the
  initialiser has run. A byte that a
  bit-field step covers only partly keeps its bits when it is
  determinate (the earlier instance's value, 6.5.2.5p16, 6.2.4p6: `p =
  &(struct S){ p ? p->a : 1 };` run twice in one block, with `p`
  initially null and `struct S { unsigned a:1; }`, reads 1 the second
  time) and is zeroed before the initialiser's steps when it is
  indeterminate (in PR 4, when it has an `.indet` bit, which is what
  today's indeterminate byte becomes), as today's `Red.litStartAgg`
  zeroes an uncovered indeterminate byte (`stepsCover` counts a byte
  only when a field fills it), for `Step.initAgg` and `Red.litStartAgg`
  alike, in PR 3 and in PR 4. Zeroing nothing there would leave a
  field's bits indeterminate until its step, so after a `memcpy` of
  indeterminate bytes into the earlier instance of such a compound
  literal, an initialiser branching on that byte through a pointer to
  it would go `wrong` where today's zero is defined (c17-44 names that
  zero for literals). Narrowing it to the uncovered bits is that
  entry's retirement, a later PR (section 9). On fresh storage PR 4 keeps the full prefill,
  every bit outside the volatile members, those a partial bit-field
  step covers included, on the source and compiled sides alike: in
  `struct S { unsigned a:1, b:1; } s = { (((unsigned char *)&s)[0] >>
  1) & 1, 0 };` the first initialiser reads `b`'s bit as 0. It
  writes not the members' bytes, so it makes no silent write to a
  volatile member (on a backward jump, `volatile struct S v = { again ?
  v.x + 1 : 41 };` reads the old 41, not a silent zero) and an
  initialiser reading its own object reads what its own steps left.
  The compiled side meets only fresh storage: the intake refuses a
  re-entry in the same lifetime (`slice.goto-reinit`) and a jump into
  an object's scope past its initialiser (`slice.jump-init`), so `C.initPre`
  and the lowering's `Lower.initPreL` keep their prefill, narrowed only
  by the volatile members' bytes (in PR 4 too), and `SimStmtMain`'s
  matching of that loop to the source prefill follows that narrowing.
  `Initialise`/`InitAgg` and the other initialisation writes above
  still ask nothing (6.7.9: initialisation is not modification). `objKind` and `localKind` go: the block's
  type says it. `constObj` stays: besides block allocation, `Correctness.writableNames`
  uses it to tell which foreign symbols must be in writable sections
  (`ForeignFor.writable`), where only a declaration is available, so
  PR 3 keeps it as the declaration-level check for linking, and its
  allocation use reads the block's type instead; replacing it there
  would be a statement-dependency change, not PR 3's. That does not
  cover the startup bridge: `StartBlock.writable` (`Bridge/Start.lean`)
  proves a unit object's target symbol is not read-only from `blk.kind
  = .object true`, which PR 3 gives `static const int x = 1` and
  `__func__` too (section 4.5), and either may be emitted read-only.
  PR 3 restates that premise per byte: a byte where `WritableAt` holds
  lies in a writable target section, and an object some of whose bytes
  are `ConstAt` may be read-only (6.7.3p6, 6.4.2.2p1), with the proof
  checked for both cases. **const-members**: `struct { const int k; int x; } s;
  s.x = 1` is defined and `*(int *)&s.k = 1` undefined (6.7.3p6), so
  #222's refusal of `const` members can be lifted by a later intake PR.
  That PR must first replace `Red.litStartAgg`'s guard (a literal with a
  `ConstPart` starts only when `constObj` holds for the whole literal),
  which is independent of the `isWritable` migration: with typed blocks
  the literal's block carries its type, the literal's own stores are
  initialisation (6.7.9), and `(struct S){ .k = 1, .x = 2 }.x` for a
  `struct S { const int k; int x; }` then starts and reads 2. Until the
  guard is replaced, such literals stay outside that intake relaxation.
- **Volatility** (`Block.VolatileAt`) replaces #162's `Block.volatile`
  ranges in `RedUB.volObj`, `RedUB.volCopy` and the static/automatic
  allocation premises (`InitBlock`, `EnvStatic`, `StrBlock`, scope entry,
  compound literals). **volatile-members-latent**: of #162's six
  over-strict cases (C-SEMANTICS *Volatile accesses*), three go: (1) the
  union residual (a non-volatile member beside a volatile one) is
  defined, every leaf being needed; (2) `s[i].a[j]` with neither index
  constant is judged by the attributes at the access's run-time bytes,
  not by the syntactic designation: `s[1].a[0]` and `s[0].a[2]` may
  share those bytes, and both are judged by the leaf there,
  `s[1].a[0]`'s; that the second is out of `s[0].a` (6.5.6p8) is the
  bounds entry's (the whole object is the bound, section 2), not
  volatility's, and the evaluated path is not kept; (3) the padding
  after a volatile enumerated member, and a flexible array of enumerated
  elements, are sized from the enum table in `ObjType`. The other three
  (a bit-field's shared byte through a pointer, an `asm` register output,
  a character access through a cast of a union's own address) stay
  judged as on main, and PR 3 lists any that its per-bit attributes make
  defined.
  **struct-inherited-volatility** and **init-inherited-vol**: volatile
  bit-fields keep today's exclusion (C-SEMANTICS *Outside the semantics*,
  `bf_volatile_stuck`, `lit_bf_volatile_stuck`): `bfSubobject` still
  gives no bit-field on a path with a volatile qualifier, inherited ones
  included, so `volatile struct S { unsigned x:1; } s = {1};` stays
  stuck in PR 3 rather than making a silent write, and an eventful
  bit-field store (a read-modify-write, two events) is a later PR's.
  Otherwise `Leaf`
  carries the inherited qualifiers, so `Step.initStore`, `initZero`,
  `initZeroVol` and `initZeroSplit` make a volatile write exactly where
  the initialised subobject is volatile, judged by its path: the
  frontend's `SubobjectStep` list for the step, which names the member
  of each union and structure on the way and so tells apart two
  overlapping union members that each hold an `int x` at offset 0 with
  volatility inherited through one of them. The qualifiers inherited
  along the path (`pathQuals`, the same function `subobject` uses for
  the type, now keeping the enclosing qualifiers) decide; `Leaf`, which
  has only offsets and types, is not used here, nor is `VolatileAt`.
  Two initialisation steps keep today's exclusion under inherited
  volatility, as on main: a string step into a subobject with a
  volatile part stays stuck (`Step.initString`'s `volAbove` guard stays,
  so `volatile struct { char text[4]; } s = { "x" };` is stuck, as
  today), and the zeroing of an omitted complex member keeps main's
  behaviour (`Step.initZeroVol` has no complex event, `VolAbi` no
  complex case): a member itself declared `volatile double _Complex`
  stays stuck, and one volatile only by inheritance (`volatile struct {
  int i; double _Complex z; } s = {1};`, where main's `subobject` gives
  `z` its unqualified declared type) keeps main's plain writes, both the
  zero of an omitted one and an explicit store (`Step.initV` of a
  determinate `seed` in `volatile struct { double _Complex z; } s = {
  seed };`), rather than becoming stuck: silent writes named as an
  imprecision until `VolAbi` has a complex case, when PR 3's inherited
  rule applies to them too. Both are outside the intake already (main admits no
  volatile object or member); an eventful rule for each is a later
  PR's.
  `Step.initAggV`, which today has no rule for a whole aggregate value
  stored into a subobject with volatile parts (`.inner = seed`), gets
  one: the aggregate is stored as one access of the aggregate's bytes,
  volatile if the path's qualifiers or any volatile part make it so, with
  one volatile store event carrying the aggregate's type and bytes (as a
  volatile structure assignment would make), not one event per leaf. A
  `Val.agg` carries bytes, not an active union member, so visiting
  leaves would write both of two overlapping volatile union members;
  one aggregate event does not. An implicit zeroing whose path ends at
  an aggregate with volatile members (`struct O { int tag; struct I
  inner; } o = {1};`, `I` with a volatile member, `inner` itself
  unqualified) is split by `initZeroSplit`, extended from arrays to
  structures and unions: each member zeroed in layout order, a scalar
  whose inherited qualifiers are volatile by a volatile write, the rest
  plainly, and for a union only the member that zero initialisation
  initialises (its first named member, 6.7.9p10), not its alternatives,
  while the rest of the omitted union's representation (the bytes beyond
  that member, which other alternatives cover) is zeroed by a plain
  write with no event, as `Step.initZero` zeroes the whole
  representation on main: c17-12's choice is kept, so with a `volatile
  unsigned char c` first member and an earlier initialiser writing 1 to
  `o.u.bytes[1]`, byte 1 is zero again, as on main, and its retirement
  stays a separate PR (section 9).
  The split also zeroes the padding of every aggregate it zeroes,
  volatile ones included, by plain writes in layout order (6.7.9p10,
  p21; padding is no scalar object, so the write has no event): on fresh
  storage the prefill has zeroed that padding already, and on a re-entry
  the split's writes do:
  in `struct S { char c; int n; }; volatile struct S a[2] = {{1, 2}};`
  padding byte 1 of `a[1]` is zero.
  Here a structure's members are a real decomposition, not alternative
  readings, so the leaves are visited; a union's are not. So `volatile struct Outer o = {.inner = seed, .flag = 1}`
  writes `flag` as a volatile store, and `union U { int i; volatile int
  v; } u = {.v = 1};` writes `v` as one, though `i` covers the same
  bytes and `VolatileAt` is false there. `VolatileAt`, every leaf, is for
  the accesses whose subobject is not known (an lvalue of another type,
  a byte copy whose operand's designation cannot be recovered); a byte
  copy whose operand still names a member keeps #162's designation
  check for both operands (`RedUB.volCopy` with `addrObj`: for `union {
  int i; volatile int v; } u`, `__builtin_memcpy(&out, (const void
  *)&u.v, sizeof out)` reads `u.v` non-volatilely and is undefined,
  though `u.i` covers the same bytes), and
  an aggregate access through a non-volatile lvalue to an object
  defined volatile (`*(struct S *)&v = w` for `volatile struct S v;`) is
  undefined (6.7.3p6): the check is on the designated object's
  qualifiers. Until decision 52 a saved pointer can lose the designation
  (for `union { volatile struct S v; struct S n; } u`, a `struct S *`
  from either member has the same block, offset and lvalue type), so the
  interim rule is stated over the possible designations: the
  subobjects of the accessed type at that offset (`Sub`), together with
  the declared subobjects (and the object) whose extent contains the
  access, the innermost ones and every enclosing one (any of them can be
  the lost designation: for an unqualified `struct A { volatile int x; }
  a`, a same-sized `struct B { int x; }` load through a pointer cast
  from `&a` has no `B` subobject and the innermost cover `a.x` is
  volatile, but the enclosing, unqualified `a` is a candidate, so the
  load stays defined, as `Red.loadAgg` accepts it on main), all of them
  where overlapping union members are
  equally innermost, and the access is undefined only when every
  candidate is volatile-qualified (its own qualifiers or those its path
  inherits). A matching volatile type does not exclude an overlapping
  non-volatile designation: in `union { volatile struct S v; unsigned
  char buf[sizeof (struct S)]; } u`, a store through `(struct S *)u.buf`
  has the `S` candidate `v` and the candidate `buf`, so it stays
  defined, so a same-sized `struct B` access cast from `&u.a` in
  `union { volatile struct A v; struct A a; } u` stays defined (and so
  does one cast from `&u.v`, more defined, the lost-designation case
  above). So a whole-aggregate load
  through `struct B *` cast from `&a`, for `volatile struct A a` of the
  same size and alignment, is undefined (6.7.3p6) though no `B`
  subobject exists, while a `struct S` store through a cast into a large
  enough, aligned, non-volatile character buffer has no `struct S`
  subobject, falls back to the buffer, and stays defined, as
  `Red.assignAgg` has it today (the base profile does not enforce
  effective types). It is not `VolatileAt`
  over their leaves, since an unqualified aggregate whose members are
  all volatile is not itself volatile. The `u` example is accepted:
  more defined than C17, named under the convention, until decision 52.
  The check reads the qualifiers a designation's path inherits from the
  declared type, not `VolatileAt` of the bytes, since `a = b` for `struct S {
  volatile int x; } a, b;` strips no qualifier and is a copy of
  aggregates with a volatile part: on main it is outside the semantics
  (`Red.loadAgg` and `Red.assignAgg` ask `¬ VolIn`, and `RedUB.volAgg`
  excludes it too), and PR 3 keeps it so, as PLAN.md asks spurious
  undefined behaviour to be accounted for, not made. The check is in
  `Red.assignAgg` and the aggregate loads, for the other case, an
  aggregate whose lvalue type has no volatile part reaching a volatile
  object by a cast (`*(struct S *)&v = w` above), which main once
  stepped as an ordinary copy (named in C-SEMANTICS, *Volatile
  accesses*, under the convention); #162 closes that case with
  `RedUB.volAgg` and `VolTouchAgg`, over its volatile ranges, and PR 3 replaces that
  range-based check by this one on the designated object's qualifiers; an access through a volatile-qualified
  aggregate lvalue is the volatile aggregate access above. The order of those
  writes is #212's (initialiser store order), which these rules follow.
- **Atomicity** (`Block.AtomicAt`) and **memory locations**
  (`Block.MemLoc`): used by nothing in the sequential semantics except
  6.5.2.3p5 (a member access of an atomic structure or union is
  undefined, a `RedUB` rule judged by the designated object, not the
  lvalue's type, added with atomic aggregates, section 7: so
  `((struct S *)&a)->x` for an atomic `a` is undefined though the cast
  removes atomicity from the lvalue's type). They are the type-derived inputs the concurrency
  milestone needs (#149, 3.3 and 4.4: race checks per memory location,
  histories per atomic location). **m10-memory-location** is `MemLoc`.
  Sequencing (6.5p2) stays per scalar object, as #217 has it: 3.14 is
  about races between threads, not unsequenced evaluation. #217's interim
  rule (a bit-field access never conflicts with a character-type access
  through a declared member) is revisited with decision 52 (section 8),
  not here: telling a character view of the field's bytes from a
  declared `char` member needs the pointer's designated subobject, which
  `Leaf` will supply.
- **Effective type** (`Block.eff`): the field only, `none` everywhere
  (Q3 ruling). The PR that enforces 6.5p7 checks every access by a
  non-character lvalue, stores as well as loads (6.5p7 speaks of
  accesses, and 3.1 makes a modification one): against the declared
  type, through `Leaf`, in a block with `ty = declared _`, and against the
  tags in one with `ty = untyped`. A store by a non-character lvalue into
  storage with no declared type is no violation: it sets the bytes
  written to `(T, i)` (6.5p6), except that a store into a subobject of
  an object the tags already give an effective type keeps those tags:
  when the bytes written carry tags of one object `O` and the store's
  lvalue type is the type of the subobject of `O` it selects (an update
  of that subobject: compatible up to qualifiers and signedness, as the
  check below allows), the enclosing type stays. Another store, even one
  6.5p7 would allow as an access (an aggregate or union containing the
  subobject's type), establishes its own type (6.5p6) and retags the
  bytes it writes: after `*p = (struct S){1, 2}` for `struct S { int a,
  b; }`, a store of `union U { int i; float f; }` with `.f = 1.0f` over
  `b` through a `union U *` tags those bytes `U`, so a later `u->f`
  read is checked against `U`. So after `*p = (struct S){1, 2}` into allocated
  storage, `p->b = 3` keeps the `S` tags and a later `struct S copy =
  *p` is defined; modifying a member does not erase the enclosing
  object's effective type. A store that does not match (an `int` store
  over a `float` member) retags the bytes it writes. A copy (`memcpy`,
  `memmove`, a character-wise copy) into tagged bytes follows the same
  update rule: when the effective type the copy would give the range is
  that of the destination subobject it covers exactly (compatible up to
  qualifiers and signedness), the destination keeps the enclosing tags
  and occurrence, so after a whole `struct S { int a, b; }` store,
  `memcpy(&p->a, &i, sizeof i)` from an `int i` keeps `a` in the `S`
  occurrence, as `p->a = i` does, and a later whole read through an
  unrelated `struct T` is still checked against `S`; otherwise the copy
  retags. A bit-field store
  tags not with the field's type but with the structure or union that
  holds the field (the member designation of a bit-field lvalue always
  names it, `p->a` through a `struct S *`), at the offset of the bytes
  in it: one byte can hold several fields, and a tag per byte cannot
  hold two field types. So in allocated storage holding `struct S {
  unsigned a:3; _Bool b:1; }`, `p->a = 1` tags the shared byte `(S, 0)`,
  `p->b = 1` then matches that tag (`b` is a leaf of `S` there) and
  keeps it, and a later read of `p->a` matches it too. `memcpy`, `memmove`, a character-wise
  copy give the destination bytes the source's effective type (6.5p6;
  `CasWriteBack` keeps the representation's bits and identities but
  gives `*expected` the non-atomic type of the operation, as 7.17.7.4p2
  writes the value back through it, so a failed compare-exchange on an
  `_Atomic int` leaves an allocated `int *expected` readable as `int`): a source byte of a declared object is tagged
  with the copied object's type and its offset in it. The copied object
  is the smallest object that contains the whole copied range: the
  object the copy's source pointer designates where that is known and
  covers the range (copying `&s.i` for its size tags with `I`, copying
  `&s` with `S`), otherwise the enclosing object that does (`memcpy(dst,
  &a[0], sizeof a)` for `int a[2]` tags with `int[2]`, as the copy
  covers both elements; *Pointer operations* in C-SEMANTICS), and the
  complete object when the designation is not known, and an untyped source byte passes its tag on, re-based to the designated source subobject when the designation is known: copying `&p->b` for `sizeof p->b` from a `malloc` block tagged `(S, _)` by a whole-structure store gives `(int, 0)`, through `Sub` of `S` at `offsetof(S, b)`, as the same copy from a declared `S` does; with the designation lost the tags pass unchanged. The check reads a tag `(O, i)`
  through `Sub`, a relation of every subobject of `O` (aggregates and
  their members included, of which `Leaf` is the leaves). The check is of
  the access as a whole, loads and stores alike, and first selects the
  object accessed, then applies 6.5p7 to it. Where the rule knows the
  lvalue's member designation (`Red.member`'s path from a declared
  object: `p->m.i`, `s.a[1]`), that designation selects it, so `p->m.i`
  of type `struct I` accesses the `I`, though `p->m` has the same offset
  and size. Where it does not (an lvalue through a pointer of unknown
  designation), a scalar lvalue of type `T` accesses the scalar leaf at
  its offset, and an aggregate lvalue is checked against every subobject
  at its offset of its size, the access matching if one of them allows
  it: more defined than C17 where only one is the designated object,
  named under the convention, until decision 52's designated subobject
  makes it exact. This deliberately allows the ambiguous case below
  when the access comes through a pointer of lost designation: a
  `struct T { int x; }` load at a stored `struct S { int x; }` of the
  same size matches the `S.x` witness, since `T` contains an `int`;
  only with the designation known (a declared `S` accessed through its
  own name, or after decision 52) is it rejected (PLAN.md's rule on spurious undefined behaviour is why
  the interim errs this way).
  The access matches when 6.5p7 allows `T` for that object's type: a
  type compatible with it, a qualified version of one, the signed or
  unsigned type corresponding to either, an aggregate or union
  containing such a member, or a character type. The comparison is of
  the unqualified types (`tyCompatIn` distinguishes `int` from `const
  int`), so `int x = 1; const int *p = &x; return *p;` is defined. So after `memcpy` from a
  declared `struct S { int x; }` into allocated storage, a load through
  `struct S *` and one through `int *` are defined, and an access
  through `struct T *` (`struct T { int x; }`) is not: it accesses the
  `S` object, which `T` neither is nor contains, although both have an
  `int` at offset 0, with the `S` designation known (a declared `S`,
  or after decision 52); through a pointer of lost designation the
  interim above accepts that load. Decision 52's designated subobject
  replaces the selection. In untyped storage, a byte with no tag accepts any access
  (6.5p6's last sentence: the lvalue's type is the effective type for
  that access, so `memset` to zero, then an `int` read, is defined); the
  tagged bytes of the range must either carry tags of one object `O`
  (one occurrence identity) at consecutive offsets covering the whole access, the same check then
  being made in `O`, or otherwise (tags of more than one object, or of
  one object covering only part of the access, the rest untagged)
  agree with the accessed type run by run, under one coherent reading of the lvalue's type
  (one alternative in each of its unions, chosen once for the whole
  access, not per run, and not all alternatives at once): each run of
  tags `(T, i)` starting at offset `k` of the access matches when every
  scalar leaf of that reading that overlaps the run, at offset `k + j`
  of the access, is a type that
  6.5p7 allows as the access type for the subobject of `T` at `i + j`
  (through `Sub`; the lvalue's subobject is the access type, the tag's
  the effective type, not the reverse), so the run is checked over its
  whole extent, not only at its start: after copying a declared
  `float[2]` into allocated storage and storing an `int` at byte 8, a
  load as `struct { float a; int b; int c; }` is rejected, since `b`
  reads the second `float`, and after `p->u.i = 1; p->n = 2;` through a
  `malloc`-backed `struct S { union { int i; float f; } u; int n; } *p`,
  `struct S copy = *p;` is defined through the reading with `u.i`,
  though `f` matches no run; after `p->x = 1` through a `malloc`-backed
  `struct S { _Alignas(8) int x; } *p`, only `x`'s four bytes carry an
  `int` tag, so a whole `struct S` read takes the run check (one `int`
  run, matched by `x`; the untagged padding accepts any access) and is
  defined; two `int` runs at offsets 0 and 4 read
  through a union of `struct { int a; float b; }` and `struct { float a;
  int b; }` are rejected, since no one reading matches both runs. A range tagged as one object is checked by the
  first case alone, with the object selection above: a full `struct S {
  int x; }` tag read through an unrelated `struct T { int x; }` is
  rejected when the `S` designation is known, and accepted through the
  `S.x` witness when the pointer has lost its designation (the interim
  above), so both cases agree. So for a `malloc`-backed `struct S { int a, b; } *p`,
  `p->a = 1; p->b = 2;` leaves two `int` runs, and `struct S copy =
  *p;` is defined, as each run is an `int` member of `S`; no prior
  whole-structure store is needed. A character-wise copy loop
  cannot carry the tags: the character load yields a `Val.int` and the
  store sees no source (6.5p6's "copied as an array of character type").
  The enforcing PR either makes a character lvalue's value carry its
  bytes' tags or records the loop's destination as untyped, which is
  more defined (a known imprecision, named under the convention).

### 4.5 Allocation sites

| Site | `ty` | `kind` |
|---|---|---|
| symbol defined by a unit (`InitBlock.objUnit`) | its definition's type | `object true` |
| object no unit defines (`InitBlock.objEnv`) | the declaration's type (all compatible, same qualifiers, 6.2.7p2), completed by a compatible complete declaration when one unit has it; an incomplete array (`extern const int a[];` with no bound in any unit) is laid out as an array of its known element type over the block's size (section 4.3), so its element qualifiers stay (6.7.3p9: `const` is on the element type), as `objKind`'s `constObj` keeps them today; only a type whose layout is unknown (`extern struct S x;` with `S` incomplete everywhere) would get the opaque layout, and today no such block exists: `Linked.WF.objTypes` checks every used declaration and `DeclTypeOK` accepts only a sized type or an incomplete scalar array, so a program that uses `x` (taking `&x` is enough) does not link. PR 3 leaves the fallback out of scope; it is specified here for a later PR that widens `DeclTypeOK`: the top-level qualifiers only, no `Leaf` witnesses inside, and the attributes read as those qualifiers (not vacuously true from missing witnesses). That fallback is more defined than C17, named under the convention: if the foreign definition's first member is `const char`, `*(char *)&x = 1` passes the check though 6.7.3p6 makes it undefined, so the compiler may not use that violation to discard the execution | `object true` |
| function (`fnUnit`, `fnEnv`) | `untyped` | `function` |
| string literal (`StrBlock`) | `T[N]`, `T` the literal's element type from `StringData` (`char`, `wchar_t`, `char16_t` or `char32_t`, 6.4.5p6) | `mergeable` once strings PR-A has introduced it; until then `object false`, read-only and distinct, as `StrBlock` asks today, so PR 3 can land first |
| `__func__` (`StringData.func`) | `const char[N]` (6.4.2.2p1: a named `static const char` array, not the literal that initialises it) | `object true`, read-only through `ConstAt`; never `mergeable`, so `__func__ == "f"` inside `f` is false |
| automatic object, parameter (`AllocLocals`, `BindParams`) | its type | `object true` |
| compound literal at block scope (`Red.litStart*`) | its type | `object true` (a `const` one is read-only by `ConstAt`) |
| compound literal at file scope (a synthetic static object of the frontend, `InitBlock.objUnit`) | its type | `mergeable` if its type is `const` or an array whose elements are `const`-qualified (6.5.2.5p7; 6.7.3p9 puts the qualifier on the element type, as `constObj` reads it, so `(const char[]){"abc"}` qualifies), the frontend marks it as a literal and strings PR-A has introduced `mergeable`; else `object true` (until both exist, as for a string literal; decision 49:d) |
| VLA (#157) | its type instantiated with the bounds' values at the declaration (6.7.6.2p5: the size is fixed then), so `int a[m][n]` records both dimensions and with them the row stride; the type's size is the instantiated layout's size in bytes (`m * n * sizeof (int)`: 24 bytes and a 12-byte row stride for `m = 2`, `n = 3`), the one indexing uses, and the block's extent stays `vlaBytes` of it, at least one byte, as on main: GNU's `int a[n][0]` keeps its writable reserved byte (`vla_alloc_empty_ok`), which lies beyond the type's layout and has a leaf of the block's own (an `unsigned char` view, as for untyped storage) with the element type's `const` as `vlaKind` reads it and never `volatile` (main computes the volatile ranges from the exact size, zero, so `volatile int y[n][n][0]` has no volatile byte, `vla_alloc_empty_volatile_none`), so it is never vacuously `const` or volatile, and stays read-only for `const int a[n][0]`, as `vlaKind` makes the whole block on main | `object true` |
| `alloca` (#157), environment allocation (`EnvOps.alloc`), argument strings (`Mem.allocArg`) | `untyped` | `object true` |
| the `argv` array (`ArgsMem`, `Mem.allocArg`: `argc + 1` pointers, the last null, allocated even for `argc = 0`), which is not the declared parameter `argv` (an automatic `char **` bound by `BindParams`, 6.7.6.3p7) but the array it points to (5.1.2.2.1p2) | `untyped`, as for the strings | `object true`, as main allocates it (5.1.2.2.1p2 makes the parameters and the strings modifiable and says nothing of the array) |
| environment's private static storage (`EnvStatic`) | `unknown` | as `EnvStatic` admits today: `object true`, or `object false` for read-only storage (a foreign `static const int` reachable through an exported pointer) |
| TLS instances (#156) | their template's type | `object true` |
| IR slots (`AllocSlots`) and IR parameters (both IRs' `BindParams`) | the source object's type, copied by lowering as the unit-local type and tables (replaces `SlotDecl.writable`); `Compile.lower` compiles one unit without its link index, so both IRs supply `ObjType.unit` from the unit of the function that owns the storage, as the C side does: for a slot, the activation's; for a parameter, the resolved callee's, passed into parameter binding, since a call binds the parameters before it builds the callee's activation (CFG `CallStep.internal` before `Act.start`, and the shared IR binder likewise), so a call from unit 0 into unit 1 types the parameters by unit 1, callbacks included, and the C/IR memory equality holds at any link index (PLAN.md's separate compilation) | `object true` |

The environment's private static storage has `ty = unknown` because its
type is unknown, not because it has none. The third case keeps it from
6.5p6's rules for storage with no declared type: a store sets no effective type there,
and accesses are not checked. That is more defined than C17, named under
the convention: a foreign `static int` written through a `float *`
is defined, and alias analysis may not assume otherwise for pointers the
environment returns.

## 5. Part 4: one `AByte` redesign

### 5.1 The C semantics' own bytes

The C semantics stops re-exporting the spike's `AByte`; the milestone-2
spike keeps its own, and its proofs are untouched. A new module
`VerifiedCCSpec/C/Bytes.lean` defines:

```lean
/-- The identity of an indeterminate byte: the event that made it and the
byte's index. A copy of the byte's representation (`memcpy`, a
compare-exchange's write-back) keeps it, so the copy holds the same
unknown bits; a store of an indeterminate value gets a fresh one. -/
/-- Where an identity comes from, by what today's semantics does with
those bits: `indet`, bits today keeps indeterminate (allocation, and a
value store or copy of an indeterminate value, `Mem.Decode.indet` and
`encode`), or `fill`, bits today makes arbitrary but determinate (the
untouched bits of a bit-field store, `fillIndet`, and the stored bits of
`Red.bfAssignIndet`, `Step.initBFIndet`, `Red.litBFIndet`). A copy of a
representation keeps the identity and its origin, and so does a value
store of a `fill` bit, so a copy keeps the bit's chosen value, as
today's copy of a filled byte does. The load rule of section 5.2
reads it, so it depends neither on the byte's shape nor on write
history. -/
inductive UndefSrc where
  | indet (n : Nat)
  | fill (n : Nat)
  deriving DecidableEq, Repr

structure UndefId where
  src : UndefSrc
  idx : Nat
  deriving DecidableEq, Repr

/-- One bit of a byte: determinate, or bit `k` of the indeterminate byte
`u`. -/
inductive ABit where
  | val (b : Bool)
  | undef (u : UndefId) (k : Fin 8)
  deriving DecidableEq, Repr

inductive AByte where
  /-- A byte of eight bits, each determinate or not (6.2.6.1p1, 6.2.6.2,
  6.2.4p6, 6.7.9p10). -/
  | bits (b : Fin 8 → ABit)
  /-- Byte `i` of the representation of `p`. -/
  | frag (p : Ptr) (i : Nat)

def AByte.int (v : BitVec 8) : AByte := .bits fun k => .val (v.getLsbD k)
def AByte.undef (u : UndefId) : AByte := .bits fun k => .undef u k
```

Each indeterminate bit carries its own identity, so a byte can hold bits
of several: a bit-field store of an indeterminate value into a partly
indeterminate byte gives the written bits a fresh identity, and neither
correlation is lost (a later comparison matches the untouched bits with
their copies, and the written ones with nothing but their own copies).
The untouched bits follow today's fill, which happens at the store: an
untouched bit that is `UndefSrc.indet` (from allocation, or a value
copy of an indeterminate value) is filled there, getting a fresh
`.fill` identity at that store, as `fillIndet` chooses it there today,
unless the baseline's partial write keeps that bit's value: only then
(a byte the baseline's memory holds as determinate, as a union tail
#267 has given a value and written into memory, copied by `memcpy`
into a byte two bit-fields share) does it keep its identity and value.
Whether an earlier character read could choose a stable value for the
bit does not decide it: if the baseline's `Mem.BFWrite` still sees the
byte as indeterminate, its `fillIndet` choice is fresh, and so is PR
4's; and an untouched bit already `.fill` keeps its identity and so the value
the run has chosen or will choose for it. So an indeterminate byte
copied to two places and given a partial bit-field store in each gets
two independent fills, as today, while a filled byte copied before the
copy's partial store keeps one value in both.

`Mem` gets one counter, `undefNext : Nat` (no default): `Mem.alloc` gives
byte `j` of the new block `AByte.undef ⟨.indet m.undefNext, j⟩` and advances it, and a
store of an indeterminate or partly determinate value (`encode` of
`undef`, `mixed`, `agg`) gives its indeterminate bytes fresh identities in
the same way (an aggregate's padding keeps `PadStore`'s integer bytes,
section 5.2). Every rule that writes indeterminate bytes directly, not
through `encode`, gives them fresh identities too: `Step.initIndet`
(which a backward `goto` reaches again on the same block, after an
earlier copy of its bytes may have escaped), the zeroing-free paths of
scope entry, and the bit-field rules' undetermined bits. Loads keep
determinacy: `Decode.indet` and `intAByte` return the bytes as they are,
`ABit`s included, except a live block's pointer fragment in a scalar
read that is not a whole pointer, which becomes its concrete address
byte as today's decoders make it even when another byte of the scalar
is indeterminate, with today's exposure: an integer read exposes the
block (`intAByte`), while a pointer-typed read of a partly
indeterminate pointer only reveals it, without exposure
(`Mem.Decode.ptrIndet`, `fnIndet`, `RevealFrags`), so a later
`Mem.IntToPtr` recovers no provenance that main would not: one byte of a pointer to a
live local copied into an otherwise unwritten `unsigned long u`, then
`v = u`, leaves a concrete byte in `v`, readable through `unsigned char
*` after the local dies, as on main. A dead block's fragment in such a
read becomes indeterminate bits, as main's `intAByte` makes it `.undef`
(6.2.4p2), with fresh identities, so no address byte survives into the
value: in the other order (the local dies, then `v = u`), `v`'s byte
is indeterminate, as on main, and the PR tests both orders; any path of
#267 that deliberately reads a dead address byte keeps its own case. So a value read from a partly determinate byte (a
structure whose bit-field was written, read whole or as a byte) is a
`Val.mixed` of those bytes. A partial write (a bit-field store into a
byte holding a pointer fragment, in a union) keeps the untouched bits of
the fragment: the byte becomes a `bits` byte whose untouched bits are
the fragment's bits under its block's placement (placing a live block
as the comparison does), so a
later representation comparison sees the same untouched bits as before
the write. A fragment of a dead block is different: its pointer is
indeterminate (6.2.4p2) and today's `Mem.BFWrite` fills its untouched
bits arbitrarily (`Mem.intByte` is `none` for it), so the partial write
gives them fresh `.fill` identities, as for any filled bit, not the
dead block's old address; the comparison's own treatment of dead
fragments (below) is unchanged. Unlike the comparison, which only reveals, such a store also
exposes the block, as `Mem.BFWrite` does today for the fragments whose
bits it keeps: once a fragment becomes a `bits` byte, a later read of
the pointer recovers its provenance through `Mem.Decode.ptrInts`, which
does so only for an exposed block, so a write of zero to the low bit of
a union holding a pointer to an aligned, unexposed `int` keeps the
pointer dereferenceable. Storing a value (`encode`: an assignment,
an initialisation, a structure assignment's `Val.agg`) keeps the known
bits and the mask of the bytes it copies (an aggregate's padding
follows `PadStore`, which may change it, as on main: a padding byte
holding 42 may arrive as 0, 6.2.6.1p6) but gives its `.indet` bits fresh identities, as any
value store does, one fresh identity per identity of the value, not per
bit: bits that share an identity in the value keep sharing one, so the
correlations within a value survive the store. Its `.fill` bits keep
their identities, since today's copy of a filled byte copies the bits
the fill fixed, and so do `.indet` bits whose value main's oracle keeps
across the copy, drawn yet or not (under #267's rules, a union tail a
member store made unspecified, which `union U v = u` copies through
`PadStore` for `union U { unsigned char c, a[2]; }`, so `1 / (1 +
before - v.a[1])` after `before = u.a[1]` stays defined); only the
`.indet` bits the oracle leaves free are freshened. A representation copy the C semantics models
(`Red.memcpy` for the `memcpy` builtin, `CasWriteBack`) keeps the
identities too. A copy made by an external function (an ordinary call
of `memmove`, or of `memcpy` not lowered to the builtin) is an
environment write (`EnvOps.write`, which installs integer bytes), so
it keeps neither identities nor pointer fragments; the guarantee is
for the modelled copies only. A representation-preserving rule for
`memmove` would be a separate addition (keeping its call event, as
PLAN.md's external calls ask), not part of PR 4. So a compare-exchange may fail
against a value copy's unknown bits but not against a representation
copy's, and neither kind of copy turns a known bit into an unknown one. `Ptr` stays in
`Spike/Mem.lean` until decision 52 moves it.

### 5.2 What the identities and bits give

- **Tagged undefined bytes and cas-padding.** A compare-exchange
  compares object representations (7.17.7.4p2; NOTE 1, in p3, gives `memcmp` as the example).
  The comparison (`ReprSame`) chooses one valuation `ν : UndefId → Fin 8
  → Bool` of every identity for the whole operation, extending the
  run's choices for stable identities (section 5.1's `.fill` ones and
  the `.indet` ones main's oracle keeps, whatever their origin: a bit an
  earlier read observed, or a representation copy carried into an
  atomic aggregate, has that value here, so a strong compare-exchange
  does not fail on it alone) and free for the others, makes both
  representations concrete under it, and compares the resulting bytes:
  it may succeed when the representations are equal under some
  valuation and fail when they differ under some valuation, so two
  copies of one unknown bit in two positions cannot match 0 in one and 1
  in the other. A fragment `frag p i` has the bits of byte `i` of `p`'s
  address once placed (as `Mem.intByte` reads it), so a fragment and an
  integer byte with the same bits are the same, and two fragments of one
  pointer at different indices compare by those bytes, not by pointer
  equality. Two equal fragments always have equal bits, so a
  representation copied by a write-back compares equal to its source. A
  fragment's bits come from its block's address: a live block not yet
  placed is placed by the comparison (revealed without exposure, as
  `Mem.RevealMore` places blocks), since the machine's comparison reads
  its actual address; a dead block's fragments use the address it was
  given if it was placed (`blk.addr`, kept after death; not
  `Mem.ptrAddr`, which is `none` for a dead block), and if it never was,
  the valuation `ν` also chooses one address for that block, the same
  for every fragment of it. The representation comparison reads only bits, so it makes no
  scalar use of a dangling pointer valid: scalar compare-exchange keeps
  #165's `AtomicSame`, under which a dead pointer is not compared. Tests cover a fragment against
  an integer byte with its bits, two fragments of one pointer, and a
  copy followed by a partial bit-field write. So a strong compare-exchange over never-written padding may
  fail once, writes the object's bytes, identities included, into
  `*expected` (#165's `CasWriteBack` copies abstract bytes already), and
  a retry over the same locations, with neither representation changed
  in between (no store, foreign call or other thread's write to either),
  compares them the same (an end-to-end semantic test forces the first
  failure, checks the exact write-back and requires the next strong
  compare-exchange to succeed; a control changes one representation
  between the attempts): the one-time spurious failure that
  #149's corollary had to exclude is now in the semantics. This is the
  comparison of atomic aggregates (section 7); scalar compare-exchange
  keeps #165's `AtomicSame` (an indeterminate scalar is not compared).
- **Per-bit determinacy.** A bit-field store into an indeterminate byte
  makes the field's bits determinate and fills the others as above (a
  fresh `.fill` identity for an `.indet` bit, a `.fill` bit keeping its
  own; an indeterminate value stored gives the field's bits a fresh
  one); a bit-field read is determinate when every bit of the field is
  known or `.fill` (the read choosing the `.fill` ones), and otherwise
  wholly indeterminate, as today's `bfVal` makes it (section 6).
  This represents the model choice that gives a partly initialised
  byte's other bits arbitrary determinate values (`fillIndet`,
  `Step.initBFIndet`, `Red.litBFIndet`, `Red.bfAssignIndet`) as `.fill`
  bits, without narrowing it. In particular a value that is not wholly
  determinate, stored into a bit-field (`Red.bfAssignIndet`, reached
  only by a value with an `.indet` bit, since reads choose `.fill`
  bits), gives
  every stored bit a fresh `.fill` identity, its known bits included,
  as today's rule makes the whole field arbitrary. Keeping the known
  bits there would drop outcomes C17 allows. For an uninitialised
  `union { unsigned char c; unsigned u; } v`, after 42 is written to
  representation byte 1 and then `v.c = 1`, copying `v.u` into an
  `unsigned a:16` field may give 1 today. C17 allows that too
  (6.2.6.1p7: the store of `c` may make byte 1 zero), but a
  mask-preserving copy would give only `0x2a01`. That narrowing waits
  for the retirement of the member-store entry ("padding kept by a
  member store") and of the bit-field entry for the copy, in that order
  (section 9). An ordinary read of a byte with any
  indeterminate bit is indeterminate (`intByte` is `none`), as today,
  but PR 4 makes nothing undefined that is defined today. That is one
  proof obligation of PR 4, in its exit criteria (coordinator,
  2026-12-17), not a list of cases: **definedness preservation**, in
  the program-level form of decision 72 ("never less defined than
  main"): for initial states related as before (memories matched where
  today's concrete bits agree with PR 4's known bits and PR 4's unknown
  bits are consistent with them, and reads classified alike: a byte
  today reads as determinate, `.int` among them, is matched only by a PR
  4 byte with no `.indet` bit, its known and `.fill` bits giving the same
  byte, and a byte today reads as indeterminate only by one with an
  `.indet` bit or with today's unknown, so that `return 1 / *p;` through
  `unsigned char *p` at a byte holding 1 today cannot meet an
  uncommitted `.indet` byte in PR 4), if some PR 4 execution goes `wrong` or
  gets stuck, some execution of today's semantics from the related state
  goes `wrong` or gets stuck. There is no trace matching. The relation
  covers the environment's contracts too, since a contract's memory
  predicate (`Contract.pre`, given `Mem.envView`) can inspect stored
  bytes and the memory type changes. The PR 4 contract is not chosen
  independently; it is derived from today's by one fixed construction,
  `Contract.lift C` (stated once, in PR 4, beside the memory relation
  `≈` and its value relation, also written `≈`): `(lift C).pre log
  args' m' ↔ ∃ args m, args ≈ args' ∧ m ≈ m' ∧ C.pre log args m` (with
  `Mem.envView` on both sides), the arguments related jointly with the
  memory, since a structure passed by value reaches `pre` as a `Val.agg`
  whose bytes change type with PR 4; every field that sees neither
  memory nor source values is `C`'s own. `AsmContract.pre`, which also
  receives source values and `Mem.envView`, is lifted the same way. The lemma is stated for `C` and `lift C`, so it cannot
  be met by a weaker PR 4 contract (coordinator, 2026-12-17). So a precondition that
  asks a byte to be indeterminate (`Mem.intByte = none`) holds under PR
  4 wherever a related today memory has that byte indeterminate, though
  PR 4 may know some of its bits, and a failed PR 4 precondition fails
  today in every related memory at the same log, the one today's
  execution has included. The inference is for the same log: PR 4 adds
  no outcome to the log (below), so a PR 4 execution's log, asm and
  foreign responses included, is one today's related execution can
  reach; a later PR that adds an observable outcome must account for the
  logs in its own proof. PR 4 is a
  representation change: filled bits (`UndefSrc.fill`) have one value
  per identity for the run, and copies keep the chosen values, so PR 4
  adds no variation today lacks (a per-use choice would let `if (p->b)
  sink(10 / p->b);` divide by zero where today's fixed fill cannot), and
  the C-SEMANTICS entries for fixed bit-field values stay (section 6).
  It may drop behaviours C17 excludes, and behaviours a named
  more-defined entry already excludes today when PR 4 only carries that
  entry's choice through value reads and copies (amendment to ruling
  (i), coordinator, 2026-12-17). The case that raised it no longer
  arises: in an uninitialised `union { unsigned char c; struct {
  unsigned a:32; } s; } v`, after 42 is written to byte 1 and then `v.c
  = 1`, `out = v.s.a` would have passed c17-9's kept 42 to the
  environment under a mask-preserving bit-field read, but bit-field
  reads and copies keep today's choices (section 6, and the bit-field
  copy above), so `out` stays wholly indeterminate, as today. A row PR
  4 finds under the amendment is tabulated as below, and the entry's
  C-SEMANTICS text is extended to name the propagation. PR 4's
  body tabulates every behaviour it adds or drops relative to today,
  each with its C17 citation: added ones must be ones C17 allows, dropped
  ones ones C17 excludes or ones a named entry already excludes (the row
  citing the entry's anchor and its clause, and the entry's C-SEMANTICS
  text extended to name the value reads and copies it now fixes, so its
  retirement PR knows what it retires), and anything else is a stop; a compiler proof
  (the `Lower`/`Lc` simulations) that a dropped behaviour breaks is
  fixed in PR 4, not avoided by weakening the lemma; that includes an
  outcome dropped under a named entry that compiled code can still
  produce: PR 4 fixes the proof or the code, never by weakening the
  semantics back (coordinator, 2026-12-17), and Correctness.lean's
  statement text stays untouched (coordinator, 2026-12-17). The lemma
  composes with #267's PR 4 (the choice oracle), whose σ_gcc stability
  choice narrows today's choices the same way. The
  rules below are the planned means of meeting it; a case they miss is
  a detail of PR 4's proof unless it shows the lemma cannot hold. The
  load rule: a load of a scalar (where 6.3.2.1p2 applies too, until the
  retirement of section 6's check),
  from bytes whose unknown bits are all `UndefSrc.fill` (bits today's
  rules make determinate, even with no bit of the byte known, as `p->a =
  p->b` into a wholly indeterminate byte leaves, which
  `Red.bfAssignIndet` makes concrete today; an `UndefSrc.indet` bit,
  from allocation or from an ordinary copy of an indeterminate value,
  keeps the uninitialised-read rule, so `*q = *p; out = *q;` for an
  uninitialised `unsigned *p` still has no volatile write, as today;
  "today" is main when PR 4 lands, so PR 4 lands after #267's character-
  read fix if that fix is in main by then, and keeps every rule main
  then has that gives indeterminate or unspecified bytes defined reads,
  not only `indet.charRead`: #267's rule that bytes a member store
  leaves unspecified (`padding.member`, `padding.store`) are readable
  through any type is kept too, so after `u.c = 1` in an otherwise
  unwritten `union { unsigned char c; unsigned i; } u`, `(&u)->i != 0`
  stays defined, PR 4 giving those bytes' `.indet` bits the outcomes
  main's oracle admits there. A character read of a byte with `.indet`
  bits then has exactly the outcomes main's oracle admits for
  `indet.charRead`, drawn through the same `Choice`:
  under σ_gcc one choice per identity, stable for the run (the byte
  chosen at its first read and kept), so `unsigned char a[1]; unsigned
  char *p = &a[0]; return 1 + *p - *p;` returns 1, and under an oracle
  that admits fresh reads (DR 260, DR 451) a fresh value at each read,
  so it may return 0 there as on main; `.fill` identities stay stable
  under every oracle),
  chooses
  the unknown bits at the load, for every scalar type, consistently
  with the known ones and with the values the run has already chosen for
  those identities, and decodes the completed bytes as today's rules
  decode concrete bytes of that type (`Decode`, and `Decode.ptrInts` for
  a pointer: in an uninitialised `union { unsigned a:31; void *p; } u`
  with bytes 4 to 7 zeroed through a character pointer, `u.a = 1; if
  (u.p) ...` decodes the filled bit to one of the two nonzero addresses
  today's `Decode.ptrInts` accepts, and the branch is defined as today); a
  completion today's decoding rejects (an invalid `_Bool`) is undefined
  there as it is today under that fill. The choice is per identity and stable for the run,
  as today's fill fixes the bits once: every load and every use of a
  bit with that identity, the expression's value, a volatile load's
  event (`VolStep.load`, `VolAbi`, also when the result is discarded:
  `(void)*(volatile unsigned char *)p`), share the one value, drawn
  lazily through the run's choice oracle (Open for PR 4, #267). A draw
  is its own step, committed before the rule that consumes it: a fused
  operation (`Red.bfCompound`, a compound assignment to a bit-field)
  then sees one completion, and its failure under that completion is a
  failure (`RedWrong`'s no-reduction premise holds of the committed
  state), as on main, where the earlier `BFWrite` has fixed the bit:
  after `p->a = 1` fills the one-bit `b`, `p->b += INT_MAX` overflows
  when the committed fill is 1, rather than succeeding through the
  other draw. After `p->a = 1` in a `malloc`-backed `struct S { unsigned
  a:1, b:7; }`, `*(unsigned char *)p & 1` is 1, and after `a = 1` in a
  `malloc`-backed `struct { unsigned a:9, b:7; }` copied into a
  `static unsigned short v`, `v & 511` is 1; after `a = 0` in a
  `malloc`-backed `struct { unsigned a:31, b:1; }` copied into a `float
  f`, `f == 0.0f` holds whichever the sign bit is. A scalar compare-exchange
  over such bytes (an `_Atomic unsigned char` against an `expected`
  copied from them) keeps #165's `AtomicSame`: a scalar whose bits are
  all known or `.fill` is completed with the run's fills and decoded
  before that comparison, so a known bit that differs makes it fail and
  the failure writes back, as 7.17.7.4p2 asks, while a scalar with an
  `.indet` bit is indeterminate and reaches `AtomicSame`'s rejection, as
  today; the regression has one of each. Only an aggregate compares
  representations (`ReprSame`, section 7). A bit-field read takes the same stable choice
(section 6).
  Where `none` now means "any byte" at a boundary, it becomes "any byte
  agreeing with the determinate bits": `Mem.ReadOK` (the environment's
  reads), `Mem.AsmOps.read` and `Mem.AsmBadOps.read` (an assembly
  block's memory-operand reads, which have their own `intByte = none`
  case and do not go through `ReadOK`), and `AbiBytes.cons` (aggregate
  ABI transfers) take a mask-aware
  relation, `ByteConcr b w` (each determinate bit of `b` is that bit of
  `w`), the same one `Bridge.ByteRel` uses, so a field written to 1 in a
  partly indeterminate byte is seen as 1 by the environment. The
  `.fill` bits take the run's choices, as everywhere. The `.indet` bits
  are concretised freely, bit by bit, at every boundary, sharing an
  identity or not, as today's `none` byte lets the environment see any
  byte: a correlation the semantics keeps between copies of an
  indeterminate byte is not imposed on the environment, since C17
  (DR 260, DR 451) does not make such copies agree either, and
  imposing it would drop an outcome no named entry covers. So two
  foreign reads of one never-written byte may differ, as today's `Mem.ReadOK`
  lets each return any byte and as C17 allows (3.19.3: an unspecified
  value need not be the same at two reads). Fresh valuations apply only
  where the baseline allows independent observations. A *stable*
  identity is a `.fill` one or an `.indet` one whose value main's oracle
  keeps for the run; it is *boundary-stable* when the baseline also
  correlates it across the boundary: `.fill` ones, and #267's unspecified
  union tails, whose one value C and foreign reads share. Boundary
  stability is read off the baseline in force, observation path by
  path, not fixed here. A never-written byte that σ_gcc keeps stable for
  C reads (`indet.charRead`) is not boundary-stable while `Mem.ReadOK`
  lets a foreign read report another byte, so on today's main foreign
  reads of it stay free; if #267 lands first with its rule that a
  foreign helper's first observation of shared never-written storage
  agrees with later C character reads, that byte is boundary-stable
  for that path, and PR 4 keeps #267's regression in which the foreign
  read comes first (`1 / (foreign_read(p) == *(unsigned char *)p)` gains
  no zero divisor), while an ordinary typed read stays indeterminate. A boundary-stable identity is
  concretised at the boundary with the run's value, drawn there if this is its first observation: `Mem.ReadOK`,
  the assembly reads and `AbiBytes` transfers record the draw as a C
  read does, so a foreign read that is the first to observe such a tail
  and the next C read of it agree, where #267 makes them agree.
- **Room for "unspecified".** 6.2.6.1p6 gives padding unspecified
  values after a member store or a structure assignment (an unspecified
  value is one kind of indeterminate value, 3.19.2, but a character type
  has no trap representation, so a character read of it is defined and
  sees some value). The model therefore gives such a byte a concrete,
  character-readable value of its choice (`PadStore`), not unknown bits. Today a
  whole-value store gives the padding integer bytes of its choice
  (`PadStore`), and a member store keeps the padding's bytes (a "more
  defined" row). Ordinary fresh identities alone are not the way to
  free the latter: without a read policy for unspecified bytes (as
  #267's oracle-kept identities give a union tail, 6.2.6.1p6–p7), they
  would make the padding indeterminate and its character read
  undefined. The PR that frees it lets a member store give the padding
  next to the member arbitrary integer bytes, as `PadStore` does for a
  whole store, so the bytes stay readable; `AByte` needs no case for
  it.

Named costs (in the convention): a `memcpy` of indeterminate bytes, and a
compare-exchange's write-back, may not be dropped or replaced by other
bits, since a later compare-exchange can tell; an ordinary value copy
may relax only the correlation of its unknown bits (they get fresh
identities): it still transfers the known bits of the bytes it copies
(padding follows `PadStore`, as above), and its observable
stores are owed as any store is.

### 5.3 The bridge

`Bridge.ByteRel` relates a `bits` byte to a machine byte by
`ByteConcr` (each determinate bit equal); identities are not related to
machine bytes. That is not enough where the semantics relies on
identities: a committed choice (below), and a compare-exchange of
atomic aggregates (section 7, `ReprSame`), whose comparison reads one
valuation for the whole operation. So PR 4's bridge invariant adds,
per bit, that two bits indeterminate in the semantics with the same
identity and bit index have equal machine bits (the boundaries
concretise `.indet` bits freely, so it is not needed for them, but it
holds there too). It is per bit because a copy followed by
a partial write keeps it, where a per-byte form does not: after copying
a byte whose bits are already `.fill` (its neighbour field written) and
writing a bit-field in one copy, both bytes keep the `.fill` identities
of their untouched bits but differ in the machine in the written ones,
which are determinate in the semantics. (Untouched `.indet` bits get
fresh `.fill` identities at the write, section 5.1, so two copies of a
never-written byte fill independently, as today.) It holds
because the only operations that duplicate an identity are byte copies
the machine makes too. Equality between copies is not enough for
stable bits the run has already committed (`.fill` ones, and the
`.indet` ones main's oracle keeps; an earlier load, foreign read or
comparison chose the value): the invariant also asks every machine
occurrence of a committed stable bit, whatever its origin, including
those only compiled code reads, to equal the run's value, so a later
load, foreign read or compare-exchange matches the machine without
revising the earlier choice. An uncommitted stable bit is committed to
its machine value when the run first draws it (the choice oracle draws lazily,
section 5.2).

## 6. Bit-fields under the new bytes

`BFRead`/`BFWrite` (`BitField.lean`) read and write through `bits`:
`bfVal` takes the bytes' determinate masks. A read of a field whose
unknown bits are all `.fill` takes the run's choice for them, as the
load rule of section 5.2 does, and yields a determinate value, as
today's `BFRead` does after `BFWrite` has filled the byte: so after `p->a
= 1` in a fresh `struct { unsigned a:1, b:1, c:1; }`, `p->c = p->b`
goes through `Red.bfAssign` with a concrete value and `1 / (p->b ==
p->c)` is defined. Bits the baseline makes readable are read by its
rule first: if #267's typed-read fix is in main, bytes a member store
left unspecified are readable through any type, `Mem.BFRead`
included, so after `u.c = 1` in `union { unsigned char c; struct {
unsigned a:32; } s; } u`, `u.s.a != 0` stays defined, its bits drawn as
the oracle draws them. Otherwise a read with an `.indet` bit stays wholly
indeterminate, as today's `bfVal` makes it (`undef`, a value with no
byte payload, so no identities at the read; a store of it, `out =
s.a`, gives `out`'s bytes fresh `.indet` identities as any store of
`undef` does), not a `Val.mixed` with the known bits kept:
for a fresh `struct { unsigned a:32; }` whose low byte alone was
written through `unsigned char *`, `out = s.a` leaves every byte of
`out` indeterminate, and a foreign read of `out` may see any low byte,
as today. C17 makes that value wholly indeterminate (C-SEMANTICS,
*Known imprecisions*: "Bit-field accesses are value-level about
indeterminacy"), so keeping the known byte would drop an outcome C17
allows with no named entry covering it; a precise bit-field read is a
later narrowing PR under the series retirement rule (section 9), with
its own C17 citation (coordinator, 2026-12-17). Where 6.3.2.1p2 applies (an automatic
object that could have been declared `register` and whose address is
never taken), the lvalue conversion itself is undefined, so the read is
to be checked there, not at a later use (a read that is only copied or
discarded is undefined too). PR 4 does not add that check where today's
fill makes the field's bits determinate: after a `goto` skips `struct {
unsigned a:1, b:1; } s;`, `s.a = 1; return s.b;` is defined today for
every fill, and checking it would retire c17-116, which PR 4 keeps
(section 9). The check lands with that entry's retirement PR, at the
lvalue conversion, and the C-SEMANTICS 6.3.2.1p2 annotation stays until
then; otherwise a field of a
type with no trap representation (an `unsigned` field) whose unknown
bits are `UndefSrc.fill` (bits today's rules fill: the field's
neighbours written, `fillIndet`; a field never written since
allocation, `UndefSrc.indet`, keeps today's `Step.condUB`, so `if
(p->b) sink(1);` on an untouched `malloc` block still goes `wrong`) has
an unspecified value, so the use takes its unknown bits from the run's
stable per-identity choice (section 5.1: today's `fillIndet` fixes
them once at the write, so two uses agree, and two volatile stores
`out = p->b` emit the same value) rather than reaching `Step.condUB`: branching on `b`
of a `malloc`-backed `struct S { unsigned a:1, b:1; }` after writing
only `a` takes either branch. A scalar argument or return value is
such a use too: `return p->b;` from a function returning `unsigned`,
or `g(p->b)`, chooses a value consistent with the known bits when the
value crosses the call boundary (the return's `ToAbi`, the argument's
binding), so `Step.retOutUB` never sees a `.mixed` scalar from a
bit-field read (an ordinary wider scalar load can still give one and
reach that check, as today) and `ToAbi` needs no `.mixed` case for it. The choice is made before every passability
check on both paths: an internal return (`Step.retInternal` checks
`Passable`, and `Step.retIndetUB` would reject the mixed value), an
internal call (`CallStep.internal` checks `Passable` before
`BindParams`), a variadic argument (which may never be bound), and the
foreign paths, so an unspecified `unsigned` bit-field value does not
become undefined because of who calls the function. A volatile scalar store
is one too: `out = p->b` for `volatile unsigned out` chooses one
permitted value before `VolStep.store`, and that value is both the
memory write and the event's (`VolAbi` needs no `.mixed` case). PR 4
does not retire the C-SEMANTICS entries that fix a bit-field's unwritten
bits at the write or the copy (c17-26, c17-27, c17-41, c17-115,
c17-116; c17-27 in *Bit-fields* and c17-115 in *Known imprecisions*
describe one choice, `Red.bfAssignIndet`'s, and are retired together,
both references updated): its
filled bits keep one value per identity for the run, copies included,
as today's are, so those "more defined" rows stay. Retiring them, which
makes some programs undefined that are defined today (`if (p->b) sink(10
/ p->b);`), is a later PR of its own under the retirement obligation
(section 9). #217's footprints are untouched (they number bits
already).

## 7. Atomic aggregates (folded)

After PR 4, with typed blocks and `ReprSame`:
- `_Atomic` structures and unions of 1, 2, 4 or 8 bytes, aligned to their
  size, are lock-free (docs/PROFILE.md) and inlined by GCC: the atomic
  rules size the access from the object (`atomicAccessOf` takes the
  `.atomic _ size align` type's size, not the base's scalar chunk), and
  load, store and exchange a `Val.agg`; compare-exchange compares with
  `ReprSame` (section 5.2) over all its bytes, padding included: one
  valuation for the whole operation, not a byte-by-byte comparison, so
  two bytes holding the same unknown bit (copied there by two `memcpy`
  calls) cannot match 0 in one and 1 in the other, and a test requires
  that comparison to fail.
- GCC selects the lowering by size, not alignment: sizes 1, 2, 4 and 8
  are inlined, size 16 calls the sized entry points (`__atomic_load_16`,
  `__atomic_store_16`, `__atomic_exchange_16`,
  `__atomic_compare_exchange_16`, values in registers), and every other
  size the generic ones (`__atomic_load` with the size and an output
  buffer, and so on; `__atomic_load` with size 3 for `_Atomic struct {
  char a[3]; }`), as docs/PROFILE.md distinguishes them. Both inlining
  and the sized helpers assume natural alignment, which an `_Atomic`
  type formed while its structure was incomplete need not have (GCC
  11.5 emits a plain `movq` for a size-8, alignment-4 one, and
  `__atomic_load_16` for a size-16, alignment-4 one). PR 5b's intake
  refuses such under-aligned atomic aggregates, so the compiler follows GCC's
  selection only where its assumption holds; tests compare the
  selection with GCC's on a 3-byte, an aligned 16-byte and a 24-byte
  aggregate. In the C semantics these are the
  same rules as the inline accesses, not environment calls: the
  environment's operations write only integer bytes (`Mem.EnvOps.write`
  installs `.int v`), so a contract could not copy pointer fragments or
  indeterminate identities into `*expected` or an output buffer as
  `CasWriteBack` does. The lowering emits the call, and the bridge
  relates the call's effect to the rule's as it relates an inline
  instruction's, with libatomic's behaviour an assumption of the target
  (docs/PROFILE.md). The pinned frontend, however, already rewrites a
  non-lock-free operation into ordinary helper calls (docs/C-SEMANTICS.md,
  *Atomics*), so no atomic node reaches these rules: PR 5b needs a
  frontend change that keeps a typed atomic node for every size (a
  request to lean-c-frontend, a dependency of PR 5b, which must also
  cover the fallbacks it makes at lock-free sizes, such as a non-constant
  order turning `__atomic_load` into a call; Open for PR 5b), and until it lands
  no parsed program reaches them: non-lock-free atomic aggregates stay
  outside the frontend and the compiler's intake until PR 5b, though a
  typed AST with such a node has its step under PR 5's rules. PR 5 is semantics only: it adds the rules, the layout and the
  comparison, and the intake keeps refusing every atomic aggregate, so
  no accepted input reaches them yet. A follow-up, PR 5b, waits for that
  frontend change and admits the supported subset: atomic aggregates of
  the inlined sizes and the libatomic-lowered ones, the under-aligned
  ones and `volatile` atomic aggregates still refused. PR 5's own
  coverage stops there too: its aggregate access descriptor in
  `AtomicNodeIn` does not admit a volatile atomic aggregate, judged by
  the object, not only the operand's type. `AtomicNodeIn` sees only the
  node and the target, so the exclusion is a shared, state-dependent
  coverage check that both `AtomicStep` and the failure rules
  (`Step.atomicUB`) read: a pointer that resolves to an object that is
  volatile (`VolatileAt` and the known designation, as the volatility
  check reads them) is not covered, while a null, dead or misaligned
  pointer to a covered type is and still reaches the failure rule; a
  cast-away-volatile `expected` keeps its own rule (6.7.3p6). So neither
  `atomic_load(&a)` nor `atomic_load((_Atomic(struct S) *)(void *)&a)`
  for a `volatile _Atomic(struct S) a` has a step (the aggregate
  extension of c17-8's cast-away case is thereby outside the semantics
  rather than a silent access, and the intake keeps refusing it),
  which is outside the semantics, not `Step.atomicVolUB`'s `wrong`, since
  `AtomicVolStep` needs a `VolAbi` for the loaded `Val.agg` and `VolAbi`
  has no aggregate case; aggregate volatile events would lift it. A volatile
  atomic access is a `.vol` event (`AtomicVolStep`), and the helper
  transition is silent, so admitting volatile ones needs their events
  matched apart from the helper call; that is left to a later PR and
  does not reopen Q6. PR 5b lowers them (inline instructions, and the
  helper calls the lowering then emits itself) and is the PR that
  introduces those calls. The target needs its own
  mechanism too: an ordinary call is an `extCall` event in the target
  semantics (`Open.Step.extCall`), compared with the source trace by
  `RefinesStatement`, and its ABI boundary has one integer result slot
  in `rax`, so it can express neither a silent source operation nor
  `__atomic_load_16`'s `rdx:rax` result. The plan is a private target
  transition for calls to libatomic's entry points: no event, the
  helper's specified effect on memory and registers (both ABIs), an
  assumption about libatomic recorded with the target's (docs/PROFILE.md).
  Whether that fits PLAN.md's rule that external calls are matched by
  their events was Q6: ruled (a), coordinator, 2026-12-17. The calls
  are a private, silent target transition, not PLAN.md external calls,
  and the correctness of the libatomic implementation is a trust
  assumption, which PR 5b, the PR that introduces the calls, adds to
  docs/TRUST.md's list (as for CFI, 63:a).
- The source layout and the redex coverage change with the rules, apart
  from the compiler's intake: `objSize` and `objAlign` of an
  `.atomic _ size align` type take the frontend's size and alignment
  (as `layoutSize` does) when the non-atomic type is complete, so an
  atomic aggregate's block is allocated; the frontend's size 0 for an
  incomplete one (`struct S; extern _Atomic(struct S) x;`) is a
  sentinel, not an extent, so `objSize` keeps it incomplete (`none`)
  and the layout comes from a compatible completed declaration where a
  unit has one (6.2.7p2), as for any incomplete type (section 4.5), so
  `DeclTypeOK` and `InitBlock.objEnv` never see a zero-sized block; a
  test uses `&x` in one unit with `S` completed in another,
  and `AtomicNodeIn` takes an aggregate access descriptor (size,
  alignment, the non-atomic type) for both the atomic object and the
  non-atomic `expected` buffer, in place of its scalar access checks.
  `atomicScalarOk` stays the compiler intake's restriction.
  Initialisation is no atomic operation (7.17.2.1) and goes through the
  base layout: in
  PR 5, `Step.initAggV` accepts an `.atomic` whose non-atomic type is a
  `.composite` (`_Atomic(struct S) a = seed;`), and `subobject`
  traverses `.atomic` as the frontend's `WellTyped.pathType` does, so a
  brace initialiser reaches the members (Open for PR 5). The aggregate
  prefill comes with it: `Step.initAgg`, gated today by `holdsComp`,
  which excludes `.atomic`, also takes an `.atomic` whose non-atomic type
  is a `.composite`, so `_Atomic(struct S) a = {1, 2}` for `struct S {
  unsigned char c; int n; }` has padding byte 1 zeroed and readable
  through `((unsigned char *)&a)[1]` (6.2.6.1p6), whether or not #267's
  read fix is in main.
- A member access of an atomic structure or union is undefined
  (6.5.2.3p5), judged by the object, not only the lvalue's type, and
  only at an access (3.1: a read or a modification), not at the
  designation: `Red.member` marks the member lvalue it forms when its
  base is a known designation of atomic aggregate type (a member path
  from a declared object, `o.m.a` for a non-atomic `o.m` whose first
  member `a` is an `_Atomic(struct S)`, so `o.m.a.x` is marked although
  the non-atomic `o` and `m` share `a`'s offset), when its base, of lost
  designation, passes the test below, or when its base is itself marked (so the mark follows
  the direct designation chain: `a.inner.x` for an atomic `a` is marked
  though `inner` is an ordinary structure at a nonzero offset), the loads, stores and bit-field reads and
  writes of a marked lvalue have a `RedUB` rule (the bit-field
  designator path, `BFAt` and the bit-field redex rules, which
  `((struct S *)&a)->x` takes when `x` is a bit-field, carry the same
  mark), and `Red.addrOf` drops the mark, so `(void)&a.x` for
  `_Atomic(struct S) a` is defined. Array decay drops it too: a pointer
  carries no designation, and the decay is no access, so for `struct S
  { int x[1]; }` the read `a.x[0]` (decay, pointer arithmetic,
  dereference) is not rejected. That is more defined than C17
  (6.5.2.3p5), named under the convention, as for the lost designations
  below: it forbids discarding the path of such an element access of an
  atomic aggregate's array member, until decision 52's designated
  subobject carries the restriction through the decay. The test passes when there is at least one
  declared subobject at the base's offset and every one is an atomic
  aggregate; where the storage has none there (untyped storage) it
  fails: the lvalue's type is no proof of the object's atomicity, since
  after `*p = (struct S){1}` through a non-atomic `struct S *p` into
  allocated storage the effective type is the non-atomic `struct S`
  (6.5p6) and `((_Atomic(struct S) *)p)->x` accesses no member of an
  atomic object (it is left defined, with the gap below); the
  designator's type does not override a
  known non-atomic object, so `((_Atomic(struct S) *)&s)->x` for an
  ordinary, suitably aligned `struct S { int x; } s` is not this
  undefined behaviour (an effective-type check is separate), and
  `p->x = 1` through a non-atomic `struct S *p` into an untyped `malloc`
  block stays defined, while `((struct S *)&a)->x` for `_Atomic(struct S) a` is
  undefined whatever the profile's `aliasing`. The base's member path
  does not survive to the access (`Red.member`, `Red.addrOf` and
  `Red.deref` pass a location and a footprint only), so in `union U {
  _Atomic(struct S) a; struct S s; } u` the rule cannot tell
  `((struct S *)&u.a)->x` (undefined) from `u.s.x` (defined) and accepts
  both: more defined, named under the convention, until decision 52's
  designated subobject tells them apart. Allocated storage is a
  separate gap: after `*p = (struct S){1}` through an `_Atomic(struct
  S) *p` into a `malloc` block, the stored type is the effective type
  for later reads (6.5p6), so `((struct S *)p)->x` is undefined
  (6.5.2.3p5), but the block is untyped and has no subobjects, so the
  test accepts it. A designated subobject does not close this; it needs
  the effective type a store gives allocated storage, which PR 3's
  tags leave unset (more defined, named under the convention, until
  effective-type tags are tracked for allocated storage; Open for PR
  5). A character access to the representation is not a member
  access and stays defined.
- `AggsLaidOut` checks the non-atomic type (`t.nonAtomic = .composite c →
  LaidOut …`), closing #165 round 20's `retOutUB` gap; that needs the
  progress invariant to know `LaidOut` of atomic aggregate parameters,
  which the intake (refusing them) gives trivially.
- A size and `AggsLaidOut` do not bind a parameter: `BindParams.consAgg`
  asks the declared type itself to be `.composite`, and `BindParams.cons`
  cannot store a `Val.agg`, so a valid call of `int f(_Atomic(struct S)
  x)` would still be `Step.callUB` (C-SEMANTICS, *Spurious undefined
  behaviour for atomic structure or union parameters*). PR 5 binds such
  a parameter through the base layout (`consAgg` on `t.nonAtomic`, the
  argument's bytes as for the structure), and the same for a return,
  which fixes internal calls only: since #284 a callback into such a
  definition is `callInUncovered` (`DefCovered` excludes the
  aggregate's non-atomic base type), and binding does not make it
  executable, so callbacks stay uncovered until the aggregate ABI
  dependency below lands; PR 5b admits by-value atomic
  aggregate parameters and returns only with that binding, otherwise the
  intake keeps refusing them (`slice.type`). In a foreign signature
  binding is not enough: a foreign call taking a 24-byte
  `_Atomic(struct S)` by value needs the aggregate calling convention,
  which `Target.X64.Open.abiSlot` excludes and `Target.Abi.abiTy`
  rejects (`AbiVal.agg`), and the private libatomic transition covers no
  ordinary call; PR 5b keeps by-value atomic aggregates in foreign
  signatures (called external declarations and definitions the
  environment calls) refused until aggregate ABI matching exists, a
  dependency of admitting them. Internal signatures need lowering too:
  `Lower.sigOf?` takes each parameter and result type from the
  scalar-only `styOf?`, and `Lower.func` binds the lowered parameters
  from it, so even a `static` function taking `_Atomic(struct S)` by
  value is not lowerable (no by-value aggregate is, atomic or not:
  `sigOf?` fails on any aggregate). PR 5b admits internal by-value
  atomic aggregate parameters and returns only if it also adds
  aggregate call and return lowering for them, and otherwise keeps them
  refused.
- In PR 5 the intake keeps refusing atomic aggregates and
  `atomicScalarOk` stays; PR 5b relaxes it to the subset above.

## 8. Room left for what comes later

- **Decision 52 (subobject provenance).** `Ptr.blk b off (sub : Extent)`
  narrows to the designated subobject. An extent alone does not
  designate one: `Leaf` has no member path (section 4.4), and in `union
  { const int c; int i; } u` the members `u.c` and `u.i` have the same
  extent, so decision 52 must carry a designation that tells
  overlapping members apart (a member path, or an index into the layout
  witnesses) and selects the corresponding layout witness. The layout
  relation that maps such a designation to its extent and type will
  live in `Layout.lean` and be shared with `Leaf`. With the designated
  subobject known, `ConstAt`/`VolatileAt` of an access become the
  attributes of the designated leaf rather than of every leaf, which
  removes section 4.3's two "more defined" cases. It does not remove a
  third: a byte copy of a whole union (`memcpy(dst, &u, sizeof u)` for
  section 4.3's `union U { unsigned char c; volatile unsigned char v[2];
  }`) designates the union whichever member was last stored, so the
  byte beyond `c` reads as unspecified after a store of `.c` and as a
  byte of the volatile `.v` after a store of `.v`, and neither the
  designation nor the layout tells the two apart. The copy stays
  defined after either store, more defined than C17 (6.7.3p6), named
  under the convention, until the semantics records which member a
  union last stored (Open after decision 52). Such a record is set only
  by a member store that names the member; a whole-union assignment, a
  byte copy or a foreign write leaves the alternative unknown (or
  transfers a known one), and an unknown alternative keeps today's
  defined reading, so the record never makes the copy wrong where the
  stored member is not known; `ty` is what 52 needs
  to widen a pointer back to the whole object.
- **#217's bit-field/character interim rule.** With 52's designated
  subobject, a character access is a view of a bit-field's representation
  exactly when it designates a byte of the enclosing object rather than a
  declared member. #217's rules have no check that could take that
  answer: `bfTouch` places a field's touches above every byte offset, so
  `Touch.Same` never relates a character access to the field's bits,
  `Touch.repr` or not. Decision 52 must add one: a conflict between a
  character view of the representation (known from the pointer) and an
  unsequenced access to a field whose bits the viewed byte holds, when
  at least one of the two modifies, as `Conflict` asks today (6.5p2:
  `((unsigned char *)&s)[0] + s.a`, two reads, is defined); the tests
  cover read/read and both directions of read/write.
- **Strict aliasing.** `Aliasing.effective` adds one premise to every
  access, loads and stores (section 4.4, *Effective type*), except a
  non-character store into storage with no declared type that does not
  match its tags, which retags the bytes it writes (6.5p6; a `float`
  then an `int` stored through `malloc`'s pointer is defined), and
  except a character access (6.5p7: `((unsigned char *)&s)[1]` reads a
  padding byte that no subobject covers) and an access to bytes with no
  tags (storage with no declared type and no effective type yet, as
  after `memset(p, 0, sizeof(int))`, where `*(int *)p` is defined): the
  access as a whole matches one `Sub` witness of the declared type or
  of the tags of one object, or, run by run, each run of tags is checked
  against every leaf of the accessed type that it overlaps, under one
  coherent selection of union alternatives, as section 4.4 has it (so
  `struct S copy = *p` after separate stores to `p->a` and `p->b` is
  defined, and a `float[2]` copied into allocated storage with an `int`
  stored at byte 8 reads as `struct { float a, b; int c; }`, the first
  run spanning two `float` leaves, while with `int b` it does not).
- **`restrict`.** Based-on tracking rides on 52's provenance; the
  profile field is there. Provenance alone is not 6.7.3.1p3's relation:
  a value can be based on `P` by being selected using `P` (with
  distinct arrays `a` and `b` and `p == a`, `int *q = p == a ? a : b;
  *p = 1; *q = 2;` gives `q` a value based on `p`, since repointing `p`
  to a copy of `a` would change it, though the value comes from `a`).
  A dependency edge is not enough to establish the relation either:
  for a non-null restricted `p`, `int *q = p ? &g : &h; *q = 1; return
  g;` is defined, since repointing `p` to a copy of its pointee leaves
  `q` unchanged. So the enforcing PR treats a value computed under a
  control or data dependency on `P` (other than by pointer arithmetic
  and the operations 6.7.3.1p3 counts directly) as of unknown relation
  (section 3.2), unless it can show that repointing `P` changes it:
  neither example above is rejected as it stands. In the first, the
  uncertainty covers only the access through `q`: `*p = 1` is a known
  access based on `p` that modifies `a[0]`, so `p`'s obligation stands,
  and appending `return a[0];` (an access by name, not based on `p`)
  makes it a violation (6.7.3.1p4), which the enforcing PR tests; the
  second sets up none, having no known access based on `p`.
- **FP contraction, loop termination, wrapping.** Rules read
  `L.profile u`; nothing in memory changes. For contraction the unit's
  field is only the default: C17 7.12.2 lets a lexical `#pragma STDC
  FP_CONTRACT OFF` (or `ON`) override it in its scope, so the rule that
  adds `FpContract.within` also reads the pragma state the frontend
  records for each expression and resolves it to one effective setting
  (7.12.2), one precedence for every case: an explicit
  `-ffp-contract=off` disables contraction whatever the pragmas say (as
  GCC's flag does); otherwise an in-scope `ON` or `OFF` decides; and
  `DEFAULT`, or no pragma, takes the unit's implementation-defined
  default. So the pragmas override the default, never the explicit
  `off`: an `ON` in a unit whose default is off permits contraction
  there, and an `ON` in a unit compiled with explicit `off` does not.
  The field that adds `within` tells the explicit `off` from the
  default. The pinned frontend records no such state today (its
  `stdcPragma` accepts `FP_CONTRACT` without setting any per-expression
  state), and static initialisers are folded before any runtime rule
  sees their operations (6.6p11): recording the state, and honouring
  it at startup, are frontend dependencies of that PR, which settles
  both. PR 2's `.off` and the Q5 flag ruling are unchanged.

## 9. Migration order, PRs, and what breaks

Each PR is "TRUSTED", semantics first where it adds rules (the intake
keeps refusing what is not yet compiled), with its own Codex rounds,
mutants for the rules it adds or changes, and the full gate once on its
final head.

| PR | Content | Waits for | Proof impact (estimate) |
|---|---|---|---|
| 1 | the convention, applied to every entry; *The profile and its costs* table | approval | none (docs only) |
| 2 | `C.Profile`, `Linked.profile : Nat → Profile` (no `WF` conjunct), `Opts.profile`, the driver's classification, **the Correctness.lean `srcOf` change** under "Statement change (needs Kim)" at the top of its body | approval; Kim, for the statement | small: every `C.Linked` and `Opts` literal (about 170 sites, nearly all tests), `srcOf`, `Linked.link`; five lowering lemmas generalised over the profile; statement-deps goldens |
| 3 | `Layout.lean` (moves, no renames); `ObjType`, `Block.ty`, `Block.eff`, `BlockKind` keeping `mergeable` if strings PR-A has introduced it (PR 3 does not introduce mergeable storage itself); `Leaf` and the attributes; writability per byte; volatility per byte (replacing #162's ranges if it has landed); inherited qualifiers in initialisation; IR slots carry `ty` | approval (#165 and #162, merged, are its baseline) | medium: about 90 lines in 22 proof files that use `isWritable`, `BlockKind`, `localKind`, `objKind`, `.object true/false` (Bridge `Access`, `Lemmas`, `StepWait`, `SlotLemmas`, `LiveOwner`, `EnvLemmas`; Proof `Lower/ScopeObjs`, `SimAlloc`, `Activation`, `CStep/Mem`, `CStep/Alloc`; `Main/StartBlocks`, `StartMem`, `DataImage`), mostly replacing a Boolean by the per-byte predicate with the same proof; the two IR semantics and lowering (slot types copied, so the C/IR memory equality still holds); about 300 mechanical edits in the semantic tests (`Mem.alloc` arity, block literals). The risky spot is the lowering simulation of stores, which today matches `isWritable` of equal blocks; with equal `ty` it matches `WritableAt` the same way |
| 4 | `C/Bytes.lean`: `UndefId`, the new `AByte`, `Mem.undefNext`; `encode`/`Decode`/`intByte`/`intAByte`; fresh identities on value stores; per-bit determinacy in `BitField.lean` and the bit-field initialisation rules; `ReprSame` | PR 3 | medium: `.undef` appears about 200 times (about 130 in tests; the rest in `CStep/Mem`, `Lower/ExprOwn`, `Linearise/Sim`, `Progress/Pres`, both IR semantics, `Bridge/Rel`, `Bridge/Lemmas`, `Main/StartMem`); `Bridge.ByteRel` one new case; the C/IR memory equality needs both to advance `undefNext` alike, which they do while every C store is one IR store (an optimisation that splits or drops stores will need the memory relation up to renaming of identities, which it needs anyway for placements). The spike is untouched |
| 5 | atomic aggregates in the semantics (section 7) and the CAS-over-padding corollary in CONCURRENCY.md; the intake still refuses them | PR 4 | medium: new rules (refused by the intake), `AggsLaidOut` with `nonAtomic` and its progress lemma (`Proof/Progress/Expr.lean`) |
| 5b | admitting the supported atomic aggregates (section 7): their lowering, inline or to libatomic's entry points, the silent target transition, and libatomic's correctness in docs/TRUST.md | PR 5; a lean-c-frontend change keeping a typed atomic node for non-lock-free operations (section 7); a targeted refusal of the folded `__atomic_is_lock_free` before elaboration, or the frontend keeping its operand's evaluation, and typed nodes or a targeted refusal for the frontend's call fallbacks at lock-free sizes (Open for PR 5b) | medium: the lowering of the new rules and its simulation, the target transition |

**Retiring a more-defined entry** (coordinator, 2026-12-17, under
decision 51:a, "the profile has today's choices only; rules enforced
later, one PR each"). Enforcing a rule is retiring a *More defined than
C17* entry, so it is authorised; decision 72's "never less defined than
main" guards against accidental weakening only. Each retirement is its
own later PR, scoped to one named C-SEMANTICS entry. Its obligation is
Safe today ⇒ Safe after the PR, in PR 4's program-level form (section
5.2: if some execution after the PR goes `wrong` or gets stuck, some
execution today does; `Sem.Safe` alone excludes only `.ub`, so the stuck
case is stated, and a retirement that removes the only step of a
defined expression is a stop), except for new `wrong` executions that carry that entry's C17 clause and anchor, each
listed in the PR's table; any other new `wrong` is a stop. This holds
for every later entry, the retirement of c17-26, c17-27 with c17-115 (one choice), c17-41 and
c17-116 (fixed bit-field values) included.

PR 1 and PR 2 have landed. PRs 3 and 4 are the shared-definition
restructurings, ported against main, where #165, #212, #217 and #229
have landed: #229's `PendStore` holds `AByte`s and fires a store, and
#212's initialisation rules call `Initialise` and the new volatile
initialisation writes, so both are updated in place; #217's footprints
are untouched. Each merges main once before its gate, and tells the
coordinator which in-flight branches need a mechanical update.

### Open for the implementing PRs

Implementation-level detail for PRs 3 to 5 is deferred to those PRs'
reviews by design (coordinator, 2026-12-17): sections 4 to 7 fix the
design, and each implementing PR settles the items below against the
code, where its review can check them.

**Open for PR 3** (typed blocks):
- the zero-length `memcpy` check's designation cases (section 4.4) and
  the interim when designation is lost;
- `Step.initAgg`'s prefill and its lowering (`C.initPre`,
  `Lower.initPreL`, `SimStmtMain`'s matching), byte-granular in PR 3;
- the event representation of a volatile aggregate store (`Event.vol`
  takes an `AbiVal` and `VolAbi` has no aggregate case: an aggregate
  volatile conversion, or the whole-value stores deferred, named);
- `initZeroSplit` over structures and unions with volatile members;
- the direct writers' migration to `WritableAt` and `EnvBadOps`;
- incomplete arrays of environment objects laid out over the block's size with their element type (the opaque fallback for incomplete structures and unions is out of PR 3's scope: linking refuses them, `DeclTypeOK`).

**Open for PR 4** (bytes):
- the per-bit prefill mask for `Step.initAgg` and `Red.litStartAgg`;
- when a dead, never-placed block's address used by `ReprSame` becomes
  fixed (recorded when first observable, consistent with
  `Mem.Consistent`), so that two comparisons of its fragments agree (a
  partial write gives a dead fragment's untouched bits fresh `.fill`
  identities, section 5.1, so this concerns only whole fragments);
- mask-preserving `Decode` and `encode`, and fresh identities at every
  direct reset;
- PR 4's valuations are drawn through #267's `Choice`, read
  antitonically (#267, the choice oracle);
- the order with #267's read fixes (`indet.charRead`, and the typed
  reads of bytes a member store leaves unspecified): PR 4 keeps
  whatever main's rules for reads of indeterminate or unspecified bytes
  are when PR 4 lands, with the outcomes main's oracle admits (section
  5.2);
- the cases found in review where the planned rules would make a
  defined execution undefined, each a detail of the definedness
  preservation proof (the PR 4 checklist).

**Exit criteria for PR 4**: definedness preservation (section 5.2),
proved.

**Open for the PR that enforces 6.5p7**: the copy's source designation
for the tags, the character-wise copy, the access-object selection
where designation is known.

**Open for PR 5** (atomic aggregates):
- the atomic member check on the bit-field path (`BFAt`);
- non-atomic initialisation through the base layout (`Step.initAggV` on
  an `.atomic` composite, `subobject` through `.atomic`);
- the atomic member check for allocated storage, which needs the
  effective type an atomic aggregate store gives an untyped block
  (6.5p6; section 7), so it depends on
  effective-type tags being tracked there;
- the aggregate access descriptor in `AtomicNodeIn`.

**Open for PR 5b** (admitting them):
- how the link binds the silent helper transition to the compiler's
  generated call sites and to the assumed libatomic (a source call
  naming the same entry point keeps its call event; a link that
  supplies another definition does not get libatomic's modelled
  effects), consistent with PLAN.md's link rules;
- the frontend change keeping typed atomic nodes;
- lifting the driver's blanket `.atomics` refusal (`frontendProfile`,
  Driver/Frontend.lean) removes the only guard of the folded
  `__atomic_is_lock_free` that drops its argument's side effect
  (C-SEMANTICS c17-69; `Slice.check` accepts the folded AST). PR 5b
  depends on keeping a targeted refusal of that builtin before
  elaboration, or on the frontend preserving the operand's evaluation;
  a test of the blanket refusal does not protect the new intake;
- the generic `__atomic_compare_exchange` at sizes other than 1, 2, 4,
  8 and 16: the pinned frontend discards the evaluation of its `weak`
  operand there (`CFrontend/Elab/Body.lean`), so admitting a 24-byte
  aggregate's call with `weak = (n++, 0)` would leave `n` unchanged, and
  no AST check after elaboration sees the dropped operand. PR 5b
  depends on the frontend preserving that evaluation, or on a refusal of
  the form before elaboration, as for the folded lock-free query;
- the frontend's call fallbacks at lock-free sizes too: with a
  non-constant order, `__atomic_load(p, out, order)` on a naturally
  aligned four-byte aggregate becomes an ordinary `__atomic_load` call
  (docs/C-SEMANTICS.md, *Atomics*), which would pass the AST atomic
  check and keep an external call event instead of the silent atomic
  step; PR 5b needs typed nodes for these too, or a targeted refusal of
  the fallback, without changing how a genuine source call is treated;
- GCC's buffer forms: with a constant order, `__atomic_load(&a, &out,
  order)` on a naturally aligned four-byte aggregate with padding
  becomes an ordinary assignment from a typed atomic load, and
  `Red.assignAgg`'s `PadStore` may change padding the buffer operation
  copies; PR 5b requires a representation-preserving buffer operation
  for these forms, or keeps them out of its intake until the frontend
  tells them apart;
- the lock-free queries the frontend does not fold (a three-byte atomic
  aggregate's `__atomic_is_lock_free` becomes an ordinary call under
  `Contract.any`, docs/C-SEMANTICS.md, *Atomics*), whose repeated
  results could differ, against 7.17.5.1p3: PR 5b keeps a targeted
  refusal covering them, or models them, whichever option it takes for
  the folded query; a model keeps the two forms apart: C17's typed
  `atomic_is_lock_free` has one fixed answer per type (7.17.5.1p3), and
  GNU's `__atomic_is_lock_free(size, ptr)` takes the size and the address
  as inputs (x86-64 libatomic can answer differently for a three-byte
  range inside a machine word and one crossing its boundary).

**Open after decision 52**: a record of the member a union last
stored, so a whole-union byte copy can tell an unspecified byte from a
byte of an active volatile member (section 8).

**Blocking refusal follow-ups** (decision 72: a part of an inventory
entry less defined than C17 with no tested intake refusal):
- a driver test that `lean-cc` refuses `__atomic_is_lock_free` in
  source before elaboration (`frontendProfile` without atomics), for
  c17-69's folded lock-free query; blocking, in the decision-72 audit
  PR (#279, open), whose branch has it as
  `tests/intake/reject/atomic-lock-free.c` (a side-effecting operand,
  refused by `profile.atomics` before elaboration); it lands with #279,
  and PR 5b keeps a distinct test of whatever replaces the blanket
  refusal.

**Open for the inventory** (docs/C-SEMANTICS.md's annotations and
cost table): complete the inventory with a mechanical check where
possible. Review cannot make it complete; cases found later where the
semantics is more defined than C17 are added in batches, without a
review cycle of their own (coordinator, 2026-12-17).

### Other in-flight work on `Mem`

The abi-match task (decision 50:b) removes `Mem.vaSlots`, `Mem.vaLive`
and the System V `va_list` layout. This task never touches them. PR 3
changes `Block` and `Mem.alloc`, not `Mem`'s fields; PR 4 adds one `Mem`
field (`undefNext`), so it and abi-match both edit `Mem`'s structure and
`Mem.empty` (a textual conflict only), and PR 4's new `AByte` reaches
`Varargs.lean`'s byte code (`vaListBytes`) mechanically, which abi-match
deletes; whichever lands second resolves it.

## 10. Questions for the coordinator

Rulings (coordinator, 2026-12-17): Q1 (a); Q2 a `BlockKind.mergeable`
constructor, literal types kept faithful (section 4.2); Q3 (b), the
`eff` field only; Q4 per unit; Q5 (b), accept both flags as refinements
(section 3.3). The questions as asked:

- **Q1. #162 and typed blocks.** (a) #162 lands first with its
  `Block.volatile` ranges; PR 3 replaces them with `VolatileAt` and fixes
  its three over-strict cases (recommended if #162 is close to merging:
  its rules and tests stay, only their premise changes). (b) #162 waits
  and rebases onto PR 3, dropping `volRanges` (less total churn if #162
  still has several rounds to go).
- **Q2. Strings PR-A and mergeability.** Ask the PR-A agent to add
  `BlockKind.object (mergeable : Bool)` (or a `mergeable` field) rather
  than encode literals through `object`; PR 3 then gives literal
  blocks the type `const char[N]` and drops the writable flag. If PR-A
  lands after PR 3, it adds the field to the new `BlockKind` directly.
  Recommendation: tell PR-A now.
- **Q3. The effective-type tags.** (a) Maintain `Block.eff` from PR 3 on,
  unenforced (recommended: the brief asks for it, and maintaining it costs
  the lvalue type at the 18 store sites); (b) add only the field, set to
  `none` and not maintained, until strict aliasing is enforced (cheaper,
  but a field that is never right until then).
- **Q4. Profile granularity.** Per unit (recommended, as GCC's flags are)
  or one per link.
- **Q6 (ruled (a), coordinator, 2026-12-17; concurrency rulings are the coordinator's).** Are calls to
  libatomic's entry points that the compiler emits for non-lock-free
  atomics "external calls" in PLAN.md's sense (matched by `extCall`
  events)? (a) No: they are the implementation of source atomic
  operations, so the target gets a private, silent transition for them,
  with libatomic's behaviour a target assumption (recommended: the source
  operation has no event, and C17 gives these operations no observable
  call). (b) Yes: the source semantics gets an event for each atomic
  aggregate operation, so the traces match, at the cost of events C17
  does not have. Not needed before PR 5b.
- **Q5. Flags that a supported profile refines.** `-ffp-contract=fast` and
  `-ffinite-loops` request less defined semantics than the one lean-cc
  implements, so accepting them would be sound. (a) Keep today's
  verdicts (recommended for this task: no driver behaviour changes);
  (b) accept them as refinements in PR 2.
