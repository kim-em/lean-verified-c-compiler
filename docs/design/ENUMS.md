# Native enumerated types: design

Status: **design note, before any Lean** (ledger 188, block D, option a:
native enums). Written 21 Dec 2026 against origin/main `41d45639e` and
the pinned lean-c-frontend `d4fe3bf7`. Nothing here is implemented yet.
The coordinator's rulings on its three questions are in section 11.

Inputs: `.decisions/resolved/188-guarantee-digest-185-revised.md` (block
D), the block-D review of digest 185, issues #987 and #416 (with its two
survey comments), PLAN.md, docs/TRUST.md, docs/C-SEMANTICS.md (every
`enum` passage), the tracker's `enums-abi` row, and the C17 draft
(N2176): 6.2.5p17, 6.2.6.1p5, 6.2.7p1–p2, 6.3.1.1, 6.3.1.3, 6.3.1.4,
6.3.2.1p2, 6.5p7, 6.5.2.2p9, 6.7.2.1p5, 6.7.2.2, 7.16.1.1p2.

## 1. Where main is today

The premise of block D needs one correction first. **On main, nothing
erases enums.** `Program.eraseEnums` is in the pinned frontend, but only
its CLI calls it, behind `--erase-enums`, which is off by default
(`LeanCFrontend/Cli.lean`). lean-cc calls `Elab.elaborate` and never
calls `eraseEnums` (`Driver/Frontend.lean`; no `.lean` file of this
repository names it). The erasure plan (ledger log, 20 Dec: Q1 E1a/E2)
never landed. So the guarantee does not start after a change of meaning
today. Instead **enums are refused**: `CType.slice?` has no `.enum` arm
(`slice.type`, `slice.conv`), and members of enumerated type are refused
by `Slice.memberOk`, `checkLinkReach` and `Driver.CLinkCheck.enumOK`.
Option a is therefore not a replacement of an erasure. It is the first
admission of enums, done natively.

The semantics already knows enumerated types in several places:

- **Compatibility.** `tyCompatIn` with `Linked.enumRel`: distinct entries
  of one unit are distinct types; across units, entries match by tag and
  constants (`enumMatch`); an enum is compatible with its compatible
  integer type. `Linked.WF.sameObjType` and `sameFunType` use it. So
  6.2.7p2 is checked at the link. The call rules use `Linked.CompatTy`,
  so a call through an incompatible function type has no step
  (6.5.2.2p9).
- **The ABI boundary.** `ToAbi.enum`, `OfAbi.enum` and
  `ToAbiRet.missingEnum` (Value.lean, Step.lean), `byValComplete`, and
  `DefCovered`'s complete enumerated results.
- **Floating conversions.** `Red.convEnumFlt` and `RedUB.enumFlt`
  (EnumFloat.lean), through `enumFltConvTys`.
- **Sizes, in two ad hoc places.** `typedSize` (Layout.lean) and
  `nameSize` (Expr.lean) each have their own `.enum` arm. `InitBlock.objEnv`
  and `StartMem.envTyDecl` choose the declared type by `typedSize`, but
  size the block by `objSize`, which has no enum arm. That split is #987.

What is missing (#416's survey, still accurate):

- `scalarSize`, `scalarAlign`, `objSize`, `objAlign` and `layoutSize`
  have no `.enum` arm. So `Linked.WF.defTypes` and `initOK` fail for an
  enum global, and `InitBlock.objEnv` leaves the block size of
  `extern enum E a[4];` unconstrained (#987, `c17-168`).
- `chunkOf` and `accessOf` have no `.enum` arm, so no rule loads or
  stores an enumerated object.
- `Conv.int` and `ConvInSlice` cover `.int` types only. So enum-to-integer,
  integer-to-enum and enum-to-enum conversions, and an enum's promotions,
  have no rule.
- `Red.incDec` asks for `l.ty.ty = .int kl`.
- `BindParams` cannot bind an enumerated parameter. Hence the
  `EnumParams` and `IntEnumCall` guards in Step.lean.
- `vaClass`, `vaWords` (`va_arg(ap, enum E)`), the atomic arms of
  `chunkOf`, and the bit-field rules have no enum case.

## 2. Decisions at a glance

1. **The unit's enum table is an explicit argument** of the layout and
   access functions, beside the target and the composite table, as
   `objSize T cs` takes `cs` and `ToAbi T cs es` takes `es` today.
   (Section 3.1; the alternative is section 3.2.)
2. **One enum-aware layout query.** `objSize`/`objAlign` gain `es` and a
   `.enum` arm. The private arms in `typedSize` and `nameSize` go; they
   defer to it. `Linked.WF`, `InitBlock`, startup,
   the image interface, `Typed` and `Bounds` all use it. This fixes #987.
3. **An enum is accessed with its compatible type's chunk.** A one-byte
   enum (GCC `packed`) gets `.int 1 s`, and with it the character-read
   rules. Section 3.4 explains why that is C17's meaning, not an extra
   privilege.
4. **Conversions see through enums by the table `Conv` already has.**
   `Conv T P` takes the unit's `Program`. Its integer and floating arms
   use `intKindIn P.enums t` (`.int k` gives `k`; a complete `.enum e`
   gives its compatible kind) instead of `t = .int k`. `convEnumFlt`,
   `RedUB.enumFlt`, `enumFltConvTys` and EnumFloat.lean are deleted
   (greenfield: no second route).
5. **Enum identity stays where C17 uses it.** That is `tyCompatIn`
   (calls, links, `va_arg` later) and the declared type of every block
   (`Block.ty`). Nothing in the trusted path replaces a type.
6. **The slice classifies a complete enum by its compatible type**
   (`Ty.int k`). `Ty` is the intake's classifier, not the program the
   semantics runs, so this is no rewrite. `CType.slice?` gains `es`.
7. **The lowering maps enums to integers** (`styOf? T es`). The proof
   uses transport lemmas in `VerifiedCC/` (untrusted). Section 6.
8. **No frontend request is needed.** Section 7.
9. **No C-SEMANTICS row is added.** `c17-168` is retired. Section 8.

## 3. The spec types

### 3.1 Threading the table

These functions gain `(es : Array EnumInfo)` after their existing tables,
with a `.enum e` arm that is the compatible type's arm when
`es[e]?` is complete and `none` otherwise:

| function | today | after |
|---|---|---|
| `scalarSize`, `scalarAlign`, `sizeOf`, `alignOf` | `T` | `T es` |
| `objSize`, `objAlign`, `layoutSize`, `rowSize`'s fallback | `T cs` | `T cs es` |
| `chunkOf`, `accessOf` | `T` | `T es` |
| `NodeInSlice`, `RedInSlice`, `ConvInSlice` | `T` | `T es` (they decide which stuck redexes are undefined, through `accessOf`) |
| `vaClass`, `vaWords` | `T` | `T es` (E5) |

Write `enumKind es e : Option IntKind` once (EnumFloat's `enumCompat`,
moved to Value.lean), and `intKindIn es : CType → Option IntKind`. Every
`.enum` arm goes through them. In the rules the table is
`X.L.enums X.act.unit`. The ABI relations already take `es`.

`typedSize` keeps its other differences from `objSize` (complex types
always, and atomic types from the base), but its `.enum` arm becomes
`objSize`'s. `nameSize` is deleted: `typeSize` gets the table instead.

The use counts are large (#416: about 670 uses; today `accessOf` has 81
in the spec and 224 elsewhere, `objSize` 85 and 206, `chunkOf` 16 and
254). Most uses only gain an argument. So this lands as **one mechanical
PR first (E1a)**, with `es` threaded and **no `.enum` arm**. The behaviour
is unchanged and the token diff is mechanical. The arms then come in small
semantic PRs. The open TRUSTED PRs that touch Step.lean and Expr.lean
(#782, #1141, #1043, #1030, #1201, #1190 today) rebase over E1a with the
same mechanical edit. E1a is prepared now and lands right after #782
and #1141 merge (section 11, ruling 3).

### 3.2 The alternative not taken: the kind inside the type

#416 option (d) was that the frontend carries a complete enum's
compatible kind in the type (`CType.enum id k`). Then `chunkOf` and
`scalarSize` would gain a table-free arm, with no signature change. It is
not recommended:

- It is a frontend AST change, touching about 180 `.enum` sites in the
  frontend, its codec (`Pinned.sameProgram`) and `WellTyped`.
- The type and the table could then disagree, so `WellTyped` must check
  that they agree.
- A GNU forward-declared enum that is completed later in the unit would
  carry different data at different points of the unit, for one type.

Threading `es` is our work alone and states what C says: an enumerated
type's layout is its table entry's (6.7.2.2p4).

### 3.3 Sizes, alignment and #987

`objSize T cs es (.enum e)` is `(T.intLayout k).size` for the compatible
kind `k` of a complete entry. Arrays of enums follow from the existing
array arm, so `extern enum E a[4]` is 16 bytes when `E` is compatible
with `unsigned int`. An incomplete enum, GCC's forward declaration
`enum E;` never completed (ISO C rules it out, 6.7.2.3p3), has no size.

### 3.4 Accesses, and one-byte enums

`chunkOf T es (.enum e) = chunkOf T es (.int k)`, so `.int n s` with the
compatible kind's size and signedness. A C23 `enum E : bool` has the
compatible kind `.bool`, so it gets `.bool`, as GCC gives it `_Bool`'s
representation.

A GCC `packed` enum compatible with `unsigned char` or `signed char`
gets `.int 1 s`. So `LoadV` reads it with `LoadChar`, which picks a
determinate byte for an indeterminate one and gives `.undef` for a
`register`-like object (6.3.2.1p2). The block-D review asked that such
an enum not inherit character-only rules merely because of its chunk.
The rules in question are these:

- **The pick.** C17 makes an indeterminate read undefined only for a
  trap representation (6.2.6.1p5), and for the `register`-like case
  (6.3.2.1p2), which `LoadChar.regLike` keeps. GCC gives such an enum
  `unsigned char`'s representation: every bit is a value bit, and every
  pattern is a value (the implementation-defined choice of 6.7.2.2p4).
  So it has no trap representation, and the read gives an unspecified
  value, which is what the pick gives. This is C17's meaning for this
  type, not a privilege. A multi-byte enum reads as `mixed`, as its
  compatible type does (`c17-147`, an existing less-defined row whose
  scope already covers "a plain multi-byte integer read").
- **Representation access across types.** C17 lets only character
  lvalues read another object's bytes (6.5p7). The model lets every
  lvalue do so (`c17-3`, more defined, an existing row). A packed enum
  lvalue reading a pointer's byte falls under that row like any other
  integer lvalue.

So the chunk is right. There is one obligation: **every intake predicate
that singles out character accesses must classify by chunk, not by
`CType.int .char`/`.schar`/`.uchar`.** Examples are the decision-72
guards that refuse "a character access" (`slice.union-unseq`) and the
consumers of `RedReadsChar`. With `Ty.int k` for enums (decision 6), a
predicate on `Ty` agrees automatically; one that matches the raw
`CType` does not. E2a lists each such predicate in its site table.

### 3.5 Conversions and promotions

- `Conv.int` becomes `intKindIn P.enums src = some k₁ →
  intKindIn P.enums dst = some k₂ → …convInt T k₂ v`. This covers
  integer to enum (assignment, cast, initialisation), enum to integer
  (promotion, `usualArith`, cast) and enum to enum. The value is the
  compatible type's conversion (6.3.1.3): `(enum E)300` for an `E`
  compatible with `unsigned char` is 44. That is implementation-defined
  and GCC's, as for the integer type.
- `toBool` is unchanged; it reads the value.
- The floating arms (`intToFlt`, `fltToInt`, the wide ones and the
  complex ones) take `intKindIn` the same way, which subsumes
  `convEnumFlt`. EnumFloat.lean goes. Its tests are kept, renamed to the
  `Conv` arms.
- `ConvInSlice` uses `intKindIn` in the same places. An incomplete
  enum stays outside it, as today.
- The promotions need nothing more. The frontend always emits
  `.conv .intPromotion` from `.enum e` to `.int p`, because `promote`
  tests `CType.same (.int p)`, which an enum never is.
- `Red.incDec`'s premise `l.ty.ty = .int kl` becomes
  `intKindIn es l.ty.ty = some kl`. `Red.compound` goes through `Conv`
  and needs nothing more. E2's site table lists every other premise that
  matches an integer type. A rough grep finds about 40, in Expr, Value,
  Step, Args, VolRMW and Closed, some of them `Conv`'s own.

### 3.6 Parameters and calls

Once `accessOf` has the enum arm, `BindParams` binds an enumerated
parameter. Then `EnumParams` and `IntEnumCall` are deleted, with their
domain exclusions. A call through `int (*)(unsigned)` into
`int f(enum E)`, for an `E` compatible with `unsigned int`, is a call
through a compatible type (6.7.2.2p4) and binds. A call through
`int (*)(enum F)` into `int f(enum E)` still has no step (6.5.2.2p9),
by `tyCompatIn`.

### 3.7 Left for later (E5), each refused until its rules exist

- `va_arg(ap, enum E)`: `vaClass`/`vaWords` with `es`, when variadic
  definitions are admitted. 7.16.1.1p2 compares the argument's promoted
  type with `enum E` by compatibility, so `tyCompatIn` stays in the
  check.
- `_Atomic enum E`: `chunkOf`'s atomic arm with `intKindIn`, with the
  atomics profile.
- Bit-fields of enumerated type (6.7.2.1p5, implementation-defined;
  GCC allows them): `bfSubobject`/`BFRead` with the compatible kind's
  signedness. They stay stuck and refused until then, as now
  (`bf_enum_not_redex`).
- Not deferred: GNU enumerators outside `int` (`constantsHaveEnumType`
  without a fixed underlying type, #844 item 5) are admitted in E3 with
  GCC 14's typing (section 11, ruling 2).

## 4. `Typed` and `Slice`

- `CType.slice? es` (and `QualType.slice?`, `elem?`, `sliceParams?`)
  maps a complete `.enum e` to `Ty.int k` when `intKindOk k` holds. So an
  enum is in the slice exactly where its compatible type is: scalars,
  arrays of fixed length, pointees, parameters and results.
- `Typed.check`'s `objSize` calls take `es`. Its typing facts about an
  lvalue's type then hold for enums through `Ty`.
- The member predicates (`memberOk`, `checkLinkReach`,
  `CLinkCheck.enumOK`/`enumUnitsOK`) admit enumerated members only in E4,
  after `layoutSize`, `PadStore` and `LaidOut` take the table.
- Diagnostics: `CType.show` gives the tag (`enum light`) rather than
  "an enumerated type". The tracker rules matching that phrase
  (`unblockers.toml`) are updated in the same PR.

## 5. `Linked.WF` and startup

- `objTypes` (`DeclTypeOK`), `defTypes`, `sameSize`, `initOK` and
  `commons` use `objSize … (L.enums d.1)`. `sameObjType`, `sameFunType`
  and `knrProto` are unchanged: they already compare enums natively.
  **Both enum checks stay** (6.2.7p2 at the link, 6.5.2.2p9 at the call).
- `InitBlock.objUnit` and `objEnv` size by the same query. With it,
  `objEnv`'s premise `∀ d, objSize … = some n → blk.size = n` fixes an
  `extern enum E a[4]` block at 16 bytes (#987). Its separate
  `typedSize` conjunct for the declared type becomes the same query.
- `Main/StartMem.lean`: `envSize`, `envSize_spec` and `envTyDecl` use
  the one query. The proof that compatible declarations have one size is
  `Linked.WF.sameSize`, which then covers enums. The pinning test is
  `extern enum E a[4];` gets a 16-byte block. `c17-168` is retired.
- `VerifiedCCSpec/Target/X64/Open.lean` (`objsOf` and its neighbours,
  the image's symbol sizes) takes the unit's `enums`, so the image check
  and the startup state agree on an enum object's size.

## 6. The lowering step and its proof

**The step.** `Compile.Lower.styOf? T es` maps a complete `.enum e` to
the integer `Sty` of its compatible kind. `sigOf?`, `retOf` and the slot
and global layouts take `es` from `P.enums`. Each `.conv` node with an
enumerated side lowers to `Expr.conv` on the compatible kinds, as an
integer conversion does today. A slot's declared type stays the C type
(`ObjTables.declTy` already carries `enums`), so the IR's blocks have the
same `Block.ty` as the source's.

**The proof.** It lives in `VerifiedCC/Proof` (untrusted). Define
`enumView es : CType → CType`, which replaces a complete top-level
`.enum e` by `.int k` and leaves every other type alone. It is a proof
device: nothing runs it on a program. The transport lemmas are:

- `objSize`, `objAlign`, `layoutSize`, `chunkOf` and `accessOf` agree
  on `t` and `enumView es t`;
- `Conv T P m k src dst v m' v' ↔ Conv T P m k (enumView src) (enumView
  dst) v m' v'` for the integer and floating kinds;
- `ConvInSlice` and `NodeInSlice` agree likewise;
- `ToAbi`/`OfAbi` at `.enum e` are at `.int k` (already the constructors'
  content);
- `slice? es t = slice? es (enumView es t)` and
  `styOf? T es t = styOf? T es (enumView es t)`.

The existing inversion lemmas that read `QualType.slice? q = some (.int
k)` as `q.ty = .int k` (in `Proof/Lower/*`, `Proof/CStep/*`) become
`intKindIn es q.ty = some k`. Their users then rewrite with the
transport lemmas, so each existing integer argument covers the enum case.
That is where most of the proof time goes. The values need nothing new.
An enum value is `.int v` in its compatible type's range, which is what
`ValOk` asks of an integer.

**What the proof does not catch.** A rule that should have an enum case
and lacks one leaves the source stuck. Inside `RedInSlice` that is
undefined behaviour (`RedUB`'s no-step arms), so refinement holds
vacuously there and the model is silently less defined. So each
semantic PR (E1b, E2a–c) carries a **site table**: every rule and
function that matches on an integer type, with "covers enum" or "cannot
see an enum" and the reason. Each covering site gets a SemTest that
steps an enum program through it and **fails on the old rules** (checked
by reverting the arm). The Codex round gets the site table on stdin.

## 7. The frontend interface

The pinned frontend `d4fe3bf7` already gives us what we need, so **no
request to lean-c-frontend is needed for E1–E4**:

- `Elab.elaborate` keeps `.enum id` in every type, with the unit's
  `EnumInfo` table: `compatible`, `complete`, `fixedUnderlying` and
  `constantsHaveEnumType`. `eraseEnums` runs only under the CLI flag.
- Every enum-to-integer boundary is an explicit `.conv` node, because
  `promote` and `convTo` compare with `CType.same`: promotions,
  `usualArith`, assignment, casts, arguments and returns. So the
  semantics never meets an enum operand of an arithmetic operator.
- `incDec` and `compoundAssign` carry their computation type. An
  enumeration constant is `intConst` of type `int`, or of the enum where
  `constantsHaveEnumType` holds. `_Generic` is resolved by the frontend.
- The frontend rejects a conversion to an enum that is incomplete at
  that point (#176), and `Check.checkWellTyped` runs on every unit.

E3 checks these claims with frontend-boundary SemTests (`…Frontend.lean`
files): `lights.c`'s constructs, `++e`, `e += 1`, `switch (e)`,
`(enum E)x`, `f(e)` and `return e;`. If one fails, the request goes to
the `lean-c-frontend-e1` session through the coordinator.

## 8. C-SEMANTICS, TRUST and PLAN

- No new row. Every enum behaviour is C17's, with GCC's choice of
  compatible type (6.7.2.2p4, implementation-defined, already recorded
  as the frontend's `EnumInfo.compatible`). `c17-168` is retired in E1b.
  `c17-3` and `c17-147` already cover enum lvalues (section 3.4), and
  their scope text says so after E2a.
- GNU enumerators outside `int` violate the constraint of 6.7.2.2p2. E3
  records GCC 14's typing of them (section 11, ruling 2) in a
  C-SEMANTICS sentence beside ledger 191's GCC 14 choice and a TRUST.md
  line, with tests against gcc 14.
- The *Enumerated types and the floating types* section becomes part
  of *Conversions*. The "outside the semantics" sentences about enums
  (*Restrictions*, *Small constructs*, *Bit-fields*, the varargs and
  ABI sections) are rewritten in the PR that makes each one false.
- TRUST.md: the link-gate paragraph about `enumUnitsOK` shrinks in E4.
  No trusted rewrite is added, and none is removed, since none exists
  on main.
- PLAN.md: milestone 4's slice list gains *Enumerated types* (E3, E4)
  through a PLAN PR for Kim.

## 9. Tracker effect

- The `enums-abi` row today has 9 programs and 1356 refusals
  (`slice.type`, `slice.conv`). `lights` is its only-blocker demo. E3
  lifts the scalar refusals, and `lights` should compile then.
- Quake's enum refusals (about 1600, plus most of about 4200 member
  messages, from ledger 188) are mostly members (`qboolean` in
  `trace_t` and others). So most of Quake's lift is E4. Quake also
  needs `-fcommon` (#1055) before the tracker shows it past the driver.

## 10. PR plan, in order

| PR | trusted | content | depends on |
|---|---|---|---|
| **E0** | no (DOC) | this note | none |
| **E1a** | yes, mechanical | thread `es` through the table in 3.1, no `.enum` arm; all callers and proofs; behaviour unchanged | E0 ruling |
| **E1b** | yes | the `.enum` arms of the size and alignment functions; `typedSize`/`nameSize` defer to them; `Linked.WF`, `InitBlock`, StartMem, Open.lean on the one query; #987's test; retire `c17-168` | E1a |
| **E2a** | yes | `chunkOf`/`accessOf` arms; loads and stores; the one-byte case (3.4) with its predicate audit; `incDec` and the other `= .int k` sites; site table and SemTests | E1b |
| **E2b** | yes | `Conv` and `ConvInSlice` through `intKindIn`; delete EnumFloat.lean and `convEnumFlt`/`RedUB.enumFlt`; SemTests | E1a (parallel with E2a) |
| **E2c** | yes | `BindParams` for enumerated parameters; delete `EnumParams`/`IntEnumCall` | E2a |
| **E3** | partly (Slice, Typed) | `CType.slice? es`; `styOf? T es`; the lowering; the transport lemmas and proof; intake admits scalar enums, arrays of them, parameters and results; frontend-boundary tests; GNU enumerators outside `int` with GCC 14's typing and its C-SEMANTICS/TRUST lines and gcc 14 tests; `lights` in; tracker rules | E2a–c |
| **E4** | partly | enumerated members: `layoutSize`/`LaidOut`/`PadStore` with `es`, `memberOk`, `checkLinkReach`, `CLinkCheck.enumOK` removed; aggregate copies with enum members; Quake's member sites | E3 |
| **E5** | yes, each | `va_arg` of an enum (with variadic definitions), `_Atomic enum`, enum bit-fields; each with its own refusal until then | E3; the owning milestone |

E1a is the collision risk. It is prepared now and lands in one go
right after #782 and #1141 merge: rebased then, with the coordinator told
before the push, so that the other trusted PRs touching Step.lean and
Expr.lean are held for that window. E1b and E2b can run in parallel
after it. Each trusted PR's token diff goes to
Kim through the coordinator before its push. None of E1–E5 touches
Correctness.lean's statement text. `Intake`, `srcOf` and `WF` are named
there and their definitions change, but their text does not. If one
does need a change, I stop and ask.

Estimate (proof-time guesses, unverified): E1a one day, E1b one day,
E2a–c two days, E3 three to four days, E4 two days.

## 11. Rulings

The coordinator's rulings on this note's three questions (22 Dec 2026):

1. **The threading.** We thread the enum table through our own
   functions (section 3.1). No frontend change to `CType.enum` is asked
   for (section 3.2 stays as the alternative not taken).
2. **GNU enumerators outside `int`** (#844 item 5). Admitted with
   GCC 14's typing, as acknowledged ledger 191 ruling 1 has GNU extension
   values follow GCC 14, not GCC 11.5. Such a unit's constants have the
   enumerated type (`constantsHaveEnumType`), so `sizeof LOW` for `enum {
   LOW = 0, HIGH = 1ULL << 40 }` is 8, as GCC 14 gives (GCC 11.5 gives
   4). E3 adds a docs/C-SEMANTICS.md line and a TRUST.md line recording
   the choice, and tests whose expected values are checked against
   gcc 14 (`sizeof` of a constant, its type through `_Generic`, and a
   conversion of a wide constant). No refusal is added.
3. **E1a's timing.** E1a is prepared now and lands right after #782 and
   #1141 merge. It is rebased at that point, and the coordinator is told
   before the push, to hold the other trusted PRs that touch Step.lean
   and Expr.lean for that window.

Each semantic PR (E1b, E2a–c, E3, E4, E5) carries the affected-rules
table and tests that fail on the old rules (section 6).
