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
  of one unit are distinct types; across units, two complete entries
  match by tag and constants and, beyond C17 6.2.7p1, also by compatible
  kind and fixed-underlying flag (`enumMatch`, SmallGaps.lean; the third
  departure of C-SEMANTICS *Type compatibility*), and an incomplete GNU
  entry matches by tag alone; an enum is compatible with its compatible
  integer type. `Linked.WF.sameObjType` and `sameFunType` use it. So
  6.2.7p2 is checked at the link. The call rules use `Linked.CompatTy`,
  so a call through an incompatible function type has no step
  (6.5.2.2p9).
- **The ABI boundary.** `ToAbi.enum`, `OfAbi.enum` and
  `ToAbiRet.missingEnum` (Value.lean, Step.lean), `byValComplete`, and
  `DefCovered`'s complete enumerated results.
- **Floating conversions.** `Red.convEnumFlt` and `RedUB.enumFlt`
  (EnumFloat.lean), through `enumFltConvTys`.
- **Sizes, in three places.** `typedSize` (Layout.lean) and
  `nameSize` (Expr.lean) each have their own `.enum` arm, and `rowSize`
  (Expr.lean) falls back to the frontend's `Check.sizeOfTy T P` after
  `objSize`, so it already sizes a row of complete enums (a test of
  `rowSize` alone passes before E1b). `InitBlock.objEnv`
  and `StartMem.envTyDecl` choose the declared type by `typedSize`, but
  size the block by `objSize`, which has no enum arm. That split is #987.

What is missing (#416's survey, still accurate):

- `scalarSize`, `scalarAlign`, `objSize`, `objAlign` and `layoutSize`
  have no `.enum` arm. So `Linked.WF.defTypes` fails for an enum global
  (`initOK` holds vacuously: its size premise cannot hold, so E1b's tests
  must show the initialiser is actually checked), and `InitBlock.objEnv` leaves the block size of
  `extern enum E a[4];` unconstrained (#987, `c17-168`).
- `chunkOf` and `accessOf` have no `.enum` arm, so no rule loads or
  stores an enumerated object.
- `Conv.int` and the integer arms of `ConvInSlice` cover `.int` types
  only. So enum-to-integer, integer-to-enum and enum-to-enum
  conversions, an enum's promotions, and the pointer/enum casts have no
  rule. `Conv.toBool` already steps on a determinate enum value, but
  `ConvInSlice .toBool` (`IsScalar`) excludes an enum source, so
  `(_Bool)e` of an indeterminate `e` is stuck rather than classified.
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
2. **One enum size and alignment calculation.** `objSize`/`objAlign` gain
   `es` and a `.enum` arm, and every other size function (`layoutSize`,
   `typedSize`, `typeSize`, `rowSize`) uses the same enum arm; the private
   arms in `typedSize` and `nameSize` go. The functions keep their other
   differences (x87 `long double`, atomic and complex types). `Linked.WF`,
   `InitBlock`, startup, the image interface, the driver's link check,
   `Typed` and `Bounds` size enums by it. This fixes #987. Where E1b
   changes which declaration a rule picks (`InitBlock.objEnv`'s declared
   type), it says so (section 5).
3. **An enum is accessed with its compatible type's chunk.** A one-byte
   enum (GCC `packed`) gets `.int 1 s`, and with it the character-read
   rules. Section 3.4 explains why these are within C17's latitude for
   such a type, and the model's choices they carry (a stable pick,
   `.undef` for the `register`-like case).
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
   semantics runs, so this is no rewrite. `CType.slice?` gains `es`. Where
   a C rule tells an enum from its compatible type, the intake keeps the
   distinction from the `CType` (sections 3.4, 4).
7. **The lowering maps enums to integers** (`styOf? T es`). The proof
   uses transport lemmas in `VerifiedCC/` (untrusted). Section 6.
8. **No frontend request is needed.** Section 7.
9. **One new C-SEMANTICS row, `c17-1351-1`** (E2b, coordinator ruling):
   a C23 `bool`-backed enumeration from a floating value or a pointer is
   the truth value. `c17-168` is retired. The
   row `c17-147` is not widened to enums: #574 has lifted it, so a
   wide integer read (`Chunk.wide`) of a block that is not
   `register`-like picks a byte for each stored `.undef` one
   (`Mem.LoadV.wide`; section 11, question 4, ledger 196). Section 8.

## 3. The spec types

### 3.1 Threading the table

These functions gain `(es : Array EnumInfo)` after their existing tables,
with a `.enum e` arm that is the compatible type's arm when
`es[e]?` is complete and `none` otherwise:

| function | today | after |
|---|---|---|
| `scalarSize`, `scalarAlign`, `sizeOf`, `alignOf` | `T` | `T es` |
| `objSize`, `objAlign`, `layoutSize` | `T cs` | `T cs es` |
| `rowSize` | `T P` | unchanged; its first query, `objSize`, takes `P.enums`, and the `sizeOfTy` fallback stays for x87 `long double` |
| `chunkOf`, `accessOf` | `T` | `T es` |
| `NodeInSlice`, `RedInSlice` | `T` | `T es`: their access cases go through `accessOf`, their conversion cases through `ConvInSlice` |
| `ConvInSlice` | `T` | `T es`: its own integer and `toBool` arms (section 3.5); it does not use `accessOf` |
| `vaClass`, `vaWords`, `vaFixed`, `vaLayout` | `T` | unthreaded, reading `#[]` (an enum has no `vaClass`); since E5b their callers class an enumerated `va_arg` type and named parameter through `vaTy es` (`Red.vaArgReg`/`vaArgOvf`, `VaArgLoad`, `VaArgRead`, `NodeInSlice`, `vaFixed` in `CallStep.internalVa` and `VaCallOut`), and `vaLayout` stays at `#[]`, an enumerated argument reaching `...` promoted |

Write `enumKind es e : Option IntKind` once (EnumFloat's `enumCompat`)
in Layout.lean or a module below it (Value.lean imports Mem.lean, which
imports Layout.lean, so Value.lean would make a cycle), and
`intKindIn es : CType → Option IntKind`. Every `.enum` arm goes through
them, and `Linked.enumInt` delegates to `enumKind`.

**Each type travels with its owner's table.** Enum indices are per
unit, so entry 0 of a caller's table and entry 0 of a callee's can be
different types of different sizes. An expression's type uses the
activation's unit (`X.L.enums X.act.unit`); a parameter's allocation and
entry conversion use the callee's unit; a block's attributes use its
`ObjType`'s tables; the link checks use each declaration's unit. E1a
threads the table this way, and E2c adds a test with colliding indices
(an unsigned-byte entry 0 in the caller, an `unsigned int` entry 0 in
the callee).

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
array arm. On x86-64, `enum E { A }; extern enum E a[4];` (`E`
compatible with `unsigned int`) is 16 bytes, its type aligned to 4
(the frontend records the variable's placement alignment as 16, the
AMD64 rule for array variables of 16 bytes or more; a member of that
type can still be at offset 4); with
`enum __attribute__((packed)) E { A }` it is 4 bytes, aligned to 1. An incomplete enum, GCC's forward declaration
`enum E;` never completed (ISO C rules it out, 6.7.2.3p3), has no size.

### 3.4 Accesses, and one-byte enums

`chunkOf T es (.enum e) = chunkOf T es (.int k)`, so `.int n s` with the
compatible kind's size and signedness. A C23 `enum E : bool` has the
compatible kind `.bool`, so it gets `.bool`, as GCC gives it `_Bool`'s
representation.

A GCC `packed` enum compatible with `unsigned char` (or with `signed
char`, when an enumerator is negative) gets `.int 1 s`. So `LoadV` reads it with `LoadChar`, which picks a
determinate byte for an indeterminate one and gives `.undef` for a
`register`-like object (6.3.2.1p2). The block-D review asked that such
an enum not inherit character-only rules merely because of its chunk.
The rules in question are these:

- **The pick.** C17 makes an indeterminate read undefined only for a
  trap representation (6.2.6.1p5), and for the `register`-like case
  (6.3.2.1p2). GCC gives such an enum its compatible type's
  representation (the implementation-defined choice of 6.7.2.2p4): for
  `unsigned char` every bit is a value bit; for `signed char` one bit is
  the sign bit and the rest are value bits, in two's complement on the
  target (6.2.6.2p1–p2), so `0xff` is −1. Either way every pattern is a
  value and there is no trap representation, so the read gives an
  unspecified value. E5 pins one byte decoded both ways (ruling 5).
  The model's choices within that latitude are the character types'
  (docs/design/CHOICE-ORACLE.md): the first pick is written into memory,
  so later reads agree, where C17 lets two reads of a still-indeterminate
  byte differ; and `LoadChar.regLike` gives `.undef`, whose later use is
  undefined, for the 6.3.2.1p2 case. E5 tests a repeated read and a
  foreign read before the load, as for `unsigned char`.
- **Multi-byte enums.** Before #574 a multi-byte read of an
  indeterminate byte gave `mixed` (`c17-147`, whose scope excluded
  enumerated types), so this note first asked whether to widen that row
  (question 4 of section 11). #574 has since lifted it: a wide read
  (`Chunk.wide`) of a block that is not `register`-like picks a byte for
  each stored `.undef` one and keeps the others (`Mem.LoadV.wide`), as a
  character read does; bytes it cannot resolve, such as a pointer's
  fragments, can still leave the read `mixed` (C-SEMANTICS `c17-147`). Once E2a gives an enum its compatible type's wide chunk,
  `enum E e; g(&e); return (unsigned)e;`, with a `g` that writes
  nothing, reads an unspecified value through that rule, as for
  `unsigned int`; E2a's witness tests the enum load reaching it.
- **Access across types.** 6.5p7 permits an access through a type
  compatible with the effective type (so an `unsigned int` lvalue may
  access an `enum E` object whose compatible type it is), through the
  corresponding signed or unsigned type, through an aggregate, and
  through a character type, which is the general permission to read any
  object's representation. Accesses outside those cases are undefined in
  C17 and defined in the model (`c17-3`, more defined, an existing row).
  A packed enum lvalue reading a pointer's byte is such an access: it
  falls under `c17-3` like any other non-character integer lvalue, not
  under the character permission.

So the chunk is right. There is one obligation, E5's with the rest of
the one-byte case (ruling 5): **its site table
lists every intake predicate by what it checks** — a one-byte chunk
(which must count a packed enum, as the semantics does) or a character
*type* (which must not, where a C rule singles out character types, as
7.16.1.1p2's `void *`/character-pointer exception does). `RedReadsChar`
already goes through `accessOf`. The intake predicates to classify
include `wideChunk`, `varView` and `pun2` (`slice.pun-unseq`). E5 pins
a one-byte enum access through a converted pointer.

**E5a's site table.** E5a drops the size tests of `chunkOf`'s
enumerated arm and of `Slice.enumSliceKind?` (keeping a `bool`-backed
enum out of both), so a packed enum has the chunk `.int 1 s`. Every
predicate that reads a one-byte chunk, an access's size or a character
type, in the semantics and the intake, is one of these:

| Site | Checks | Packed enum |
|---|---|---|
| `Mem.LoadV.char`, `LoadChar` (pick, `regLike`) | chunk `.int 1 s` | counts, as the semantics does (`penum_read_picks`, `penum_reread`) |
| `Mem.Decode` (`Chunk.isByte`: `.undef`, not `mixed`) | chunk size | counts (a member of an aggregate value decodes an indeterminate byte as `.undef`) |
| `Touch.Same`'s equal-size and byte clauses (`size = 1 ∧ repr`) | access size, `lvRepr` (syntax) | counts |
| `UnionAdmit.divergeOk` | access size, `repr` | counts |
| `Slice.wideChunk` | `chunkOf` size | false for a packed enum, as for a character type |
| `Slice.varView` | `chunkOf` is an integer chunk | recognises the address of a packed enum variable |
| `Slice.pun2` (`slice.pun-unseq`) | `!wideChunk` | can hold of a packed enum access, as of a character one |
| `Chunk.wide`, `LoadV.other`, `LoadV.ofLoad` | chunk `.int 1 s` | not wide, takes the byte case |
| `RedReadsPick`, `RevealPick`, `RedUB.picked` | the read's chunk | consume the byte chunk as a character read's |
| `Slice.accessSize`, `sizeMayAlias`, `UnionAdmit.desig?` | access size | one, as a character access's |
| `SharedBytes`, `touchKindAt` | access size (one byte) | as a character access's |
| `promoChangesIn` | compatible kind | the integer promotion applies (`unsigned char` to `int`) |
| `ArgvParams` | `char **` | does not count (5.1.2.2.1p1) |
| `Slice.Expr.reprAccess` (`slice.union-unseq`) | was character types and `_Bool` | counts since E5a (`e5a_onebyte_repr_unseq`): it stands for `Touch.Same`'s byte clauses |
| `Varargs.isCharPtr` (`VaArgOK`, 7.16.1.1p2) | character type | does not count (`penum_not_char`) |
| `Value.charOrVoidPtr` (6.5.2.2p6's exception) | character type | does not count |
| `Expr.ptrToChar` (6.3.2.3p7), `PtrSub.charTy` | character type | does not count |
| `Slice.unionFull` | integer kinds, `enumSliceKind?` | counts through `enumSliceKind?` |

Tests: `SemTestsEnumAccess` (one byte decoded both ways, `penum_load_ff`
and `cenum_load_ff`; the pick and a repeated read; the access equal to
the character type's, `penum_access_uchar`, so a foreign read before the
load leaves the byte `.undef` as for `unsigned char`), and
tests/intake/accept/enum-packed.c (the byte `0xff` read through both
enums, a repeated read, and an `unsigned char` array accessed through
`enum p *`, the compatible type, 6.5p7).

**Volatile enums.** Once `chunkOf` has the enum arm, `volatile enum E e
= A; return e;` has a chunk, so `VolRedex` can classify its read while
`VolStep` has no event for it (`VolAbi` has no enum case). The same
holds for simple stores, read-modify-write reads and writes, and
volatile parameter entry. E2a either gives those events at the
compatible type's width, with tests (5.1.2.3p6, 6.7.3p7), or keeps
volatile enumerated lvalues outside the volatile rules' domain until it
does, even though the intake refuses volatile globals today.

### 3.5 Conversions and promotions

- `Conv.int` becomes `intKindIn P.enums src = some k₁ →
  intKindIn P.enums dst = some k₂ → …convInt T k₂ v`. This covers
  integer to enum (assignment, cast, initialisation), enum to integer
  (promotion, `usualArith`, cast) and enum to enum. The value is the
  compatible type's conversion (6.3.1.3), the compatible type being
  GCC's implementation-defined choice (6.7.2.2p4). For an `E` compatible
  with `unsigned char`, `(enum E)300` is 44, reduced modulo 256 as
  6.3.1.3p2 prescribes. For one compatible with `signed char`,
  `(enum E)200` is the implementation-defined result of 6.3.1.3p3,
  −56 in GCC, as for `signed char`.
- `Conv.toBool` keeps its value rule. `ConvInSlice .toBool` (`IsScalar`)
  gains the enum source, so that `(_Bool)e` and `if (e)` of an
  indeterminate `e` get the verdict of its compatible type. E2b tests
  that and the successful conversion.
- A C23 `enum B : bool` destination. The pin tags a conversion to it as
  `.assign` or `.cast`, not `.toBool` (it tests for the literal
  `.int .bool`), so `intKindIn` would send `(enum B)0.5` to `fltToInt`,
  which excludes `_Bool`. E2b gives such a destination the truth
  conversion (6.3.1.2; GCC 14 gives `(enum B)0.5 == 1` and
  `(enum B)2 == 1`) from integer, real and complex sources, keeping the
  direct `_Bool` path's behaviour, or else keeps it refused; E2b says
  which. (E2b: the truth conversion, from a floating or complex value,
  `Conv.toBoolEnum`, and from a pointer, `Conv.ptrToBool`; row
  `c17-1351-1`.)
- Pointer casts. `(enum E)p` and `(void *)e`, for an enum wide enough,
  are `Conv.ptrToInt` and `Conv.intToPtr`/`intToFunPtr`, with their
  domain arms and `RedUB.ptrToIntRange`, which test `.int` separately.
  E2b covers them, with a null pointer, a live representable address, a
  too-narrow enum, and object against function pointers (6.3.2.3p3,
  p5–p6).
- The floating arms (`intToFlt`, `fltToInt`, the wide ones and the
  complex ones) take `intKindIn` the same way, which subsumes
  `convEnumFlt`. EnumFloat.lean goes. Its tests move to the `Conv` arms,
  and E2b lists those whose expected result changes:
  `no_conv_to_enum` (no conversion to an enum) becomes a positive test;
  `benum_from_double_stuck` follows the `enum B : bool` choice above;
  `incomplete_enum_stuck` and `enum_to_double_not_ub` keep their
  verdicts. Since the old route gives the same floating results, the new
  arms are tested directly, or by mutating their dispatch.
- `ConvInSlice` uses `intKindIn` in the same places. An incomplete
  enum stays outside it, as today.
- The promotions need nothing more where the frontend promotes: at each
  promotion site `promote` emits `.conv .intPromotion` from `.enum e` to
  `.int p`, because it tests `CType.same (.int p)`, which an enum never
  is, even when the promoted type is the compatible one. Other contexts
  carry the enum value with no such node: an assignment or argument of
  the same enum type, and conditions and logical operators, which have
  their own scalar handling (`toBool`, above). E3 tests both kinds of
  context.
- `Red.incDec`'s premise `l.ty.ty = .int kl` becomes
  `intKindIn es l.ty.ty = some kl`. `Red.compound` goes through `Conv`
  and needs nothing more. E2's site table lists every other premise that
  matches an integer type. A rough grep finds about 40, in Expr, Value,
  Step, Args, VolRMW and Closed, some of them `Conv`'s own.

### 3.6 Parameters and calls

Once `accessOf` and `sizeOf` have the enum arm, `BindParams.cons` can
bind an enumerated parameter. Its entry conversion `entryVal` matches
raw `.int` declared types, so it takes `intKindIn` too: for
`int f(x) enum E x; { return x; }` with `E` compatible with `unsigned
short` (a packed two-byte enum), an old-style call passing `65536` (an
`int`) binds `0`: both promoted types are `int` (6.5.2.2p6), and the
entry conversion to `unsigned short` gives 0 (6.9.1p10, 6.3.1.3p2).

`EnumParams` and `IntEnumCall` are then narrowed, not deleted outright:
`EnumParams` looks through `_Atomic`, and an `_Atomic enum E` parameter
still has no binding until E5, so E2c keeps the exclusion for atomic
enumerated parameters and pins its current verdict. A foreign call into
`int cb(enum E x)` also passes `DefCovered` and the
`callInUncovered`/`callInUB` split, and the intake's exposed-definition
check; E2c covers those with a well-formed callback, a malformed ABI
argument and an enum return.

Calls between units, with `E` and `F` distinct entries of one unit
sharing the compatible kind `unsigned int`:
- through `int (*)(unsigned)` into `int f(enum E)`: compatible
  (6.7.2.2p4), binds;
- through `int (*)(enum F)` into `int f(enum E)`: incompatible
  (6.2.7p1), so once ready the call takes the existing incompatible-call
  undefined path (6.5.2.2p9), by `tyCompatIn`; the test asserts no
  successful step;
- through a pointer to a function of another unit's `enum E` with the
  same tag and constants but a different index: compatible, binds.

These pin both checks after the lowering has erased the distinction.

### 3.7 Left for later (E5), each refused until its rules exist (E5b shipped)

- Done in E5b: `C.vaTy` classes a complete enumerated type as its
  compatible integer type, for `va_arg` (`Red.vaArgReg`, `Red.vaArgOvf`,
  `NodeInSlice`) and for the named parameters `vaFixed` places
  (`CallStep.internalVa`, `VaCallOut`), through `VaArgLoad` and
  `VaArgRead` too; `vaLayout` keeps `#[]`, as an enumerated argument
  reaches `...` already promoted to an integer type. The intake
  admits `va_arg` of an enumerated type of the slice whose compatible
  type the promotions leave unchanged (`Slice.vaArgTyMsgIn?`), the
  promoted arguments and the named parameters; a one-byte enum's
  `va_arg` stays refused, and one compatible with `short` or `unsigned
  short` is refused as its argument arrives as `int`
  (`vaArgEnumPromotedMsg`). The plan was:
  `va_arg(ap, enum E)` and a named enum parameter of a variadic
  definition, when variadic definitions are admitted: `vaFixed` places
  the named parameter, `vaLayout` the argument's slot by its owning
  unit's table, in register and overflow slots. 7.16.1.1p2 compares the
  argument's promoted type with `enum E` by compatibility, so
  `tyCompatIn` stays in the check, with its signed/unsigned and
  `void *`/character-pointer exceptions. Tests contrast an enum
  compatible with `int` and a packed enum whose argument promotes to
  `int` but whose type is not compatible with it (6.5.2.2p7). A
  `va_list` from foreign code is read through `VaEnvArea`, with no typed
  slot record, so `VaArgOK` is not consulted there: E5 documents that
  inherited approximation or keeps that path refused. E5b admits these
  for enumerated types other than one-byte ones: `va_arg(ap, P)` for a
  packed `P` stays refused, as the argument arrives promoted to `int`
  and neither exception of 7.16.1.1p2 applies.
- `_Atomic enum E`: `atomicScalarOk` (layout), `chunkOf`'s atomic arm,
  the atomic operations' value rules, and the atomic parameter
  compatibility and entry guards, keeping the recorded atomic size and
  alignment checks; load, store and read-modify-write tests (6.2.5p27,
  6.7.2.4, 7.17); with the atomics profile.
- Bit-fields of enumerated type (6.7.2.1p5, implementation-defined; GCC
  allows them): `bfSubobject`, `BFRead`, `BFWrite`, initialisation, the
  read-modify-write and no-step predicates, and the promotion by width
  (6.3.1.1p2, 6.7.2.1p10); tests for a narrow signed field and a
  full-width one, each initialised, assigned, incremented and read. They
  stay stuck and refused until then, as now (`bf_enum_not_redex`).
  Deferred by the coordinator's E5 ruling (25 Dec 2026) to the bit-field
  intake, which `ExprNode.forbidden?` refuses for every type today, so no
  program with an enumerated bit-field could be admitted first; GCC 11.5
  and 14.2 promote such a field by its width (an `enum U : 3` field of
  an `unsigned int`-compatible `enum U` to `int`, a 32-bit one to
  `unsigned int`).
- One-byte enums (a GCC `packed` enum compatible with `unsigned char`
  or `signed char`, section 3.4): their sizes are E1b's like any
  other's (so they take size-based steps such as zero initialisation),
  but their ordinary typed loads and stores, and their intake
  admission, stay refused until E5 (ruling 5). This is a completeness limit, not a lack of
  definition. Landed in E5a (section 3.4, *E5a's site table*).
- Deferred to E3b, not E5: GNU enumerators outside `int` (`constantsHaveEnumType`
  without a fixed underlying type, #844 item 5) are admitted in E3b, after E3-ii (rulings 6, 7), with
  GCC 14's typing (section 11, ruling 2). Done: E3b drops `Slice.gnuWideEnum`
  from `enumSliceKind?`, after a probe found the pinned frontend's types
  equal to GCC 14.2's (`SemTestsEnumAbiFrontend.frontend_enum_wide`,
  tests/gcc14/enum-wide-typing.c).

## 4. `Typed` and `Slice`

- `CType.slice? es` (and `QualType.slice?`, `elem?`, `sliceParams?`)
  maps a complete `.enum e` to `Ty.int k` when `enumSliceKind?` gives a
  kind (a multi-byte, not bit-precise, not 128-bit enumeration; until
  E3b also not GNU-wide). So, since E3-i, such an enum is in the slice where its
  compatible type is as an object: scalars, arrays of fixed length,
  pointees and members (`memberEnumOk`). Since E3-ii also parameters,
  results and calls holding one, at any depth of a signature (`sigPart?`,
  `Typed.sigTyOk`), with the calls' compatibility checked at the unit's
  own enumerated types (`Typed.calleeCompat`: `C.funCompatIn` with
  `C.EnumCmp.within`, an enumerated type compatible with its integer
  type, C17 6.7.2.2p4). Since E5b also an enumerated value passed as a
  trailing argument of a variadic call or as an argument of a call
  without a prototype, after the frontend's default argument promotion
  (`checkConv`; one not so converted, which only a constructed tree has,
  is still refused: `CType.enumVal`, `enumVaReject`, `Typed.callArity`),
  and a named parameter of enumerated type of a variadic definition. What
  stays refused: the implicit conversion between pointers compatible only through an
  enumerated type (`enumPtrCompat`) and enumerated types in members'
  function types (`memberEnumOk`). Since E3-ii's third review round, until the
  environment's definition has type tables of its own (C-SEMANTICS,
  the home of an external definition), there are two more refusals:
  every site whose type holds a function type naming an enumerated type,
  except a direct call's callee (`checkEnumFnSites`), and, at the link,
  a used declaration holding an enumerated type (or, in a unit with
  one, declared at block scope) of a function no unit of the link
  defines (`CLinkCheck.enumOutOK`;
  tests/link-units/enum-return.c). Another translation unit's `packed`
  or forward-declared enumerated type may be compatible with types no
  unit's tables relate. Calls between the link's own units stay in.
  Not yet, in E3:
  - arrays of enums initialised by a wide string (`enum E a[] = U"ab";`
    for an `E` compatible with `char32_t`, allowed by 6.7.9p15):
    `Step.initString` requires a raw integer element type, so
    `c17-139`'s refusal stays until a PR lifts the raw-kind checks with
    the rule: for automatic arrays the semantic restriction is
    `Slice.strArrOk`'s, and for static arrays and static members the
    intake's own (`checkGlobalEnumStr`); an ordinary string literal still
    needs a character element type (6.7.9p14);
  - designated initialisers need the enum stride to find their
    destination (`enum E a[2] = { [1] = A };`, `Subobject.lean`), so E3
    tests a nonzero designated index.
- `Typed.check`'s `objSize` calls take `es`. Its typing facts about an
  lvalue's type then hold for enums through `Ty`.
- The member predicates (`memberOk`, `checkLinkReach`,
  `CLinkCheck.enumOK`/`enumUnitsOK`) admit enumerated members only in E3-i (the former E4, ruling 7),
  after `layoutSize`, `PadStore` and `LaidOut` take the table. E3-i narrows
  their enum condition only: they also keep out complex and atomic
  members (`extern struct S { _Atomic int x; } g;`), and enum
  bit-fields until E5, which stay. An `enum B : bool` member stays out
  through the width gate (`memberEnumOk`, `enumSliceKind?`: a one-byte
  enumeration has no kind), not through `CType.boolHeld` (a union of
  such an enum and an `unsigned char` is the test). `memberAlign` and `unionFull` get the
  same audit, with a full-width union holding an enum member as a test.
  E3-i pins the used and unused declaration paths.
- Diagnostics: `CType.show` has only the index, and index 0 names
  different tags in different units, so showing the tag (`enum light`)
  needs the unit's table on the rendering path, with "an anonymous
  enumerated type" for `enum { A } g;`. The tracker rules matching the
  phrase (`unblockers.toml`) and their assertions (`tests/tracker_test.py`)
  are updated in the same PR, for tagged, anonymous and nested
  diagnostics.

## 5. `Linked.WF` and startup

- `objTypes` (`DeclTypeOK`), `defTypes`, `sameSize`, `initOK` and
  `commons` use `objSize … (L.enums d.1)`. `commons` also compares
  `volRanges`, which must take the table too: two compatible common
  definitions can spell a member as a volatile enum or as its compatible
  integer, and must get the same ranges (E1b pins a compatible pair and a
  genuine mismatch). The driver's link gate (`Driver.CLinkCheck`)
  computes the size, initialiser and common-definition verdicts itself,
  so E1b moves it to the same query and tests that it agrees with
  `Linked.WF` and the image check: a valid initialised enum definition is
  admitted, and a size mismatch refused. `sameObjType`, `sameFunType`
  and `knrProto` are unchanged: they already compare enums natively.
  **Both enum checks stay** (6.2.7p2 at the link, 6.5.2.2p9 at the call).
- `InitBlock.objUnit` and `objEnv` size by the same query. With it,
  `objEnv`'s premise `∀ d, objSize … = some n → blk.size = n` fixes the
  block of `enum E { A }; extern enum E a[4];` at 16 bytes (#987). Its
  separate `typedSize` conjunct, which picks the declared type, keeps
  `typedSize` (whose enum arm is now `objSize`'s); E1b states any
  declaration it newly picks.
- `Main/StartMem.lean`: `envSize`, `envSize_spec` and `envTyDecl` use
  the one query. The proof that compatible declarations have one size is
  `Linked.WF.sameSize`, which then covers enums. The pinning test shows
  the old outcome impossible: no `InitBlock` of size other than 16 exists
  for `enum E { A }; extern enum E a[4];`, `a[3]` is accessible, and an
  access through `a + 4` is not (6.5.6p8); with the startup and image
  sizes matching. `c17-168` is retired by the repository's convention
  (its anchor kept, marked fixed, and the restriction table's link to it
  updated).
- `VerifiedCCSpec/Target/X64/Open.lean` (`objsOf` and its neighbours,
  the image's symbol sizes) takes the unit's `enums`, so the image check
  and the startup state agree on an enum object's size.

## 6. The lowering step and its proof

**The step.** `Compile.Lower.styOf? T es` maps a complete `.enum e` to
the integer `Sty` of its compatible kind. `sigOf?`, `retOf` and the slot
and global layouts take `es` from `P.enums`. The dispatch, case by case:
a value conversion with an enumerated side (`intPromotion`,
`usualArith`, `assign`, `cast` between integer kinds) lowers to
`Expr.conv` on the compatible kinds, as an integer conversion does
today; an enum lvalue conversion is a load, whose `readKind` comes from
the enum-aware access (so a one-byte enum's load is a character read
that can pick); a cast of an enum to `void` evaluates and discards; a
pointer/enum cast uses the pointer conversion instructions. E3a tests a
value conversion; a packed one-byte enum load whose byte is picked is E5's (ruling 5). A slot's declared type stays the C type
(`ObjTables.declTy` already carries `enums`), so the IR's blocks have the
same `Block.ty` as the source's.

**The proof.** It lives in `VerifiedCC/Proof` (untrusted). Define
`enumView es : CType → CType`, which replaces a complete top-level
`.enum e` by `.int k` and leaves every other type alone. It is a proof
device: nothing runs it on a program. The transport lemmas are:

- `objSize`, `objAlign`, `layoutSize`, `chunkOf` and `accessOf` agree
  on `t` and `enumView es t` (qualifiers kept);
- `Conv T P m k src dst v m' v' ↔ Conv T P m k (enumView src) (enumView
  dst) v m' v'` for the integer, floating and pointer kinds, except a
  `bool`-backed enum destination (section 3.5);
- `ConvInSlice` agrees likewise;
- `NodeInSlice`, per constructor, with the types each reads viewed: the
  operand's type `e.ty` for `.conv .lvalue e`, and the embedded operand
  and computation types for compound assignment and `++`/`--`. Pointee
  types are not viewed, and neither is a block's declared type, which
  the rules read as declared;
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

**What the proof does not catch.** Three different mistakes, each with
its own verdict:
- a `Red` rule inside the domain missing its enum case: the redex has no
  step, `RedUB`'s no-step arms make it undefined, refinement holds
  vacuously, and the model is silently less defined;
- a domain arm missing (`NodeInSlice`, `ConvInSlice`): the redex is
  stuck outside the domain, which `NoStuckStatement` would catch only for
  admitted programs;
- a domain arm too broad: a case that was refused or stuck becomes
  undefined.

So every semantic PR (E1b, E2a–c, E3, E4, E5) carries a **site table**:
every rule and function that matches on an integer type, with "covers
enum" or "cannot see an enum" and the reason. Each site gets the test
its verdict needs, a successful step, an undefined verdict, or a
continued refusal, and each test **fails on the old rules** (checked by
reverting the arm, or by mutating the dispatch where the old route
gives the same result). The Codex round gets the site table on stdin.

## 7. The frontend interface

The pinned frontend `d4fe3bf7` already gives us what we need, so **no
request to lean-c-frontend is needed for E1–E4**:

- `Elab.elaborate` keeps `.enum id` in every type, with the unit's
  `EnumInfo` table: `compatible`, `complete`, `fixedUnderlying` and
  `constantsHaveEnumType`. `eraseEnums` runs only under the CLI flag.
- Every promotion and usual-arithmetic conversion of an enum operand is
  an explicit `.conv` node, because `promote` and `convTo` compare with
  `CType.same`, so the semantics never meets an enum operand of an
  arithmetic operator. Assignments, arguments and returns of the same
  enum type carry no node, and a K&R parameter's conversion is in
  `Param.incoming` and its binding (section 3.6).
- Inside its own definition a GNU enumerator outside `int` can have a
  provisional integer type before the constants become enum-typed
  (`Elab/Types.lean`); E3b's wide-enum tests read the elaborated types.
- `incDec` and `compoundAssign` carry their computation type. An
  enumeration constant is `intConst` of type `int`, or of the enum where
  `constantsHaveEnumType` holds. `_Generic` is resolved by the frontend.
- The frontend rejects a conversion to an enum that is incomplete at
  that point (#176), and `Check.checkWellTyped` runs on every unit.

The pin already elaborates these forms (the existing enum floating and
ABI frontend fixtures do), so a check of the AST's shape alone passes on
main. E3 keeps such shape checks (`…Frontend.lean` files) for
`lights.c`'s constructs, `++e`, `e += 1`, `switch (e)`, `(enum E)x`,
`f(e)` and `return e;`, and adds, separately, intake, lowering and
execution checks of the same programs that fail before E3's admission.
If a shape check fails, the request goes to the `lean-c-frontend-e1`
session through the coordinator.

## 8. C-SEMANTICS, TRUST and PLAN

- One new row, `c17-1351-1` (E2b): the C23 `bool`-backed enumeration's
  truth conversion, an extension. The C17 enum behaviours follow C17, with GCC's choice of
  compatible type (6.7.2.2p4, implementation-defined, already recorded
  as the frontend's `EnumInfo.compatible`). The departures are existing
  ones: `c17-3` (6.5p7) covers enum lvalues as it does any lvalue;
  the enum compatibility restriction of *Type
  compatibility* stays; and the extensions below (GNU wide enumerators,
  C23 `bool`-backed enums) are recorded where they are admitted.
  `c17-147` is not among them: #574 has lifted it (section 3.4,
  question 4), and enum loads inherit `Mem.LoadV.wide` in E2a.
  `c17-168` is retired in E1b, by the anchor convention (section 5).
- Each PR updates the prose its change makes false, listed in its body:
  in C-SEMANTICS, *Restrictions*, *Small constructs*, *Bit-fields*, the
  varargs, ABI and string-initialisation (`c17-139`) passages and the
  restriction table; `docs/design/SLICES.md` and `docs/PROFILE.md`'s
  slice lists; and the comment of `scripts/tracker/classics/lights.c`
  (E3).
- GNU enumerators outside `int` violate the constraint of 6.7.2.2p2. E3b
  records GCC 14's typing of them (section 11, ruling 2) in a
  C-SEMANTICS sentence beside ledger 191's GCC 14 choice and a TRUST.md
  line, with tests against gcc 14.
- The *Enumerated types and the floating types* section becomes part
  of *Conversions*. The "outside the semantics" sentences about enums
  (*Restrictions*, *Small constructs*, *Bit-fields*, the varargs and
  ABI sections) are rewritten in the PR that makes each one false.
- TRUST.md: the link-gate paragraph about `enumUnitsOK` shrinks in E3-i.
  No trusted rewrite is added, and none is removed, since none exists
  on main.
- PLAN.md: milestone 4's slice list gains *Enumerated types* (E3-i, E3-ii)
  through a PLAN PR for Kim.

## 9. Tracker effect

- The `enums-abi` row today has 9 programs and 1356 refusals
  (`slice.type`, `slice.conv`). `lights` was its only-blocker demo. E3-i
  lifts the scalar refusals, E3-ii the parameter and result ones;
  `lights` compiles since E3-ii, and `levels` (a named enumerated
  parameter of a variadic definition) since E5b; `opcall` (an implicit
  conversion from `enum op *` to `unsigned int *`) is the demo now.
- Quake's enum refusals (about 1600, plus most of about 4200 member
  messages, from ledger 188) are mostly members (`qboolean` in
  `trace_t` and others). So most of Quake's lift is E3-i (ruling 7). Quake also
  needed `-fcommon`, which Q7 PR 5 admits, before the tracker showed it
  past the driver.

## 10. PR plan, in order

| PR | trusted | content | depends on |
|---|---|---|---|
| **E0** | no (DOC) | this note | none |
| **E1a** | yes, mechanical | thread `es` through the table in 3.1, no `.enum` arm; all callers and proofs; behaviour unchanged | E0 ruling |
| **E1b** | yes | the `.enum` arms of the size and alignment functions; `typedSize` defers to them and `nameSize` is removed; `Linked.WF`, `InitBlock`, StartMem, Open.lean on the one query; #987's test; retire `c17-168` | E1a |
| **E2a** | yes | `chunkOf`/`accessOf` arms; loads and stores of multi-byte enums (one-byte ones stay refused, ruling 5); volatile enum events at the compatible type's width (`VolAbi.enum`, chosen over their exclusion); an enum load reaching the wide-pick rule `Mem.LoadV.wide` (question 4, #574 landed); `incDec` and the other `= .int k` sites; site table and SemTests | E1b |
| **E2b** | yes | `Conv` and `ConvInSlice` through `intKindIn`, `toBool`'s domain, the `bool`-backed destination, pointer/enum casts; delete EnumFloat.lean and `convEnumFlt`/`RedUB.enumFlt`; SemTests | E1b (parallel with E2a) |
| **E2c** | yes | `BindParams` and `entryVal` for enumerated parameters (K&R too); narrow `EnumParams`/`IntEnumCall` to enumerated parameters with no chunk (atomic, one-byte, bit-precise, incomplete); `DefCovered` for callbacks; colliding-index test | E2a, E2b (parallel with E3-i, ruling 7) |
| **E3-i** | partly (Slice, Typed, Driver) | `CType.slice? es`; `styOf? es T`; the lowering; the transport lemmas and proof; intake admits multi-byte scalar enums, arrays of them and enumerated members of structures and unions (the former E4): `Slice.memberOk` (through `memberEnumOk`), and `checkLinkReach`'s `linkFree` and `CLinkCheck.enumOK` (both through `linkFree`) narrowed from every enumerated member to the ones outside the slice (`memberEnumOk`: one-byte, `bool`-backed, bit-precise, 128-bit, incomplete and GNU-wide enums, enum bit-fields, and enumerated types in a member's function type stay refused there, with complex and atomic members, `CType.unmodelled`); Quake's member sites; frontend-boundary tests; tracker rules. Parameters, results and calls of enumerated type stay refused, at any depth of the signature (`CType.enumHeld` through pointers, arrays and atomic types: `sigPart?`, `enumSigReject`, `Typed.sigTyOk`) | E2a; E2b for the conversions it admits |
| **E3-ii** | partly (Slice, Typed) | intake admits enumerated parameters, results and calls; their argument and return lowering and its proof; `lights` in if its blocker is one of these; carry /var/tmp/q5-pr4-e2c-fixtures.patch (retmem-enum-param accept/reject), header changed to E3-ii (the patch is in E3-ii's follow-up issue) | E2c, E3-i |
| **E4** | yes (Slice) | aggregate copies with enum members: `copyTyOk`'s `.enum` arm (an enumerated member in when `enumSliceKind?` gives a kind), so structures holding one are assigned (C17 6.5.16.1p2), and, with Quake PR 4a (`Slice.retMemDefOk`, which asks `copyOk`), those its definition gate and the ABI return in memory (`retInMem`: more than 16 bytes) are returned (6.8.6.4p3; Quake's `trace_t` with `qboolean`; structure parameters stay outside the slice); the copy and result proofs over such members (`CopyFacts`' enumerated cases; `RetMemTests.unitQ_memRes`, a predicate fixture) | E3-i |
| **E3b** | partly | GNU enumerators outside `int` with GCC 14's typing (ruling 2), its C-SEMANTICS/TRUST lines and gcc 14 tests | E3-ii, E4 |
| **E5** | yes, each | one-byte enums' loads, stores and admission (3.4, with its predicate audit and pins: E5a); `va_arg` of an enum (with variadic definitions: E5b), `_Atomic enum` (E5d, after atomics admission A6), enum bit-fields (deferred to the bit-field intake); each with its own refusal until then | E3-ii; the owning milestone |

Test depth deferred from E1b's review (round 1), each to the stage that
exercises the path:

- E2a: an enum local's allocation, live and indeterminate, on ordinary
  block entry and on a jump into its block, and local array alignment
  just below and at the 16-byte threshold; non-volatile and volatile
  enum zero initialisation stepped from nonzero bytes (exact offset,
  four bytes changed, neighbours kept; the volatile event, a split array
  and the no-placement fallback); a unit-owned enum startup block
  (`InitBlock.objUnit`: owner, declared type, size, initialiser bytes,
  an implicitly zeroed last element); a thread-local packed
  `short`-compatible enum's `tlsBlockOf` block (size 2, alignment 2,
  birth, initialiser bytes); init coverage (`subobject`, `stepsCover`)
  of element 1 of a two-element `short`-compatible enum array (bytes 2
  and 3, not 1 or 4); a negative `initOKB` fixture (a
  shortened flattened initialiser); asm `m`/`=m`/`+m` operands of an
  aligned enum lvalue, an invalid lvalue and a register-output control.
- E2a also: `enum_env_block_size` for a used symbol (a reference to `a`,
  its membership in `Linked.syms`, a live 16-byte, 16-aligned block
  built, and the image interface's size for the same symbol).
- E2a (was E4): `LaidOut` and `PadStore` constructed for a structure with an enum
  member, with distinct enum, byte-member and padding contents.

Test depth deferred from the train-5 port's review (E1a merge of main
357b606df, focused round), each pair using one composite table with a
complete and an incomplete (or missing) enum entry, so that it fails if
a site passes another table:

- E2a (was E4): `Mem.argViewAt`/`argViewsAt` on `struct e` (an enum member, a
  `char`, padding): a resolvable dead-pointer fragment at byte 4 (the
  `char`) becomes its integer byte with the complete entry and stays a
  fragment with the incomplete one.
- E2a (was E4): `argFragsAt` on `struct e`: with the complete entry it drops a
  fragment at padding byte 5 and keeps one at byte 4; with the
  incomplete entry it keeps both.
- E2a (was E4): `Mem.argViewsFill` on `struct e` with a completion asking 0 at
  byte 4: the complete entry keeps the stored `char` value 7, the
  incomplete one may give 0 (`ExtPreOK`, `ExtPreSome`).
- E2a: `Slice.compInitStep`'s re-check without the volatile qualifier
  (mutation `c2c-slice-volrest-init`) on an automatic
  `volatile enum E a[2] = { A };` with `E` complete: the omitted
  element's zero step is found and sized (no spurious `slice.init`),
  which fails if the re-check reads `#[]`.

E1a is the collision risk. It is prepared now and lands in one go
right after #782 and #1141 merge: rebased then, with the coordinator told
before the push, so that the other trusted PRs touching Step.lean and
Expr.lean are held for that window. After E1b, E2a and E2b run in
parallel (ruling 6). Each trusted PR's token diff goes to
Kim through the coordinator before its push. None of E1–E5 touches
Correctness.lean's statement text. `Intake`, `srcOf` and `WF` are named
there and their definitions change, but their text does not. If one
does need a change, I stop and ask.

Estimate (proof-time guesses, unverified): E1a one day, E1b one day,
E2a–c two days, E3-i four to five days, E3-ii one to two days, E3b one day.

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
   4). E3b adds a docs/C-SEMANTICS.md line and a TRUST.md line recording
   the choice, and tests whose expected values are checked against
   gcc 14. The tests must tell the enum type from its compatible integer
   type, which `sizeof` and a conversion cannot: `_Generic(LOW, enum W:
   1, enum Other: 2, default: 0)` with `W` and `Other` distinct wide
   enums of the same compatible kind (gcc 14.2.1 gives 1), an ordinary
   enum in the same unit whose constants stay `int` (6.7.2.2p3), and the
   elaborated types. No new refusal is added; a wide enum whose
   compatible kind is 128-bit stays outside the slice by the existing
   `intKindOk`.
3. **E1a's timing.** E1a is prepared now and lands right after #782 and
   #1141 merge. It is rebased at that point, and the coordinator is told
   before the push, to hold the other trusted PRs that touch Step.lean
   and Expr.lean for that window.

Each semantic PR (E1b, E2a–c, E3, E4, E5) carries the affected-rules
table and tests that fail on the old rules (section 6).

From review round 1:

4. **`c17-147` and enums** (section 3.4). After E2a, a multi-byte enum's
   indeterminate read is `mixed`, as its compatible type's is, but the
   row's scope excludes enums today. Proposed: widen the row's scope to
   enumerated types in E2a (loads, compound assignment, `++`/`--`), and
   let E3 admit such reads as `unsigned int`'s are admitted today
   ("not yet kept out", #574), rather than add a refusal for enums only.
   **Ruled (ledger 196, Kim):** the row is not widened. #574 is fixed
   instead: a multi-byte indeterminate read picks an unspecified value,
   as `Mem.LoadChar.pick` does for a character read. The ruling had
   E2a pin the witness as "today: mixed; after #574: defined", and E3a
   not admit multi-byte enum reads of possibly-indeterminate storage
   until #574 landed. #574 has since landed (`Mem.LoadV.wide`, for a
   wide read of a block that is not `register`-like), so E2a's witness
   tests that an enum load reaches the current pick rule.

Rulings on the stage plan (22 Dec 2026, the coordinator):

5. **One-byte enums move to E5.** Packed enums whose compatible type is
   one byte have their sizes from E1b, but their ordinary typed loads
   and stores and their intake admission stay refused through E2a–E4,
   and land in E5 (section 3.4, with its predicate audit). A
   completeness limit.
6. **E3b.** GNU enumerators outside `int` (ruling 2, ledger 191) are
   split out of E3 into E3b, which lands after E4. The order is E1b,
   then E2a and E2b in parallel, E2c, E3a, E4, E3b; E5 is not on
   Quake's path.

Ruling on the remaining stages (23 Dec 2026, the coordinator):

7. **E4 folds into E3-i; E3a splits.** About 4790 of Quake's 4831
   aggregates refusals are enum-rooted records (2975 with `qboolean`
   alone). Their members cannot be admitted before E2a: today the
   semantics has no load of an enumerated object (`accessOf` has no
   `.enum` arm), so admitting `cls.demoplayback` would make its read
   stuck or undefined where C17 defines it (decision 72). Nor does
   admitting them alone lift anything: a member read is an enumerated
   lvalue conversion, refused until the scalar admission. So the
   members are admitted with the scalars in one intake flip, E3-i,
   right after E2a, and E2c runs in parallel with it. Parameters,
   results and calls follow in E3-ii, after E2c. The order is E2a,
   then E3-i and E2c in parallel, E3-ii, E3b; E5 as before. The
   semantic tests deferred to E4 (`struct e`'s layout, `PadStore` and
   argument views) move to E2a, which they exercise.
   (Coordinator, 2026-12-24.) Aggregate copies with enum members
   (`copyTyOk`) are not in E3-i: they are a new E4, after E3-i, so
   that a structure with an enumerated member is accessed member by
   member from E3-i and assigned whole from E4. E4 depends on E3-i
   alone, so it lands before or beside E3-ii and before E3b (ruling 6's
   order otherwise stands).
