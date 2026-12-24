# As defined as C17, within an explicit profile: design

Status: **design note** for decision 51:a (2026-12-17). It adds no Lean
code; PR 1 (#228) and PR 2 (#232), the convention and the profile record,
have landed; PR 3a moves the layout definitions into `Layout.lean`, PR 3b
adds the typed blocks' representation and PR 3c writability per bit; the
other representation changes below (PRs 3d to 5b) have no code yet.
It fixes the representation of a C17 profile, of typed blocks
and of abstract bytes, the order of the migration, the obligation each PR proves,
and how the work is split into PRs; implementation detail is left to
each PR (*Deferred to PR N*, section 9). Shared definitions
(`Mem`, `Block`, `AByte`, `Linked`, `Opts`) are restructured only after
this note is approved.

Inputs:
- `.decisions/resolved/51-as-defined-as-c17.md`, and the design audit of
  2026-12-17 (`.decisions/design-audit-2026-12-17.md`, sections P4, P5 and
  the concurrency note);
- PLAN.md (*The source semantics*, *Memory*, *Effective types*; *Language
  scope*), `docs/C-SEMANTICS.md`, `docs/PROFILE.md`, `docs/DRIVER.md`;
- C17 (N2176), cited, like docs/C-SEMANTICS.md, by N1570's clause and
  paragraph numbers (N2176 numbers some differently: N1570's 6.7.3p6
  and p9 are its p7 and p10), except where docs/C-SEMANTICS.md's
  opening lists a C17 number (7.17.7.4p3 here is C17's, which compares
  memory contents; N1570's p2 compares values);
- #162 (a non-volatile access to a volatile byte is undefined), merged
  into main as e42e9e881: its volatile ranges, its documented
  stricter-than-C cases (unreachable through the intake) and c17-124
  are main's baseline for PR 3 and PR 4, and PR 3 replaces the ranges
  as section 4.4 says;
- main's baseline from the PRs that touch the same definitions, all
  merged: #165 (atomics), #217 (bit-level footprints), #222 (`const` and
  `restrict` in the intake), #212 (initialiser store order) and #229
  (evaluation orders: deferred stores, `PendStore`) and #636 (decision
  49:d's one list of static objects, `Linked.statics`, each placed at
  its label's link address where the image gives one, `pins`); and the
  work still open: #149 (the concurrency note) and
  decision 49:d's mergeable storage (strings PR-A, not yet open).

Queued items this design absorbs (not to be done separately):
const-members, volatile-members-latent, struct-inherited-volatility,
init-inherited-vol, atomic-aggregates (with `AggsLaidOut` checking the
non-atomic type), cas-padding, per-bit determinacy, m10-memory-location
(as a type-derived attribute). Pointer subobject provenance (decision 52)
is a later task that builds on this one (section 8).

## 1. The principle

The goal is that the C semantics is **exactly as defined as C17, within
an explicit profile**. An execution of the supported domain that C17 defines stays
defined (that is the goal: the intake's documented refusals, such as
PR 5's atomic aggregates, are to keep the rest out; the documented
exceptions, which need not be all, are, among the entries whose
baseline is C17, docs/C-SEMANTICS.md's *Not yet kept out* entries, *Using an
indeterminate value* among them, and the blocking rows of its
less-defined table, such as `c17-129` and `c17-143`, whose
admitted spellings stay admitted until their fix lands), with one of the
outcomes C17 allows where it leaves the result unspecified (a character
read of unspecified padding gives some byte, never `wrong`). Everything
C17 leaves undefined, and every choice among unspecified outcomes, is
either:
- undefined in the semantics too, or left open among C17's outcomes; or
- fixed by the **profile**, a named record whose fields are the choices
  GCC makes selectable by flags (strict aliasing, FP contraction, loop
  termination, signed overflow) and `restrict`, which GCC can use
  without a dedicated flag and which 6.7.3.1p6 lets a translator ignore;
  or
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

PR 1 (#228) has landed the convention. Every entry of
`docs/C-SEMANTICS.md` that defines what C17 leaves undefined, or fixes
what it leaves unspecified (outside GCC's documented
implementation-defined choices, docs/PROFILE.md), ends with

> *More defined than C17 (clause): forbids* <the optimisation>.

(or *forbids no optimisation* (<why>)), and the less-defined part of
an inventoried entry names the tested intake refusal that keeps such
programs out, or a blocking follow-up (a refusal PR, or a semantic
fix while the spellings already admitted stay admitted), or, for a case no
syntactic refusal short of refusing common programs keeps out, says it
is not yet kept out (decision 72: "*Less defined than C17 (clause):
kept out by*", "*: blocking*" or "*: not yet kept out*", the last
listed under docs/C-SEMANTICS.md's *Not yet kept out*). The section
*The profile and its costs* lists every anchored entry (`c17-N`) of
both directions in a table, and indexes a selection of the less-defined
parts tagged without an anchor (the in-place sentences are the
inventory, as far as the decision-72 audit has tagged it; *Open for the
inventory*, section 9): the tagged entries are in one place,
beside the links to *Restrictions of the supported domain* and *Known
imprecisions*. Later PRs of this task update the entries
and rows they change, and give a new entry the next free anchor number.

## 3. Part 2: the profile

### 3.1 The record

PR 2 (#232) has landed the record, `VerifiedCCSpec/C/Profile.lean`: a
structure `Profile` with one field per choice (`aliasing : Aliasing`,
`restrict : Restrict`, `fpContract : FpContract`, `loops :
LoopProgress`, `overflow : SignedOverflow`), each field type an
inductive with exactly today's choice as its one constructor
(`unchecked`, `ignored`, `off`, `preserved`, `undefined`), and
`Profile.base`. An unsupported choice cannot be written. Each
inductive's doc comment names the constructors planned for it
(`Aliasing.effective`: 6.5p7 enforced; `Restrict.enforced`: 6.7.3.1p4;
`FpContract.within`: contraction inside one expression, 6.5p8;
`LoopProgress.assumed`: 6.8.5p6; `SignedOverflow.wraps`: `-fwrapv`).
Adding one is a later PR: the new constructor, the rules that read the
field, and the driver flag that selects it, for the fields GCC selects
by flags; `Restrict.enforced` has no GCC flag, and its PR settles how
it is selected (6.7.3.1p6 keeps `ignored` allowed).

Decision 70 (option b, subject to a pending check) was to add a field
`std` (`C99 | C11/17`, C23 later), read by a few rules and indexing the
choice oracle's `Allowed` (as written before CHOICE-ORACLE.md section
10's PR 2, which added it, `Std`'s `.c99` and `.c17`, read today by the
library clauses of the contracts; the choice oracle's use is later); nothing in this design assumes a single
edition, and "C17" here is that field's `C11/17` value, which applies
C17's wording to C11 too (compare-exchange comparing representations,
DR 431, not N1570's values).

### 3.2 Where it lives in the semantics

The profile is per unit (GCC's flags are per translation unit, and a
link may mix units compiled with different flags, but for the
trailing-array level, which S2a-0 of #1037 added: a link's units share
one, `Linked.WF.flexLevel`):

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
each unit (`srcOf`, section 3.3). No rule reads it yet: with one value
per field there is nothing to decide. (That was the state at PR #232.
Since CHOICE-ORACLE.md section 10's PR 2, the library clauses of the
contracts read the edition, `std`, of the calling unit's profile:
docs/C-SEMANTICS.md, *Edition-indexed library clauses*.) The rules that will read it get
the current unit from the context (`Ctx.act.unit`), as they get its
composite table now, except `restrict`, which C17 ties to a declaration
rather than to the code running. The semantics stays one relation,
parameterised by the program, so no `Red`/`Step` signature changes.

**`restrict`, for the PR that adds `Restrict.enforced`** (6.7.3.1). The
design that PR implements:
1. *Profile and lifetime.* An association belongs to the restricted
   object, established by the declaration of an ordinary identifier
   that designates it (6.7.3.1p1; for a member or element, that of the
   containing object). Its profile
   is that of the unit defining the object (independent of link order
   and of the declaring units), and its lifetime is one execution of
   the associated block: the declaring block or function body, or
   `main`'s block for a file-scope or block-scope `extern` declaration
   (6.7.3.1p2). Obligations are keyed by object and block execution, so
   a recursive call (of `f`, or of `main`) has its own association
   while the outer one stays active. A recursive call's return from
   `main` ends only its own block execution; the return from the
   initial call ends `main`'s associations (5.1.2.2.3p1; `atexit`
   callbacks are outside them); a call of `exit` inside
   `main` keeps it (5.1.2.2.3).
2. *Not enforced* (more defined than C17, named under the convention):
   objects the environment defines; in an open execution, the
   file-scope and block-scope `extern` associations, whose `main`
   lifetime the open state does not know.
3. *Unknown relations.* A pointer whose based-on relation the semantics
   cannot know (one arriving from the environment, formed by
   `Conv.intToPtr`, or decoded from integer bytes by
   `Mem.Decode.ptrInts`) has an unknown relation to every association
   active when it arrives, as does a value computed under a control or
   data dependency on `P` (other than pointer arithmetic and the
   operations 6.7.3.1p3 counts), unless repointing `P` is shown to
   change it. An access of unknown relation, and every environment
   access, is taken as based on whichever restrict pointer it could be:
   it is never a violation itself, never conflicts with an obligation,
   and never sets one up; an environment or unknown write still counts
   as a modification ("by any means"). An access through an lvalue
   formed from a load of `P` itself (`*P`, `P[i]`) is always based on
   `P`. A pointer value loaded from memory carries the relation of the
   value stored there (after `*slot = p`, `**slot = 2` is based on
   `p`), but gains none from the address it was loaded through
   (6.7.3.1p3's footnote: for `int **restrict p`, `p` and `p + 1` are
   based on `p`, the values of `*p` and `p[1]` not thereby).
4. *Obligation.* A known access based on `P` to an object `X` that is
   modified in the block execution sets up `P`'s obligation, over `X`'s
   value bits (a bit-field's own bits, as `bfTouch` has them; the value
   bits of `X`'s scalar leaves otherwise, without padding, `PadAt.flt`
   and `PadAt.cplx` included, 6.2.6.1p6). Any access by the semantics
   in the same execution, earlier or later, whatever its lvalue type
   (character accesses and `memcpy` included), that accesses `X` (by
   designation, or a representation view of it, with overlapping bits)
   and is not based on `P`, is a violation; the check runs over
   the execution's recorded accesses when the obligation becomes known.
5. *The rest of 6.7.3.1p4.* A `const`-qualified pointee type, recorded
   from `P`'s declaration, makes any modification of `X` undefined.
   Once the obligation is set up, every modification of `X` also counts
   as modifying `P`'s own object, for every association active when the
   modification happened (each modification is recorded with those).
   The transfer condition (6.7.3.1p11's example) is part of the
   obligation, checked over the whole block execution: assigning or
   initialising `P` with a value known to be based on another restricted pointer `P2` (not `P`
   itself: `++p` is no transfer) is undefined unless `P2`'s block
   began before `P`'s or ended before the assignment; a value of
   unknown relation is no transfer.
The unknown and unenforced cases are more defined than C17, named under
the convention, until the boundary carries based-on information.

### 3.3 Options, driver and the statement

PR 2 (#232, merged as 69306c5b6) has landed this part: `Compile.Opts`
has `profile : C.Profile` (no default), the driver classifies each flag
of the five families by the profile it selects (docs/DRIVER.md, *The
profile*, has the table; a flag that asks for less than the supported
profile defines, `-ffp-contract=fast` or `-ffinite-loops`, is compiled
under the stricter value, sound by refinement, Q5), and Correctness.lean's
`srcOf` sets `profile := fun u => (units[u]?.map (·.1.profile)).getD
C.Profile.base`, as Kim approved (decision 58:a). `WF` is unchanged.

One obligation carries forward. The proofs that state facts of
`Proof.Lower.srcL ps` (`fun _ => Profile.base`) and use them at `srcOf
units` (`chain_form` in `VerifiedCC/Proof/Lower/Statement.lean`, applied
in `Main/Compose.lean`'s `lower_correct_proved`) go through because no
predicate or transition they use reads `profile` yet (with an
abstract `units`, `srcOf`'s lookup does not reduce to `fun _ =>
Profile.base`). The PR that adds the first reader of a field, whether
or not it adds a second value, makes `srcL` take the profile (as
`lower_syms`, `resolve_refOf`, `ofAbiRet_lc` and
`ofAbiRet_c` already do). The edition was that first reader:
CHOICE-ORACLE.md section 10's PR 2 made `srcL` take the profiles
(`srcL ps`, with the class `Profiles ps`), and the Lower proof uses the
supplied ones.

## 4. Part 3: typed blocks

### 4.1 Layering

The attributes are needed by `Mem.Store` (writability), so the layout
functions must sit below `Mem.lean`. PR 3a moved the layout definitions
of `Value.lean`, `Float.lean`, `Complex.lean` and `Mem.lean` (`objSize`,
`objAlign`, `layoutSize`, `memberCovers`, `PadAt`, `LaidOut`, `FFmt`,
`fltFmt`, `cplxFmt` and their helpers; the list is under *Deferred to PR
3*) into a new module `VerifiedCCSpec/C/Layout.lean` (imports
`LeanCFrontend.Ast.Program` only), unrenamed and with their behaviour
unchanged; `Mem.lean` imports it. PR 3b adds to it `ObjType`,
`DeclTy`, the enum-aware layout (`typedSize`), `Sub`, `Leaf` and the type-level
attributes below; the block-level forms (`Block.ConstAt` and the
others) depend on `Block` and go with it in `Mem.lean`. The typed attributes size
an enumerated member through a new enum-aware layout that reads
`ObjType.enums` (the compatible integer type, 6.7.2.2p4); `layoutSize`
keeps giving no size for `.enum`. `typedSize` sizes a complex type by
the target's complex layout, as `objSize` and `sizeof` do (`layoutSize`'s
twice the real type's size is the padding rules' view; the two agree on
x86-64 but not on every `Target`), so that every size `objSize` gives,
`typedSize` gives too. An atomic type has its recorded size only once
its base has a size: an atomic type whose base is never completed
records size 0 (lean-c-frontend `docs/AST.md`, *Atomic types*, which
also gives it its base's size once the base is completed) and is
incomplete, as its base is (6.2.5p1, p22; 6.7.2.4), so it is no
complete declaration for an environment object. `Subobject.lean` keeps its computable `subobject` and
`bfSubobject` for the initialisation steps; an untrusted lemma ties them
to the relation `Sub` below (`sub_of_subobject_root`,
`sub_of_bfSubobject_root`, `VerifiedCC/Proof/CStep/Sub.lean`): the
subobject `subobject` finds is the `Sub` subobject at the same path,
offset and type.


### 4.2 The declared type

```lean
/-- The declared type of an object (C17 6.5p6), with the tables that
interpret it: the unit's composite and enum tables, and the unit they
are from (`Linked.CompatBy` tells two same-tag, same-layout entries of
one unit from matching entries of two units). -/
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
  /-- An object. `writable` is `false` only for read-only storage whose
  declared type is not available (`EnvStatic`'s read-only blocks, `ty =
  unknown`) and, until strings PR-A introduces `mergeable`, for a string
  literal's block (6.4.5p7); a `declared` block's `const` otherwise
  comes from its type (`ConstAt`). -/
  | object (writable : Bool)
  /-- Mergeable read-only storage (decision 49:d): a string literal
  (6.4.5p7) or a file-scope compound literal of `const` type or an array
of `const` elements (6.5.2.5p7),
  initialised once before the program starts; writing it is undefined
  because of the kind. How such blocks are merged is strings PR-A's
  design. -/
  | mergeable
  | function (unit : Option Nat) (sym : String)

structure Block where
  ...                                       -- size, align, contents, alive, addr, exposed, born, died, shared
  kind : BlockKind                          -- default removed
  owner : Owner
  /-- `declared O`; `untyped` for storage with no declared type, where
  6.5p6's rules apply (allocated storage, `alloca`, the argument
  strings), and for a function; `unknown` for storage whose declaration
  status or declared type is not available (the environment's private
  static storage and announcements, section 4.5). -/
  ty : DeclTy                    -- `declared (O : ObjType) | untyped | unknown`
  /-- The effective type of each byte of storage with no declared type
  (6.5p6): a type, an offset in it, and the object occurrence the tag
  belongs to. A store setting an effective type takes a fresh
  occurrence; a copy re-bases it: a byte tagged `(T, i, o)` copied to
  offset `d` of block `b` gets the occurrence for the key `(o, k, b, d -
  i)`, with `k` the source subobject's member designation and `d - i` an
  `Int`, fresh on the key's first use. So a whole copy is one
  occurrence, chunks of one subobject copied separately reunite, and an
  object assembled from halves of two copies has two, taking the
  run-by-run check. Representation only: every allocation sets `fun _ =>
  none` (the field's default; `InitMem.noEff` states that the initial
  memory holds no stored tag: a declared object's effective type is its
  declared type, 6.5p6, which `ty` records), and no rule reads or sets
  it until the PR that enforces 6.5p7 (coordinator ruling on Q3). -/
  eff : Nat → Option (ObjType × Nat × Nat) := fun _ => none
```

`Mem.alloc` takes all of them, with no defaults: its signature after
PR 3 is `Mem.alloc m size align ty kind owner regLike`. The existing
defaults of `kind`, `owner` and `regLike` go; `regLike` (#532,
`Block.regLike`, C17 6.3.2.1p2) stays an argument, each caller passing
what it passes on main (`regLikeIn` for an automatic local, `false`
elsewhere). Until PR
3d it also takes #162's `volatile` ranges (PR 3b's signature is
`Mem.alloc m size align ty volatile kind owner regLike`); PR 3d removes
only that argument, and #162's `Block.volatile : List (Nat × Nat)`
disappears (section 4.4).

Read-only-ness of literals and mergeability are properties of the
storage, not of the type (for two `static const int` objects `a` and
`b` with equal values, `&a != &b`, 6.5.9p6, and an ordinary string literal's
type is `char[N]`, 6.4.5p6), so they are the `BlockKind` constructor
`mergeable` (coordinator ruling on Q2; strings PR-A introduces it). It
is for string literals, which have static storage wherever they appear
(6.4.5p6), and for file-scope compound literals only: a block-scope
compound literal is initialised again at each evaluation (6.5.2.5p5,
p6, and p15's example),
so two that agreed when placed can come to differ. A block-scope `const` compound literal is an
`object true` block made read-only by `ConstAt` (this narrows Q2's
ruling to file scope; coordinator accepted, with a *Known imprecisions*
entry). Until the frontend marks its synthetic file-scope literal
objects, they are `object true` like named ones, which is only more
defined. Per-byte writability is "the kind allows writes ∧ ¬`ConstAt`"
(section 4.3).


### 4.3 Subobjects and per-byte attributes

One relation describes where the subobjects of an object of type `O.type`
and `n` bytes are, with the qualifiers each inherits (6.5.2.3p3: a member
of a qualified structure or union has the qualified type; 6.7.3p9:
qualifying an array type qualifies its elements), and `Leaf` gives
the leaves: the scalar subobjects of `Sub` and the named bit-fields of
its structure and union subobjects (`Leaf.bitField`; a bit-field is no
`Sub` subobject, its containing aggregate is), plus explicit
representation witnesses for padding and for the bits of a union that a
shorter alternative leaves uncovered, so every bit of the type's own
bytes, and of each whole flexible array element past them, has at least
one leaf (6.2.6.1p4, p6, p7; the bytes past both the type's own and the
last whole element have none, except the reserved byte of a type of no
bytes, `Leaf.tail`) and no universal qualifier check holds vacuously
inside the object. The domain is the types C17 defines: a structure or
union with no named member (GNU's `union { unsigned :31; }`, undefined
by 6.7.2.1p8) has bytes with no leaf.

```lean
/-- `Sub O n path o t q`: the object of type `O.type` and size `n` has,
at designation `path`, a subobject of type `t` at offset `o` with
inherited qualifiers `q`: the
object itself, every member and element of a structure, union or array
subobject (each union member an alternative), recursively, so an
intermediate aggregate (`a[1]` of type `struct Inner` in `struct Outer
{ struct Inner a[2]; }`) is a witness for an aggregate access. -/
inductive Sub (O : ObjType) (n : Nat) : List SubobjectStep → Nat → QualType → Quals → Prop
/-- `Leaf O n j k path o t q`: bit `k` of byte `j` of an object of type
`O.type` and size `n` lies in its subobject of type `t` at offset `o`
(the witness carries its bit coverage, so two bit-fields sharing a
byte are told apart), whose qualifiers,
with those of every structure, union and array enclosing it, are `q`, and
that is a leaf: a scalar (or atomic) object, a named bit-field (the bytes
holding its bits), or, per bit, the padding of the innermost structure
or union covering `j`, with the enclosing qualifiers. A byte of a union
has a leaf through each member covering it and, for each bit some
member does not cover, one for the union's own representation (an
`unsigned char` view with the union's qualifiers), so a bit beyond a
shorter member keeps an unqualified candidate. The elements of an array
of unknown size (a flexible array member, `extern int a[];`) are those
that fit in `n`; a flexible array member's bytes inside the structure's
size are also padding of the structure (`PadAt.fam`, 6.7.2.1p18), so
they keep a padding leaf, with the structure's inherited qualifiers,
beside the element leaves. -/
inductive Leaf (O : ObjType) (n : Nat) : Nat → Nat → List SubobjectStep → Nat → QualType → Quals → Prop
```

Both relations are indexed by the designation, the path of members
and indices (the frontend's `SubobjectStep`s, outermost first), so a
path selects its witness even where two subobjects share an offset, a
type and qualifiers (`union { struct S a; struct S b; }`); decision 52's
designation is that path (section 8). A path's composite indices are
those of the block's own unit (`ObjType.comps`): a designation formed
in another unit, through a compatible declaration of the type (6.2.7p1,
6.5.2.3p3: it designates the same member), is translated through the
linked compatibility of the two units' entries (`Linked.CompatBy`)
before it is looked up, which is decision 52's to define: both fields
of each `.member` step are translated, the composite index and the
member's ordinal, through the rooted member correspondence, since
compatible unions may list their members in different orders
(`union U { const int c; int i; }` and `union U { int i; const int c; }`,
6.2.7p1), and `u.i` must keep naming `i`. The path vocabulary has no
step for the parts of a complex object (`__real__ z`, `__imag__ z`, a
GCC extension the semantics models in `Red.complexPartLoc` and the
intake refuses): until decision 52 adds one, an lvalue or pointer to a
complex part designates the whole complex object, which is as qualified
as both its parts (6.2.5p13), so no check is less strict than C17's.

The storage extent of a path is derived, not stored: for a path whose
type has a size it is `[o, o + size)` from the `Sub` witness's offset
`o`; for a flexible array member (an incomplete array type, which
`objSize` does not size, 6.7.2.1p18) it runs from `o` to the end of the
containing allocation, `n`, rounded down to whole elements, as `famElem`
admits them (for one deeper in a union, to the end of its structure,
`famElemIn`). The rounding assumes a positive element size: GNU's
`struct { int n; int a[][0]; }` (a zero-size element, which 6.7.6.2p1
excludes) has an element at every index, all of no bytes, so they give
no leaf and the extent is empty. That extent is the object's storage; the bound of pointer
arithmetic is a separate datum (section 8).

`famElem` admits the elements that fit in the block, and for an
incomplete array deeper than a member of the object (a flexible array
member of a structure that is a union's member) `famElemIn` admits
those that also fit in that structure's own size. For a flexible
array member this is more defined than 6.7.2.1p18: there the
replacement array may not make the structure larger than the object, so
`struct { long n; char a[]; }` in 9 bytes has an `a[0]` whose address
may be formed but which may not be accessed, while here it is a stored,
accessible element (GCC's layout of the member). A structure with a
flexible array member that is a union's member (6.7.2.1p3 allows it) has
no elements past its own size (those within it are elements: the
replacement array fits there): a model choice, since a union's
representation leaf for a bit past an alternative would otherwise
compete with the elements' qualifiers at every depth of unions; such a
union is written through as through its other members. An unnamed
bit-field is no alternative of a union for its representation leaves:
the model treats its bits as padding, as 6.7.2.1p12's footnote
describes it, and 6.7.9p9 leaves unnamed members out of
initialisation, so `union { const unsigned c; unsigned :0; }` is
`const` at every bit of `c` (memory locations treat it separately,
3.14). The leaf of a
byte past the type's size (`Leaf.tail`) is only for a type of no bytes,
the reserved byte of section 4.5's zero-size VLA. So every bit of the
type's own bytes has a leaf, and so does every bit of each whole
flexible element past them; a byte past both the type's own bytes and
the last whole element (a partial trailing element's, outside the
structure's own padding) has none, and no attribute holds there. The block-level forms (`Block.ConstAt` and the
others) hold only for bytes of the block, so a declared type larger than
its block (an environment object's, sized by a declaration the
size-premises cannot size) says nothing past it.

The attributes are what holds **of every leaf covering a bit** (the
same reading as `PadAt`: in a union, a byte of a `const` member is also
a byte of its other members). Bit-fields of one structure that share a
byte all exist at once, so the attributes are of bits: a write is
checked on the bits it writes (a character store writes all eight, so
in `struct { unsigned a:1; const unsigned b:1; }` it writes `b`'s bit
and is undefined, 6.7.3p6), and volatility of an access on the bits it
reads or writes:

```lean
def HasLeaf (O : ObjType) (n j k : Nat) : Prop := ∃ p o t q, Leaf O n j k p o t q
def ConstAt (O : ObjType) (n j k : Nat) : Prop :=
  HasLeaf O n j k ∧ ∀ p o t q, Leaf O n j k p o t q → q.const = true
def VolatileAt (O : ObjType) (n j k : Nat) : Prop :=
  HasLeaf O n j k ∧ ∀ p o t q, Leaf O n j k p o t q → q.volatile = true
def AtomicAt (O : ObjType) (n j : Nat) : Prop :=
  (∃ k, HasLeaf O n j k) ∧ ∀ k p o t q, Leaf O n j k p o t q → ∃ b s a, t.ty = .atomic b s a
/-- A memory location (3.14) of the object, as its designation (the
path of members and indices) and the bits it covers in each byte: a
scalar leaf, an atomic object as a whole (aggregates included, a model
choice: 6.5.2.3p5 makes its members inaccessible), a maximal run of
adjacent nonzero-width bit-fields of one structure, or a union's
nonzero-width bit-field member on its own. Two union bit-fields over
the same bytes are two locations; how accesses to overlapping
alternatives conflict (5.1.2.4p4) is the concurrency milestone's
(#149). -/
inductive MemLoc (O : ObjType) (n : Nat) : List SubobjectStep → Nat → Nat → Prop
```

(`MemLoc O n path j k`: bit `k` of byte `j` lies in the location
designated by `path`.) Each attribute also asks for a leaf: a bit with
none (a type with no layout) would otherwise be `const`, volatile and
atomic vacuously.

and the block-level forms, with the untyped case:

```lean
def Block.ConstAt (blk : Block) (j k : Nat) : Prop :=
  match blk.ty with | .declared O => j < blk.size ∧ C.ConstAt O blk.size j k | .untyped | .unknown => False
/-- The bits `mask j` of each byte `j` in `[off, off + n)` may be written
(`mask j = 255` for a byte store, the field's bits for a bit-field). -/
def Block.WritableAt (blk : Block) (off n : Nat) (mask : Nat → BitVec 8) : Prop :=
  blk.kind = .object true ∧ ∀ j k, off ≤ j → j < off + n → (mask j).getLsbD k → ¬ blk.ConstAt j k
-- likewise Block.VolatileAt, Block.AtomicAt, Block.MemLoc, each for a byte j < blk.size
```

These are `Prop`s defined by inductive relations, so no fuel is needed,
and `Decidable` instances are not part of the trusted text.

Why "every leaf": an access through an lvalue refers to one of the
subobjects at its address (6.5.2.3, 6.7.3p6), and with pointers that
carry only a block and an offset the semantics cannot always tell
which; the every-leaf reading makes an access undefined only when every
reading does. Where the expression still supplies the member, the
designation decides instead: for volatility, as #162 has it
(`namedObj`, `ptrObj` and `addrObj` recover the member through
qualification casts, `RedUB.volObj` and `RedUB.volCopy` use it), and
PR 3 keeps that recovery, also for a known designation of a flexible
array element. For `const`, main has no designation check and PR 3
adds none. The every-leaf reading is therefore more defined than C17,
named under the convention (it forbids using 6.7.3p6 to eliminate a
path that makes such an access), in these cases; decision 52's
subobject provenance makes those with a member designation exact, and
a copy or store of a whole object (a structure over its flexible
member, a union whose writable witnesses come from any alternative
other than the one last stored) waits for a further rule (section 8):
- a volatile designation actually lost (a pointer to `u.v` for `union
  { int i; volatile int v; } u` saved and used through `int *`);
- a `const` leaf with an overlapping writable one, known designation or
  not (`*(int *)&u.x = 1` or `memcpy((void *)&u.x, &src, sizeof u.x)`
  for `union { const int x; int y; } u`; c17-6, c17-15);
- a flexible array's `const` elements inside the structure's size,
  which take the padding witness, through `&s` or `&s.a[0]`;
- one access taking its witnesses from different alternatives, bit by
  bit.

### 4.4 What each attribute is used for, and the folded items

- **Writability** (`Block.WritableAt`) replaces `blk.isWritable` in
  every rule that modifies bytes, asked of the bits written: `Mem.Store`,
  `Mem.StoreAgg`, `Mem.CasWriteBack`, `EnvOps.write` (and `EnvBadOps`:
  a refused environment write is a contract violation, as today), #229's
  deferred store (`Red.pendFire`), and the rules that write bytes
  directly (`Red.memcpy` and the other `setBytes` callers, the bit-field
  stores), and the checks that grant write permission before a store,
  with their failure rules (`AsmArgs.outMem` binding a memory output,
  and both permission branches of `AsmAccess`). A compare-exchange asks
  it of the whole atomic operand on failure too, as today; an aggregate
  compare-exchange (section 7) also asks it of `*expected` on failure
  (an ISO-form success with a read-only `*expected` stays defined, lvcc's
  more-defined extension, c17-65, under #267's `atomic.weakCas`), the
  scalar rule as on main. For
  `WritableAt`, initialisation is not modification (6.7.9; its stores
  still count for rules that track modifications, such as `restrict`):
  the initialisation writes (`Initialise`/`InitAgg`, `Red.litZero*`,
  `Red.litString`, `Red.litStartAgg`, `Step.initAgg`'s prefill, the
  bit-field initialisation rules) ask no `WritableAt` and keep writing
  `const` subobjects; their kind check stays. A zero-length copy
  (`Red.memcpyZero`) writes no bits and keeps its own checks (7.1.4p1,
  7.24.1p2: the storage kind, `ZeroArg`, a valid pointer) plus one
  conservative constness rule: undefined only when every
  interpretation `ZeroArg` admits is read-only storage, judged by its
  bytes' `ConstAt` (PR 3c judges each candidate by its whole block:
  undefined only when every bit of the block is `const`, since a pointer
  at a `const` member may also designate its writable enclosing object;
  main already records the pick when a pointer still
  ambiguous after `Mem.norm` has only one interpretation that is a
  valid destination, `Mem.ZeroPick`; the profile's per-candidate check
  is to be the predicate `ZeroPick` is given: if it rules out one
  candidate alone, the other is recorded, and if it rules out both the
  copy has no step and records nothing). That is more
  defined than C17 for a pointer to a `const` member, named under the
  convention (c17-7), until decision 52.
  `objKind` and `localKind` go: the block's type says it. `constObj`
  stays as the declaration-level check `Correctness.writableNames` uses
  for linking, and as the kind of an object no unit defines: read-only
  storage (`object false`) when every declaration of it is `const`
  (`InitBlock.objEnv`, exactly `writableNames`' complement; a definition
  that is not `const` would be incompatible, undefined by 6.2.7p2), since
  its declared type may have no layout or be smaller than its block, so
  `ConstAt` cannot say it. The startup bridge's premise
  (`StartBlock.writable`, which proved a symbol writable from `.object
  true`, now also the kind of `static const int x = 1` and `__func__`) is
  restated for the blocks a store may write (PR 3c: `Bridge.wSel`, a
  writable kind and not `const` at every bit by `Block.allConstB`): such
  a block is no initialised read-only object of the units. The lowering
  places a `const` definition in `.rodata` only when the untrusted check
  `Compile.constCovered` (bounded by fuel, sound by
  `Proof.CStep.constAt_of_constCovered`) finds every bit of it `const`,
  so that a store `WritableAt` allows never meets a read-only section,
  and in `.data` otherwise (an enumerated type, or a type nested deeper
  than the fuel; no frontend layout invariant is assumed).
  **const-members**: `struct { const int k; int x; } s; s.x = 1` is
  defined and `*(int *)&s.k = 1` undefined (6.7.3p6), so #222's refusal
  of `const` members can be lifted by a later intake PR, once
  `Red.litStartAgg`'s `constObj` guard is replaced and the environment
  and asm byte writes (`EnvOp.write`, `AsmOps.write`, whole bytes) can
  update a byte that also holds a `const` bit-field (a masked boundary
  write, or a targeted refusal of such layouts at those boundaries).
- **Initialisation with the prefill** (`Step.initAgg`; a compound
  literal's `Red.litStartAgg` keeps main's rule unchanged, `stepsCover`,
  c17-43 and c17-44, on first evaluation and re-evaluation alike, and
  its `¬ VolPart` premise, so volatile compound literals stay
  excluded). On fresh storage (a per-object flag, set at scope entry and cleared
  by any store or by the end of the initialisation) today's prefill
  stays, except the volatile mask: every bit outside the masked bytes
  is zeroed before the initialiser's steps, padding of volatile
  aggregates included (a plain write, no event: padding is no scalar
  object). The mask is the scalar leaves of every volatile-qualified
  subobject (own or inherited qualifiers) on the alternatives the
  initialiser selects (a whole-value union initialiser masks every
  member's volatile leaves; flexible array elements are not masked,
  6.7.2.1p18). An initialiser that could read a masked byte would read
  an indeterminate byte where main reads 0, so PR 3 refuses at the
  intake an automatic object's non-constant initialiser when the object
  has a masked byte (a less-defined tag names it; main refuses all such
  programs already, coordinator 2026-12-17).
  On a re-entry in the same lifetime (a backward `goto`, or a first run
  after a jump past the declaration and a store into the object),
  C17 reads the previous values (6.2.4p6, 6.8p3), so the prefill zeroes
  only bytes outside the mask that are indeterminate (a zero choice for
  bytes C17 leaves indeterminate, c17-11; in PR 4, by #267's read
  classification, so an oracle-stable union tail keeps its value) and
  determinate bytes keep their values until the member stores, which
  zero the padding and union tails not written since the initialiser
  began (c17-12); c17-11's *Less defined* tag is removed. The eventful stores
  follow the initialiser list's order (6.7.9p19, #212), which the
  pinned frontend does not keep for designators, so the driver's
  designator refusal (`Driver/VolInit.lean`) extends to every type
  with a volatile part before volatile members are admitted. The compiled side meets only fresh storage, so
  `C.initPre` and `Lower.initPreL` keep their prefill, narrowed only by
  the volatile mask.
- **Volatility** (`Block.VolatileAt`) replaces #162's `Block.volatile`
  ranges in their shared users (`VolTouch`, `BFTouch`: `RedUB.volObj`,
  `RedUB.volCopy` and the other callers) and the allocation premises.
  **volatile-members-latent**: #162's over-strict cases (C-SEMANTICS
  *Volatile accesses*) are judged by the per-bit attributes instead, and
  PR 3 lists by rule and fixture which become defined.
  **struct-inherited-volatility** and **init-inherited-vol**: `Leaf`
  carries inherited qualifiers, and the initialisation steps
  (`Step.initStore`, `initZero`, `initZeroVol`, `initZeroSplit`) make a
  volatile write exactly where the initialised subobject is volatile,
  judged by the step's path (`pathQuals`, which tells overlapping union
  members apart), not by `VolatileAt`. As on main, volatile bit-fields
  stay excluded (`bfSubobject`), a string step under volatility stays
  stuck, and a complex member volatile only by inheritance keeps main's
  plain writes (`VolAbi` has no complex case), named as an imprecision;
  an enumerated or x87 `long double` member has no initialisation rule
  on main (`Step.initV` needs `accessOf`, which has no case for them)
  and stays without one.
  `Step.initAggV` gets a rule for an aggregate value stored into a
  subobject with volatile parts: one volatile store event of the
  aggregate's bytes, not one per leaf (a `Val.agg` has no active
  member). `initZeroSplit` extends from arrays to structures and
  unions: members in layout order, volatile scalars by volatile writes,
  a union's first named member only (6.7.9p10), the rest of its
  representation and all padding by plain writes (c17-12 kept). A
  subtree with a volatile leaf that has no store rule is zeroed by one
  plain write, without its volatile events; an initialiser that reaches
  it over a volatile part is refused at the intake once volatile
  members are admitted.
  A byte copy whose operand still names a member keeps #162's
  designation check (`RedUB.volCopy` with `addrObj`). An aggregate
  access through a non-volatile lvalue to an object defined volatile
  (`*(struct S *)&v = w`) is undefined (6.7.3p6), judged by the
  designated object's qualifiers; with the designation lost (until
  decision 52), over the candidate designations (the `Sub` subobjects of
  the accessed type at that offset and every declared subobject or
  object containing the access), undefined only when some candidate
  exists and all are volatile: more defined than C17, named. This
  replaces #162's range-based `RedUB.volAgg`. An aggregate copy with a
  volatile part (`a = b` for `struct S { volatile int x; }`) stays
  outside the semantics, as on main.
- **Atomicity** (`Block.AtomicAt`) and **memory locations**
  (`Block.MemLoc`): not used by the sequential semantics, whose
  6.5.2.3p5 check (section 7) reads the typed `Sub` candidates instead
  (a byte of `union { _Atomic(struct S) a; long l; }` is not `AtomicAt`,
  yet a `struct S` access there has only `a` as a base). They are the type-derived inputs
  of the concurrency milestone (#149). **m10-memory-location** is
  `MemLoc`. Sequencing (6.5p2) stays per scalar object, as #217 has it;
  #217's interim bit-field/character rule is revisited with decision 52
  (section 8).
- **Effective type** (`Block.eff`): the field only, `none` everywhere
  (Q3 ruling). The PR that enforces 6.5p7 (`Aliasing.effective`) checks
  every non-character access, loads and stores: in a declared block
  against the selected `Sub` witness (the declared aggregate subobject
  for an aggregate access, `o.a[1]`'s `struct Inner`; the scalar leaf
  for a scalar one), and against the tags in an untyped one. Its rules:
  - a store by a non-character lvalue into untyped storage sets the
    tags of the bytes it writes (6.5p6) and is checked with the
    effective type it establishes, not against the old tags (after an
    `int` store, `*(float *)p = 1.0f` retags and is defined), except an update of a
    subobject of an object the tags already give (its type, up to
    qualifiers and signedness), which keeps the enclosing tags; a copy
    (`memcpy`, `memmove`) follows the same update rule, and otherwise
    gives the destination the source's effective type, re-based to the
    designated source subobject when known; a bit-field store tags with
    the structure or union holding the field; `CasWriteBack` gives
    `*expected` the operation's non-atomic type;
  - an access first selects the object accessed (by the lvalue's known
    designation; otherwise the scalar leaf at its offset, or for an
    aggregate any subobject at its offset of its size, more defined
    until decision 52), then applies 6.5p7 to it, comparing unqualified
    types;
  - character accesses (6.5p7) and untagged bytes (6.5p6's last
    sentence) accept any access;
  - tags of one object covering the access are checked in that object;
    otherwise run by run, under one coherent choice of union
    alternatives, each run checked against every leaf of the accessed
    type it overlaps;
  - a character-wise copy loop cannot carry tags; the enforcing PR makes
    a character value carry them, or records the destination as
    untyped (more defined, named under the convention).

### 4.5 Allocation sites

| Site | `ty` | `kind` |
|---|---|---|
| symbol defined by a unit (`InitBlock.objUnit`) | its definition's type | `object true` |
| object no unit defines (`InitBlock.objEnv`) | the declaration's type (6.2.7p2), completed by a compatible complete declaration when a unit has one, the linked completion feeding declaration validity (`Linked.WF.objTypes`) as in section 7; an incomplete array is laid out as an array of its element type over the block's size, keeping the element qualifiers (6.7.3p9); a type whose layout is unknown everywhere cannot occur today (`DeclTypeOK`) | `object true` |
| function (`fnUnit`, `fnEnv`) | `untyped` | `function` |
| string literal (`StrBlock`) | `T[N]`, `T` the literal's element type (6.4.5p6) | `mergeable` once strings PR-A has introduced it; until then `object false`, as today |
| `__func__` | `const char[N]` (6.4.2.2p1) | `object true`, read-only through `ConstAt`; never `mergeable` |
| automatic object, parameter (`AllocLocals`, `BindParams`) | its type | `object true` |
| compound literal at block scope (`AllocLocals`, the frontend's synthetic local; `Red.litStart*` evaluates it) | its type | `object true` (a `const` one read-only by `ConstAt`) |
| compound literal at file scope (a synthetic static object of the frontend) | its type | `mergeable` if its type is `const` or an array of `const` elements (6.5.2.5p7), once the frontend marks such objects and strings PR-A has introduced `mergeable`; else `object true` |
| VLA (#157) | its type instantiated with the bounds' values at the declaration (6.7.6.2p5); the block's extent stays `vlaBytes`, at least one byte: GNU's zero-size `int a[n][0]` keeps its reserved byte, with a leaf of its own carrying the element type's `const` (as `vlaKind` reads it) and never `volatile`, as on main | `object true` |
| `alloca`, argument strings and the `argv` array (`Mem.allocArg`) | `untyped` | `object true` |
| an environment announcement (`EnvOps.alloc`), which can denote a fresh allocation or an existing foreign static | `unknown`, like the environment's static storage (`EnvOps` sees no contract classification; that mechanism is the 6.5p7 PR's) | `object true` |
| a variadic call's register save and overflow areas (`CallStep.internalVa`, kept by Quake's variadic definitions, section 9, and docs/design/ABI-MATCH.md §8's note of 2026-12-20) | `untyped` | `object true` |
| environment's private static storage (`EnvStatic`) | `unknown` | as today: `object true`, or `object false` for read-only storage |
| TLS instances (#156) | their template's type | `object true` |
| IR slots (`AllocSlots`) and IR parameters (both IRs' `BindParams`) | the source object's type, copied by lowering (replaces `SlotDecl.writable`), with `ObjType.unit` the unit of the function owning the storage: for a parameter, the resolved callee's, passed into parameter binding, since a call binds parameters before it builds the activation; so the C/IR memory equality holds at any link index | `object true` |

The environment's private static storage has `ty = unknown`: a store
sets no effective type there and accesses are not checked, which is more
defined than C17, named under the convention.

## 5. Part 4: one `AByte` redesign

### 5.1 The C semantics' own bytes

The C semantics stops re-exporting the spike's `AByte`; the milestone-2
spike keeps its own, and its proofs are untouched. A new module
`VerifiedCCSpec/C/Bytes.lean` defines:

```lean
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

/-- The identity of an indeterminate byte: the event that made it and the
byte's index. A copy of the byte's representation (`memcpy`, a
compare-exchange's write-back) keeps it, so the copy holds the same
unknown bits; a store of an indeterminate value gets a fresh one,
except for bits whose value #267's oracle keeps (rule 4). -/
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

Each indeterminate bit carries its own identity, so a byte can hold
bits of several, and no correlation is lost. `Mem` gets one counter,
`undefNext : Nat` (no default). The rules:
1. *Fresh identities.* `Mem.alloc` gives byte `j` of the new block
   `AByte.undef ⟨.indet m.undefNext, j⟩` and advances it. So does every
   rule that writes indeterminate bytes (apart from rule 4's
   oracle-stable bits): a store of an indeterminate or
   partly determinate value (`encode` of `undef`, `mixed`, `agg`; an
   aggregate's padding keeps `PadStore`'s integer bytes), `Step.initIndet`,
   the zeroing-free paths of scope entry, and the bit-field rules'
   undetermined bits.
2. *Partial writes follow today's fill, at the store.* The untouched
   bits of a bit-field store that are `.indet` get a fresh `.fill`
   identity there, as `fillIndet` chooses them today, unless the
   baseline's partial write keeps the bit's value (a byte the baseline
   holds as determinate); untouched `.fill` bits keep their identity. A
   partial write into a pointer fragment keeps the fragment's bits under
   its block's placement for a live block (and exposes it, as
   `Mem.BFWrite` does today), and for a dead block's fragment as
   `Mem.BFWrite` does since C2a of the indeterminate-read fix
   (`Mem.ExposeFrags.fragDead`): the address is resolved before deciding
   which untouched bits need a fill.
3. *Loads keep determinacy.* `Decode.indet` and `intAByte` return the
   bytes as they are, except a pointer fragment in a scalar read that is
   not a whole pointer: a live block's becomes its concrete address
   byte, with today's exposure (an integer read exposes; a pointer-typed
   read of a partly indeterminate pointer only reveals), and so does a
   dead block's, under the block's recorded or first revealed address
   (`Mem.RevealDead`, since C2a of #267's indeterminate-read fix), so a
   wide load mixing such a fragment and an unresolved byte keeps the
   fragment's integer byte in its `Val.mixed`; fresh identities (from
   `Mem.undefNext`) are only for bytes that stay unresolved, such as a
   fragment of a pointer into a missing block. A value read from a
   partly determinate byte is a `Val.mixed` of those bytes.
4. *Value stores and copies.* Storing a value (`encode`) keeps the known
   bits and the mask of the bytes it copies (padding follows
   `PadStore`, as on main, 6.2.6.1p6) and gives its `.indet` bits fresh
   identities, one per identity of the value, so correlations within a
   value survive. `.fill` bits keep their identities, and so do `.indet`
   bits whose value main's oracle keeps across the copy (#267's
   unspecified union tails); only the bits the oracle leaves free are
   freshened. A representation copy the C semantics models (`Red.memcpy`,
   `CasWriteBack`) keeps every identity. A copy made by an external
   function is an environment write (`EnvOps.write`, integer bytes) and
   keeps none; a representation-preserving `memmove` would be a
   separate addition.
So a compare-exchange may find a mismatch against a value copy's
unknown bits but not against a representation copy's (a weak one may
still fail spuriously, 7.17.7.4), and no byte-preserving copy (nor an
`encode` path above) turns a known bit into an unknown one; bit-field
reads and stores follow their own rules (sections 5.2 and 6). `Ptr` stays in `Spike/Mem.lean` until decision 52 moves
it.

### 5.2 What the identities and bits give

- **Tagged undefined bytes and cas-padding.** A compare-exchange
  compares object representations (7.17.7.4p3; NOTE 1, in p4, gives
  `memcmp` as the example). For atomic aggregates (section 7) the
  comparison, `ReprSame`, chooses one valuation `ν : UndefId → Fin 8 →
  Bool` of every identity for the whole operation, extending the run's
  choices for stable identities (`.fill` ones and the `.indet` ones
  main's oracle keeps) and free for the others, makes both
  representations concrete under it and compares the bytes: it may
  succeed when they are equal under some valuation and fail when they
  differ under some, and two copies of one unknown bit cannot be read
  as 0 in one place and 1 in another. A fragment `frag p i` has the bits
  of byte `i` of `p`'s address (a live block not yet placed is placed
  by the comparison, revealed without exposure; a dead block uses its
  kept `blk.addr`, or, if it was never placed, the address
  `Mem.RevealDead` records at the comparison; each fragment's pointer
  offset applied, `Mem.fragAddr`), so fragments and
  integer bytes compare by bits; the comparison makes no scalar use of a
  dangling pointer valid. A strong compare-exchange over never-written
  padding may then fail once, a representation mismatch (not a weak
  compare-exchange's spurious failure), writes the object's bytes, identities
  included, into `*expected` (`CasWriteBack` copies abstract bytes
  already), and a retry over the same locations with neither
  representation changed in between compares them the same: the
  one-time failure that #149's corollary had to exclude is now in the
  semantics. Scalar compare-exchange keeps #165's `AtomicSame`:
  a scalar whose bits are all known or `.fill` is completed with the
  run's fills and then compared as main compares it (through
  `casChunk`, so a `_Bool` `expected` holding `0x02` is compared as a
  raw byte and fails, `cas_bool_bytes`), after the baseline's read
  rules; one with an `.indet` bit left is rejected, as today. A refused
  aggregate write-back has its own failure rule (the counterpart of
  `AtomicUBSome.casFailBack`).
- **Per-bit determinacy.** A bit-field store into an indeterminate byte
  makes the field's bits determinate and fills the others (section
  5.1); a bit-field read is determinate when its covering bytes have no
  `.indet` bit, and otherwise wholly indeterminate, as today's `bfVal`
  makes it from a `none` byte (section 6). This represents today's choice of
  arbitrary determinate values (`fillIndet`, `Step.initBFIndet`,
  `Red.litBFIndet`, `Red.bfAssignIndet`) as `.fill` bits, without
  narrowing it: an indeterminate value stored into a bit-field gives
  every stored bit, the known ones included, a fresh `.fill` identity,
  as today's rule makes the whole field arbitrary (keeping the known
  bits would drop outcomes C17 allows and no entry names).
- **The obligation of PR 4: definedness preservation** (its exit
  criterion; coordinator, 2026-12-17), in the program-level form of
  decision 72 ("never less defined than main"). For initial states
  related by `≈` (today's concrete bits agree with PR 4's known bits,
  PR 4's unknown bits are consistent with them, and reads are
  classified alike), if some PR
  4 execution goes `wrong` or gets stuck, some execution of today's
  semantics from the related state does. There is no trace matching.
  Contracts are related by one fixed construction, `Contract.lift C`
  (`(lift C).pre log args' m' ↔ ∃ args m, (args, m) ≈_ν (args', m') ∧
  C.pre log args m`, `AsmContract.pre` alike), and the lemma is stated
  for `C` and `lift C`, for the same log (coordinator, 2026-12-17).
  PR 4 is a
  representation change: filled bits have one value per identity for
  the run and copies keep it, so PR 4 adds no variation today lacks,
  and the C-SEMANTICS entries for fixed bit-field values stay (section
  6). It may drop behaviours C17 excludes, and behaviours a named
  more-defined entry already excludes today when PR 4 only carries that
  entry's choice through value reads and copies (amendment to ruling
  (i), coordinator, 2026-12-17). PR 4's body tabulates every behaviour
  it adds or drops with its C17 citation (added: C17-allowed; dropped:
  C17-excluded or under the amendment, citing the entry's anchor);
  anything else is a stop. A compiler proof a drop breaks is fixed in
  PR 4, never by weakening the semantics; Correctness.lean's statement
  text stays untouched. The rules here are the planned means; a case
  they miss is PR 4's proof detail unless the lemma cannot hold.
- **The load rule.** "Today" is main when PR 4 lands, with every rule
  main then has that gives indeterminate or unspecified bytes defined
  reads (#267's, whose design governs them): PR 4 gives those bytes'
  `.indet` bits exactly the outcomes main's oracle admits. A load of a scalar
  from bytes whose unknown bits are all `.fill` chooses them at the
  load, consistently with the known bits and the run's earlier choices,
  and decodes the completed bytes as today's rules decode concrete
  bytes of that type; an `.indet` bit keeps the uninitialised-read rule.
  The choice is per identity and stable for the run: every load and use
  of a bit with that identity, a volatile load's event included, shares
  one value, drawn lazily through the run's choice oracle as its own
  step, committed before the rule that consumes it (so a fused
  operation such as `Red.bfCompound` sees one completion, and its
  failure under it is a failure, as on main).
- **Boundaries.** Where `none` means "any byte" at a boundary
  (`Mem.ReadOK`, `Mem.AsmOps.read`, `Mem.AsmBadOps.read`,
  `AbiBytes.cons`), it becomes "any byte agreeing with the determinate
  bits", `ByteConcr`, the relation `Bridge.ByteRel` uses. `.fill` bits
  take the run's choices. `.indet` bits are concretised freely, bit by
  bit, as today's `none` byte lets the environment see any byte (C17
  does not make copies of an indeterminate byte agree, DR 260, DR 451),
  except *boundary-stable* identities, those the baseline in force
  correlates across the boundary, path by path: `.fill` ones and #267's
  unspecified union tails (#267 has no first-observation rule for a
  foreign helper). A boundary-stable identity is concretised
  with the run's value, drawn there on first observation.
- **Room for "unspecified".** 6.2.6.1p6 gives padding unspecified
  values after a member store or a structure assignment, which a
  character read sees as some value. So such bytes get concrete,
  readable values (`PadStore`), not unknown bits; the PR that retires
  "padding kept by a member store" lets a member store give the
  adjacent padding arbitrary integer bytes, as `PadStore` does, and
  `AByte` needs no case for it.

Named costs (in the convention): a `memcpy` of indeterminate bytes, and a
compare-exchange's write-back, may not be dropped or replaced by other
bits where a later operation can observe the difference (from PR 5, an
aggregate compare-exchange, which compares the representations under
one valuation, shared identities constraining it; a copy may go
when the destination already holds the representation it would write,
identities included, and it has no other effect, such as committing an
ambiguous pointer operand, `Red.memcpy`); an ordinary value copy
may relax only the correlation of its unknown bits: it still transfers
the known bits of the bytes it copies (a bit-field store follows its
own rule, section 6), and its observable stores are owed as any store
is.

### 5.3 The bridge

`Bridge.ByteRel` relates a `bits` byte to a machine byte by `ByteConcr`
(each determinate bit equal). PR 4's bridge invariant adds, per bit,
that two semantic bits with the same identity and bit index have equal
machine bits (per bit, since a copy followed by a partial write keeps
it where a per-byte form does not); it holds because the only
operations that duplicate an identity are byte copies the machine makes
too. For committed stable bits it also asks every machine occurrence,
including those only compiled code reads, to equal the run's value; an
uncommitted stable bit is committed to its machine value when the run
first draws it.

## 6. Bit-fields under the new bytes

`BFRead`/`BFWrite` (`BitField.lean`) read and write through `bits`;
`bfVal` takes the bytes' determinate masks. The read rule:
- bits the baseline makes readable are read by its rule first (with
  #267's indeterminate-read fix in main, bytes a member store left unspecified,
  drawn as the oracle draws them);
- a field whose covering bytes have no `.indet` bit (their unknown
  bits all `.fill`) reads as a determinate value, taking the run's
  choice for them, as the load rule (section 5.2) does and as today's
  `BFRead` does after `BFWrite` has filled the byte;
- otherwise, with an `.indet` bit anywhere in a covering byte, the
  field's own or a neighbour's, the read is wholly indeterminate, as
  today's `bfVal` makes it from a `none` byte, not a `Val.mixed` with
  the known bits kept (C17's reading for the field's own bits; for a
  neighbour's, baseline preservation); a precise
  bit-field read is a later narrowing PR with its own entry, each
  dropped outcome one C17 excludes.

A use of a field of a type with no trap representation whose unknown
bits are `.fill` (an unspecified value) takes them from the run's stable
per-identity choice, not `Step.condUB`, so two uses agree (a field
never written itself can have `.fill` bits, its neighbour's store
having filled them); a branch on a field whose read still has an
`.indet` bit keeps today's `Step.condUB`. A
scalar argument, return value or volatile store is such a use: the value
is chosen before every passability check and every boundary
(`Step.retInternal`, `CallStep.internal`, variadic arguments, the
foreign paths, `VolStep.store`), so `ToAbi`, `VolAbi` and
`Step.retOutUB` meet no `.mixed` value from a bit-field read. Where
6.3.2.1p2 applies, the check belongs at the lvalue conversion; PR 4
does not add it where today's fill makes the bits determinate, since
that would retire c17-116.

PR 4 does not retire the entries that fix a bit-field's unwritten bits
at the write or the copy (c17-26, c17-27, c17-41, c17-115, c17-116):
its filled bits keep one value per identity for the
run, copies included, as today's do. Retiring them makes some programs
undefined that are defined today (`if (p->b) sink(10 / p->b);`), so each
rule or choice is a later PR under the retirement obligation (section
9), which updates every anchor describing it. #217's
footprints are untouched.

## 7. Atomic aggregates (folded)

PR 5 adds the semantics, with the intake still refusing every atomic
aggregate; PR 5b admits the supported subset (coordinator, approval of
the split). After PR 4, with typed blocks and `ReprSame`:
- **The rules.** `_Atomic` structures and unions are loaded, stored and
  exchanged as a `Val.agg`, the access sized from the object
  (`atomicAccessOf` takes the `.atomic _ size align` type's size), and
  compare-exchange compares with `ReprSame` (section 5.2) over all its
  bytes, padding included, under one valuation for the operation. The
  rules are the same for every size, inline or libatomic-lowered, not
  environment calls: the environment's operations write only integer
  bytes, so a contract could not copy fragments or identities into
  `*expected` as `CasWriteBack` does.
- **Lowering (PR 5b).** GCC selects by size: 1, 2, 4 and 8 bytes are
  inlined (lock-free, docs/PROFILE.md), 16 calls the sized libatomic
  entry points, every other size the generic ones. PR 5b's intake
  refuses under-aligned atomic aggregates, a project policy
  (6.2.5p27). The
  calls are a private, silent target transition with libatomic's
  specified effect on memory and registers, not PLAN.md external calls,
  and libatomic's correctness is a docs/TRUST.md assumption PR 5b adds
  (Q6 (a), coordinator, 2026-12-17; as for CFI, 63:a).
- **Frontend dependency (PR 5b).** The pinned frontend rewrites a
  non-lock-free operation, and some lock-free ones (a non-constant
  order), into ordinary helper calls, so no atomic node reaches the
  rules: PR 5b needs a lean-c-frontend change keeping a typed atomic
  node for every size and recording a compare-exchange's ISO or GNU
  form, which the strict ISO check (S_std's, #267 section 11) needs.
- **Volatile atomic aggregates** have no step: the exclusion is a
  shared, state-dependent coverage check that gates every success and
  failure path, judged by the operand lvalue's qualifier (main's
  policy) and, new in PR 5, by the object reached: its known
  designation first, as in section 4.3 (a cast-away `u.v` beside a
  non-volatile `u.n` is excluded), `VolatileAt` only when it is lost
  (c17-8);
  main's `expected` check stays. They
  are outside the semantics, not `Step.atomicVolUB`'s `wrong`: PR 5's
  atomic rules produce no aggregate volatile events, whatever event
  representation PR 3 chooses for volatile aggregate initialisation,
  and the coverage check enforces that limit; a later PR adding them
  lifts it (Q6 is not reopened).
- **Layout and initialisation.** `objSize` and `objAlign` of an
  `.atomic _ size align` type take the frontend's size and alignment
  when the non-atomic type is complete; the frontend's size 0 for an
  incomplete one is a sentinel, not an extent, so the layout comes from
  a compatible completed declaration (6.2.7p2), and the linked
  completion feeds declaration validity as well (`Linked.WF.objTypes`'
  `DeclTypeOK`, today per unit), so a unit that uses `&x` with `S`
  incomplete links when another completes it. `AtomicNodeIn` takes an
  aggregate access descriptor (size, alignment, non-atomic type) for
  the atomic object, at the atomic type's alignment, and `expected`, at
  the base type's alignment (a two-`int` `expected` at 4 modulo 8 is
  valid, 6.2.8), as scalar compare-exchange has `al` and `al'`; `atomicScalarOk` stays the scalar
  path's guard (aggregate admission is PR 5b's intake). Initialisation is no atomic operation
  (7.17.2.1): `Step.initAggV`, `Step.initAgg`'s prefill and `subobject`
  go through the base layout of an `.atomic` whose non-atomic type is a
  `.composite`.
- **Member access** of an atomic structure or union is undefined
  (6.5.2.3p5), at an access, not at the designation, judged by the
  object: `Red.member` marks the member lvalue when its base is a known
  designation of atomic aggregate type, is itself marked, or, with the
  designation lost, has at least one declared subobject at its offset
  that could be the base of the access (of the base's type, up to
  `_Atomic`) and all such are atomic aggregates; marked loads, stores and bit-field accesses have a
  `RedUB` rule, and `Red.addrOf` and array decay drop the mark. Four
  gaps are more defined than C17, named under the convention: an element
  access through an array member's decay; an access through a scalar
  pointer formed by `&` of a member (`int *p = &((struct S *)&a)->x;`
  then `*p`), until 52's designation carries the restriction; a union with an atomic member
  and a non-atomic one of the same type, which the rule cannot tell
  apart (decision 52); and allocated storage given an atomic type by a
  store, which needs effective-type tags (the PR enforcing 6.5p7).
- **`AggsLaidOut`** checks the non-atomic type, closing #165 round 20's
  `retOutUB` gap.
- **By-value parameters and returns.** PR 5 binds an atomic aggregate
  parameter through the base layout (`BindParams.consAgg` on
  `t.nonAtomic`) and passes a returned one to the caller as the held
  `Val.agg` (`Step.retInternal`, which binds no parameter), which fixes
  internal calls in the semantics. A
  callback into such a definition is already uncovered on main (#284:
  `DefCovered` excludes it, and the call in is `Event.callInUncovered`),
  and stays so until the aggregate ABI dependency lands. PR 5b keeps them refused in foreign
  signatures until aggregate ABI matching exists, and in internal ones
  until aggregate call and return lowering and #284's `DefCovered` gate
  both admit them (changing that gate is outside this series).

## 8. Room left for what comes later

- **Decision 52 (subobject provenance).** `Ptr.blk b off (sub :
  Extent)` narrows to the designated subobject. An extent alone does
  not designate one (in `union { const int c; int i; } u` both members
  have the same extent), so decision 52 carries a designation that
  tells overlapping members apart (the path that indexes `Sub` and
  `Leaf`, section 4.3), mapped to its type by `Sub`, and to its storage extent as section 4.3
derives it.
  The designated object is not the bound of pointer arithmetic: for
  `int a[3]; int *p = &a[1];`, `p + 1` reaches `a[2]` (6.5.6p8), so an
  element pointer keeps the extent of the array it moves within beside
  the element's designation, as for a widening cast. The pointer keeps
  the enclosing array's designation and its index, one past the end
  included (6.5.6p8; a non-array object counts as an array of length
  one, 6.5.6p7), and recovers the element's path when the index comes
  back in bounds: in `union U { const int a[3]; int b[3]; } u`,
  `u.a + 3 - 1` designates `u.a[2]` again, not the writable `u.b[2]`. With it, an access's attributes
  become those of the designated subobject (an aggregate's through its
  `Sub` witness and the leaves beneath it), which removes section 4.3's
  every-leaf cases with a member designation; where 52 widens a
  pointer's bounds (a `void *` cast), the designation used for
  qualifier checks is kept apart from the widened bounds, so
  `memcpy((void *)&u.x, ...)` is still judged by `u.x`. A byte copy or write
  over a whole object stays defined, more defined than C17 (6.7.3p6,
  7.24.2.1), named: a union's until the semantics records the member it
  last stored, a structure's over a `const` flexible array element as
  a separate follow-up (both Open after decision 52). Typed
  whole-object assignment is outside the semantics or a constraint
  violation (6.5.16p2).
  Such a record would be set by a member store or initialiser that
  names the member; whole-union assignments, byte copies and foreign writes leave
  the alternative unknown or transfer a known one, and an unknown
  alternative keeps today's defined reading. `ty` is what 52 needs to
  widen a pointer back to the whole object.
- **#217's bit-field/character interim rule.** With 52's designated
  subobject, a character access is a view of a bit-field's
  representation exactly when it designates a byte of the enclosing
  object rather than a declared member. #217's `Touch.Same` cannot take
  that answer, so decision 52 adds a conflict between such a view and
  an unsequenced access to a field whose bits the viewed byte holds,
  when at least one of the two modifies, as `Conflict` asks (6.5p2).
- **Strict aliasing** and **`restrict`**: the rules of sections 4.4
  (*Effective type*) and 3.2, read when `Aliasing.effective` and
  `Restrict.enforced` exist; based-on tracking rides on 52's
  provenance, but provenance alone is not 6.7.3.1p3's relation (a value
  selected using `P` is based on it when repointing `P` would change
  it, and a dependency edge alone does not make it so), hence section
  3.2's unknown relations.
- **FP contraction, loop termination, wrapping.** Rules read
  `L.profile u`; nothing in memory changes. For contraction the unit's
  field is only the default: `#pragma STDC FP_CONTRACT` overrides it in
  its scope (7.12.2), with one precedence: an explicit
  `-ffp-contract=off`, recorded by the driver in the unit's semantic
  input, disables contraction
  whatever the pragmas say;
  otherwise an in-scope `ON` or `OFF` decides; `DEFAULT`, or no pragma,
  takes the unit's default. The pinned frontend records no such state
  today, and the pinned frontend folds static initialisers before any
  runtime rule sees them, so it must apply the policy when folding
  (6.5p8, 6.6p11, 7.12.2): recording the state and honouring it in
  folding are frontend dependencies of the PR that adds `FpContract.within`.

## 9. Migration order, PRs, and what breaks

Each PR is "TRUSTED", semantics first where it adds rules (the intake
keeps refusing what is not yet compiled), with its own Codex rounds,
mutants for the rules it adds or changes, and the full gate once on its
final head. PR 1 (#228) and PR 2 (#232) have landed.

| PR | Content | Waits for | Proof impact |
|---|---|---|---|
| 3a | `Layout.lean`: the layout definitions moved unchanged (section 4.1) | approval | none: no definition changes, only its module; the mutants and docs that name the old files are repointed |
| 3b | `ObjType`, `DeclTy`, `Block.ty`, `Block.eff` (the field only); `Sub`, `Leaf`, the attributes (`ConstAt`, `VolatileAt`, `AtomicAt`, `MemLoc`) and their `Block` forms; the enum-aware layout; `Mem.alloc` with the PR 3b signature of section 4.2 (`ty`, `kind`, `owner` and `regLike` with no defaults), every allocation site setting `ty` as section 4.5 says, with the kinds as on main; IR slots carry their declared type (`SlotDecl.type`) and each function its unit's tables (`Func.tables : ObjTables`), so `AllocSlots` and `BindParams` allocate with the `ty` the C rules give (the lowering's `SlotsOK` and `ParamOK` gain the type's equality); the untrusted lemma tying `subobject` and `bfSubobject` to `Sub`. No rule reads `ty` yet | PR 3a | medium, mechanical: every `Mem.alloc` call and `Block` literal; the C/IR memory equality needs equal `ty` at matching allocations, hence the IR's `ty` here |
| 3c | writability per bit (section 4.4): `Block.WritableAt` replaces `isWritable` in every rule that modifies bytes through an lvalue or a library call and in the permission checks, initialisation excepted (section 4.4, 6.7.9p11: `const int x = 1;` is written by its initialiser); the `va_start`, `va_end`, `va_copy` and `va_arg` rules check only the bytes each writes (`va_arg` writes the four bytes of `gp_offset` or `fp_offset`, or the pointer `overflow_arg_area`, and fails on those bytes alone); `objKind`, `localKind` and `vlaKind` go; `SlotDecl.writable` goes (the slot's `ty` says it); `StartBlock.writable` restated per byte; the zero-length copy's constness rule; the contract view of a block (`Block.shKind`, `SharedView.blocks`) projected so that a block `const` by its declared type is still read-only to a contract once its kind is `object true` | PR 3b | medium: the users of `isWritable` in the bridge and the lowering proofs; the store simulation matches `WritableAt` of equal blocks |
| 3d | volatility per bit: `Block.VolatileAt` replaces #162's `Block.volatile` ranges in `VolTouch`, `BFTouch`, the asm write-back, the `va_list` accesses and the allocation premises; separately, the aggregate rule replacing `RedUB.volAgg`, judged by the designated object's qualifiers and, with the designation lost, over the typed `Sub` candidates (section 4.4), not by `VolatileAt`; the field goes, and with it the IR's `SlotDecl.volatile` (the slot's type says it) and `TlsInstance.image`'s equality of ranges, replaced by the instance's `ty` equal to its template's (which 3b adds); the latent over-strict cases listed by rule and fixture | PR 3b | medium: the range users and the allocation premises (`InitBlock`, `StrBlock`, `EnvStatic`) |
| 3e | inherited qualifiers in initialisation (section 4.4: `pathQuals`, the volatile prefill mask and the fresh flag, re-entry, `initZeroSplit` over structures and unions, `Step.initAggV`), the intake's masked-initialiser refusal | PR 3d | medium: `C.initPre`, `Lower.initPreL` and `SimStmtMain` |
| 4 | `C/Bytes.lean`: `UndefId`, the new `AByte`, `Mem.undefNext`; `encode`/`Decode`/`intByte`/`intAByte`; fresh identities; per-bit determinacy; `ReprSame` | PR 3; #599's separation of `Ptr` and `AByte` from the spike; the choice record `C.Choice` (#267's PR 3), threaded through the semantics by #267's PR 4, through which PR 4 draws its valuations | medium: the uses of `.undef`; `Bridge.ByteRel` one new case; C and IR create identities at the matching semantic operations, also where a C step expands to several IR steps (a zeroing loop's concrete stores need none). The spike is untouched |
| 5 | atomic aggregates in the semantics (section 7); the intake still refuses them (the CAS-over-padding corollary is #149's, updated in docs/design/CONCURRENCY.md only once both have landed) | PR 4 | medium: the new rules, `AggsLaidOut` with `nonAtomic` and its progress lemma |
| 5b | admitting the supported atomic aggregates: lowering, the silent target transition, libatomic's correctness in docs/TRUST.md | PR 5; the lean-c-frontend change keeping typed atomic nodes; the items under *Deferred to PR 5b* | medium: the lowering and its simulation, the target transition |

**PR 3 split (2026-12-20).** PR 3 is done as five PRs, 3a to 3e, so
that the representation (3b) lands before the rules that read it.
Decision 52 (subobject provenance, #599) can be designed once 3b
has landed: its designation is a `Sub` path, mapped to a type there and to an
extent as section 4.3 derives it, and it widens back to the whole object through `Block.ty`
(section 8). Its implementation needs more than 3b: a stored pointer's
bytes are the spike's `AByte.frag` of a spike `Ptr`, which cannot carry
a designation, so #599 itself moves `Ptr` and `AByte` out of `Spike/`
(decision 52:b), the minimal separation, before PR 4 restructures the
C semantics' `AByte` (section 5.1); and its designation-aware qualifier
checks refine the rules of 3c and 3d, after them. 3c and 3d each
replace one attribute, so they do not wait for each other. The
rest of this note says "PR 3" for all five. Against main at
1f04b3fd5, the plan is otherwise current: `Block` has gained
`regLike` (#532, #691), which 3b keeps and passes to `Mem.alloc` with
no default like the others; strings PR-A is still not open, so string
literals stay `object false` (section 4.5), while #636's one list of
static objects has landed; the `va_list` areas are still in `Mem`
(section 9, *Other in-flight work*); and the choice record PR 4 waits
for (#610) is not started.

PRs 3 and 4 are the shared-definition restructurings, ported against
main (where #165, #212, #217 and #229 have landed: #229's `PendStore`
and #212's initialisation rules are updated in place). PR 3 lifts
contracts by one fixed construction, as PR 4 does (section 5.2). Each merges main
once before its gate and tells the coordinator which in-flight branches
need a mechanical update.

**Retiring a more-defined entry** (coordinator, 2026-12-17, under
decision 51:a, "the profile has today's choices only; rules enforced
later, one PR each"). Enforcing a rule is retiring a *More defined than
C17* entry, so it is authorised; decision 72's "never less defined than
main" guards against accidental weakening only. Each retirement is its
own later PR, scoped to one named C-SEMANTICS entry, unless a design
note names a grouping of rows into one PR and the coordinator approves it
(docs/design/SUBOBJECT-PTR.md section 8.1, coordinator, 2026-12-21). A
grouped PR has one table per row, each with the row's obligation,
fixture, mutant and anchor update, and the obligation below holds row by
row. Its obligation is
`Safe` preservation, program-level: a new `wrong` execution needs a
`wrong` one today or carries the entry's C17 clause and anchor (listed
in the PR's table; anything else is a stop); a stuck one needs a stuck
or `wrong` one today. This holds for every later entry, the
fixed bit-field values included. Their anchors overlap, so each
retirement row is scoped to one rule, and its PR updates the part of
every anchor that describes that rule, body and table row.

**Exit criterion for PR 4**: definedness preservation (section 5.2),
proved.

### Deferred to the implementing PRs

Implementation detail is settled in each PR's own review against the
code (coordinator, 2026-12-17); sections 3 to 8 fix the design. One line
each:

**Deferred to PR 3**:
- the startup bridge's writability premise: a byte with a nonempty
  admitted write mask (some writable bit) is placed writable;
- the prefill's partly covered bit-field bytes and re-entry details;
- the contract lift's exact view of main's block fields (kind, volatile
  ranges from every linked declaration, TLS template ranges);
- the zero fallback's coverage and which of main's silent zero
  transitions it keeps;
- the remaining range users (early compound reads, bit-field and
  `va_list` accesses, scalar CAS's `expected` check), keeping their
  precedence (c17-124);
- the edge cases of rounds 38–40: zero-length copies at ambiguous and
  one-past boundaries, the latent volatile cases by fixture, which
  subtrees the zero split descends into, the flexible-array and
  per-bit every-leaf examples, the GNU compare-exchange `expected`
  writability;
- the asm write-back's volatility check (`Step.asmRetVolUB`, today's
  direct `VolHit blk.volatile`) migrated to the per-bit attributes with
  the same lost-designation fallback as the expression rules;
- the exact list of definitions moved into `Layout.lean`, and the
  statement-deps golden updates their new module causes (settled by PR
  3a: `FFmt` and `FFmt.bytes` from `Mem.lean`, `fltFmt` from
  `Float.lean`, `cplxFmt` from `Complex.lean`, and from `Value.lean`
  `atomicScalarOk`, `scalarSize`, `scalarAlign`, `sizeOf`, `alignOf`,
  `compSize`, `compAlign`, `memberOf`, `objSize`, `objAlign`,
  `layoutSize`, `memberCovers`, `fmtBytes`, `PadAt` and `LaidOut`);
- the per-file proof migration and the semantic-test edits (`Mem.alloc`
  arity, block literals);
- the candidates of the zero-length `memcpy` check, and the cases where
  its designation is lost;
- the prefill's fresh flag, mask computation and bit tracking on
  re-entry, with their regressions, and their lowering (`C.initPre`,
  `Lower.initPreL`, `SimStmtMain`);
- the test of the masked-initialiser refusal: its own reason, with a
  constant-initialiser control;
- the event representation of a volatile aggregate store (`Event.vol`
  takes an `AbiVal`; `VolAbi` has no aggregate case);
- `initZeroSplit` over structures and unions;
- the direct writers' migration to `WritableAt`, `EnvBadOps`, and the
  per-byte restatement of `StartBlock.writable`;
- which of #162's remaining over-strict cases the per-bit attributes
  make defined;
- the allocation-table details: incomplete environment arrays, the VLA
  reserved byte, the `argv` array, the callee unit in IR parameter
  binding.

**Deferred to PR 4**:
- the lemma's policy pairing (the same `Choice` on both sides, each PR 4
  draw allowing the baseline's fills), the read classification of `≈`
  (oracle-readable `.indet` bits), the lift's committed valuation and a
  contract `pre` committing `.fill` bits;
- scalar CAS operands read through #267's indeterminate-read fix first;
- the identities of the bits of a fragment that stays unresolved
  (`Mem.intByte` gives `none`; rule 3 of section 5.1);
- `c17-143` (#514): a byte `Red.memcpy` copied from a live pointer's
  fragment (or a later copy of such a byte) into storage outside any pointer object or pointer subobject
  (character data, or an `unsigned`, a `_Bool` or a `float` copied into
  directly) keeps the
  value C17 gives it (6.2.6.1p4, 7.24.1p3) after the pointee's lifetime
  ends. C2 of #267's indeterminate-read fix gives it that value
  (docs/design/CHOICE-ORACLE.md, section 9, lists the paths) before
  PR 4: C2a on the loads that decode through `Mem.intBytes` and on the
  boundary reads that run `ExposeFrags` (`Mem.ReadOK`,
  `Mem.AsmOps.read`, `Mem.AsmBadOps.read`, `EnvPlaceFail.readClosure`,
  `ToAbi.agg`, for the bytes that survive its `PadStore`; the scalar
  loads pinned by `SemTestsLostFrag.lost_frag_dead`, `wide_dead`,
  `float_dead`, `double_dead`, `bool_dead_invalid`, and `ReadOK` by
  `bnd_read_only`),
  C2b on `Mem.SnapOK`, `SharedView.byte` and the precondition's
  argument view, `Mem.argViewAt` (a handover resolves the shared dead
  fragments first, `Mem.RevealShared`, or refuses, a fault; for the
  argument view, only the bytes the argument must preserve, not padding
  `PadStore` may replace, C17 6.2.6.1p6, with the dead block kept out of
  its pointer provenance). PR 4 carries C2's fixed byte forward on all of them:
  rule 3 of section 5.1 keeps it for the load (its dead fragment
  "under the block's recorded or first revealed address"), and the *Boundaries*
  provision of section 5.2 keeps it at the boundary, provided PR 4
  resolves the C2 byte under the run's placement before applying that
  provision's "any byte agreeing with the determinate bits", so that
  all eight bits are constrained on each listed path, `Mem.SnapOK` included (for `ToAbi.agg`, on the bytes that survive `PadStore`; a padding byte keeps the freedom 6.2.6.1p6 gives it); PR 4's regressions check both;
- the regressions found in review (the dead-fragment orders, a byte
  that is `.int` today against `.indet`, scalar CAS with `.fill` and
  with `.indet` bits, oracle-readable against genuinely indeterminate
  bytes, `ReprSame` and the write-back's copy relation
  tested directly);
- carrying `ReprSame`'s reveal of a dead, never-placed block's address
  (section 5.2: recorded at the comparison, `Mem.RevealDead`) through
  both the success and the failure outcome, so that a retry after a
  failed strong compare-exchange reuses it;
- mask-preserving `Decode` and `encode`, and fresh identities at every
  direct reset;
- drawing the valuations through #267's `Choice`, read antitonically;
- the order with #267's read fixes (PR 4 keeps main's rules for
  indeterminate and unspecified bytes as they are when it lands);
- the behaviour table, and every case where the planned rules would
  make a defined execution undefined (the PR 4 checklist).

**Deferred to PR 5**:
- regressions: an aggregate `desired` missing (6.9.1p12), a
  mixed-outcome compare-exchange;
- the coverage check's witness conditions (live, in-bounds, aligned)
  and its precedence over `Step.atomicUBSome`, and the member-access
  candidates in untyped storage and enclosing structures;
- the atomic member check on the bit-field path (`BFAt`);
- non-atomic initialisation through the base layout (`Step.initAggV` on
  an `.atomic` composite, `subobject` through `.atomic`);
- the aggregate access descriptor in `AtomicNodeIn`, and the shared
  volatile coverage check;
- the cross-unit test of an incomplete atomic aggregate completed in
  another unit;
- a `ReprSame` test where one unknown bit is copied to two positions;
- the end-to-end strong-CAS retry regression (a padding mismatch, the
  exact write-back, success on retry) and its control.

**Deferred to PR 5b** (each must be settled, by modelling or by a
targeted refusal, before the intake admits the forms it concerns):
- which generic-helper paths PR 5b admits, and the exact helper
  selection;
- how the link binds the silent helper transition to the generated call
  sites and to the assumed libatomic;
- the frontend change keeping typed atomic nodes, also for the call
  fallbacks at lock-free sizes (a non-constant order);
- a targeted refusal that prevents the fold of `__atomic_is_lock_free`
  (or the frontend keeping its operand's evaluation, 6.5.2.2p10,
  7.1.4p1),
  replacing the blanket `.atomics` refusal, with a test distinct from
  #279's `tests/intake/reject/atomic-lock-free.c`, and the lock-free
  queries the frontend does not fold (7.17.5.1p3);
- the generic `__atomic_compare_exchange`'s `weak` operand, whose
  evaluation the pinned frontend discards at some sizes; how GCC
  handles it by size is for PR 5b (review item, referred and declined
  here);
- GCC's buffer forms (`__atomic_load(&a, &out, order)`), and the GNU
  buffer exchange when its buffers overlap (referred and declined
  here);
- the libatomic 16-byte paths that can fault on defined input (a
  read-only load through `cmpxchg16b`, aligned vector moves on an
  `expected` aligned only for its base type) as a premise of the
  lowering (referred and declined here);
- the GCC selection tests: inline sizes, under-aligned refusals, every
  operation (referred and declined here);
- the public `atomic_init`, which GCC's header makes a relaxed store
  (7.17.2.2p3; referred and declined here);
- which public `<stdatomic.h>` forms are admitted, given the statement
  expressions GCC's macros use (referred and declined here).

**Deferred to #149** (the concurrency note): which premise of the
CAS-over-padding corollary PR 5 changes, and target refinement for the
partial-word helpers (referred and declined here); how accesses to
overlapping union alternatives conflict (`MemLoc`).

**Deferred to the PR that enforces 6.5p7**: classifying environment
allocations (`EnvOps.alloc`) as untyped storage; the copy's source
designation for the tags, the character-wise copy, the access-object
selection where designation is known.

**Deferred to the PR that enforces `restrict`**: its selection
mechanism (no GCC flag), and the regressions found in review (recursive
calls, `int **restrict` loads, padding-only writes, foreign writes and
transfers); the edge cases of rounds 38–40: associations of members
reached through a pointer and of array elements, representation copies
of `P`, distinct union members and lost designations, induced
modifications to a fixpoint, transfer by initialisation and parameter
binding.

**Deferred to strings PR-A** (decision 49:d): what merging needs, found
in this note's review: one occurrence-to-block map chosen at startup,
read by the startup relocations and by `Red.stringLit`; and, for suffix
merging, byte-agreement exceptions in `Mem.Consistent` and `ValidAddr`
and an `IntToPtr` rule for addresses several exposed literals cover.

**Open after decision 52**: a record of the member a union last
stored, and a rule for a whole-structure write over a `const` flexible
array element within its size (section 8).

**Blocking follow-ups** (decision 72; refusal PRs and semantic fixes): none open among the
refusals. Semantic blockers are tracked in docs/C-SEMANTICS.md instead, among them
`c17-129` (a checked conversion whose alignment an unrevealed block may
or may not meet), blocked on the choice-oracle work and #925;
`c17-143` (a byte `__builtin_memcpy` copied, while the pointee lives,
from a pointer's fragment, or a later copy of it, into storage outside any pointer object or
pointer subobject (character data, or an `unsigned`, a `_Bool` or a
`float` copied into directly), whose value the boundary observations
keep since C2b of #267's indeterminate-read fix (`Mem.RevealShared`, a
result PR 4 keeps), the remaining case of the entry is the reload of a pointer object whose
bytes are not one pointer's fragments in order but in C17 still
represent a determinate pointer can lose or change that pointer's provenance,
blocked on #514 (docs/C-SEMANTICS.md, *Subtraction in the intake*). Its sibling `c17-144` (the
same snapshot and view cases for a pointer object's own byte, or a copy
of it made after the pointee's lifetime ends) was closed by C2b. The driver test
for c17-69's folded lock-free query landed with the decision-72 audit
(PR #279: tests/intake/reject/atomic-lock-free.c, refused by
`profile.atomics`: the diagnostic is recorded during elaboration,
before the fold, and the driver rejects the elaboration's result, so the
folded program never reaches the slice).

**Open, not yet kept out** (decision 72: cases no syntactic refusal
short of refusing common programs keeps out, each waiting for a ruling
or its agreed fix;
docs/C-SEMANTICS.md, *Not yet kept out*, and the *Not yet kept out* row of
*The profile and its costs*' less-defined table): among them
`__builtin_expect`'s erased sequencing (#358), and `c17-147` (#574: a
plain multi-byte integer read, not volatile, atomic, of a bit-field or
of an enumerated type, or a plain floating read, of an object with an indeterminate byte gives
`mixed`, so a use that needs a determinate value is undefined where C17
gives an unspecified value (6.2.6.1p5, no trap representation; 3.19.2,
3.19.3) and the use's own conditions define it; a copy into a
non-volatile object of the same type, or a discard, is not).

**Resolved by #440 PR 2**: relational comparisons of distinct unresolved
ambiguous pointers that share a candidate still live after `Mem.norm` at the comparison (docs/C-SEMANTICS.md restriction 3), which a `__builtin_memcpy`
aimed past a member through a reloaded pointer and the byte, member and
union views through converted pointers could reach, are defined as TS
6010 does, at the model's block granularity (`Mem.SameObj.ambLink`,
`ambUpLow`, `ambLowUp`). #440 PR 3 lifts `slice.ptr-bytes`, so member
accesses to a union with at least two members that contains a pointer
at any depth, and copies to or from pointer-bearing objects, are
admitted where the other intake checks pass (docs/C-SEMANTICS.md,
*Lifted by #440 PR 3*);
#440 PR 3b lifts the `slice.conv` refusals of conversions between
object pointers and integer types, both ways, `(int *)n` included,
except a pointer-to-integer conversion the frontend retains in a
static initializer (`slice.init`, when `checkExpr` finds no reason in
the whole scalar, else every reason it finds, such as `slice.conv`; through lean-cc, the driver's
`Driver.BoolInit` refuses first a scalar or integer-array one naming an
object or forming a pointer outside the operand of `sizeof` or an
alignof, `unsigned long t = (unsigned long)&x;`, `long t = (long)(int
*)0;` and `long t = (long)(int *)sizeof x;`, and a structure or
union's member initialisers by the rule of `Driver.BoolInit.compInitBad`'s
docstring, RC-1b, issue #807), and with neither conversion pure for the retained
values of an automatic object's initialiser-order and range checks (docs/C-SEMANTICS.md, *Lifted by #440 PR 3b*; `slice.pun`,
which now also refuses a member access through an inline conversion from
an integer other than a read in place (the `slice.pun` read lift), and the other `slice.conv` refusals stay).

- planned (milestone 10, #149): the profile's other stated restrictions
  (a non-self `thrd_join` of a thread another join is waiting on, a use of a pointer to or just past an automatic object
  that a thread-ending call, `thrd_exit` or a foreign one, retired
  early); blocking, on the
  follow-ups that CONCURRENCY.md 12 lists for them.
- planned (milestone 10, #149): a call on a mutex or condition variable
  whose bytes the program overwrote while live is `wrong`, as is a
  pending call's later phase on it (C17 does not
  say whether the overwritten object still represents one, 7.1.4p1),
  as is a call on a byte copy of one before an initialisation (7.26.1p4),
  and a write into or end of one's storage while CONCURRENCY.md 2.2 counts a call on it pending, and a relock after a bare `mtx_destroy` (2.2);
  blocking, on #414, which relaxes it only if a real program needs it.
- planned (milestone 10, #149): the model keeps the pinned glibc's `errno` accesses in the
  allocator calls, which 7.22.3p2 leaves out of race determination, so a race
  on a published `errno` slot with one is `wrong` (CONCURRENCY.md 2.2); blocking, on #428.
- planned (milestone 10, #149): a unit's `free` or `realloc` of a live block that a foreign
  call of `malloc`, `calloc`, `realloc` or `aligned_alloc` returned, which a foreign
  component lent without registering, is `wrong` (CONCURRENCY.md 2.2);
  blocking, on #482.
- planned (milestone 10, #149): a `wrong` verdict reached only through one of the
  profile's runtime departures (a `call_once` rerun after the runtime's reset, TSS
  destructor invocations past C17's budget or skipped by a truncated pass, `tss_create`'s unwritten `*key`, the null-key clear, the result
  departures; CONCURRENCY.md 1.2.29 to 1.2.36); blocking, on the follow-up that
  CONCURRENCY.md 12 lists (#477).

**Open for the inventory**: complete docs/C-SEMANTICS.md's inventory
with a mechanical check where possible; later finds are added in
batches, without a review cycle of their own (coordinator, 2026-12-17).

### Other in-flight work on `Mem`

Quake's variadic definitions (Q4, coordinator 2026-12-20) build on the
existing concrete System V `va_list` layout (`Mem.vaSlots`, `Mem.vaLive`),
which supersedes the abstract cursor of docs/design/ABI-MATCH.md
section 8 (PR F). On main, entering a variadic definition
(`CallStep.internalVa`) allocates two fresh source blocks after binding
the parameters, the register save area and the overflow area (one byte
when no argument is passed on the stack), and both go on the callee's
`endBlock` list, so they die when it returns. They are source blocks of
the callee's activation; the caller's machine argument area, where the
System V ABI places the stack arguments, belongs to the compiled code
and is not a source allocation, so neither the type nor the lifetime of
the source overflow block applies to it. This task keeps that layout; three of its PRs pass
through the transitions: PR 3b gives the two source blocks
`DeclTy.untyped` (section 4.5), PR 3c checks writability of only the
bytes each `va_*` rule writes (the 3c row), and PR 3d moves the
`va_list` accesses off the volatile ranges. Each rebases
on whichever version of the allocation and access rules lands first, as
does PR 4, which adds one `Mem` field (`undefNext`) and touches the same
transitions (`Red.vaEnd`, the save-area allocations).

## 10. Rulings

All of this note's questions are ruled (coordinator, 2026-12-17): Q1
(a), #162 lands with its ranges and PR 3 replaces them; Q2, a
`BlockKind.mergeable` constructor, literal types kept faithful (section
4.2); Q3 (b), the `eff` field only; Q4, the profile per unit; Q5 (b),
`-ffp-contract=fast` and `-ffinite-loops` accepted as refinements
(landed in PR 2); Q6 (a), the libatomic calls a private, silent target
transition (section 7).
