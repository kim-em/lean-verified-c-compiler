# Pointers that carry the subobject they designate: design

Status: **design note** for decision 52:b (2026-12-17; staffed 2026-12-21
under ledger 182:a). It adds no Lean code. It fixes the representation of
a pointer's subobject provenance, the rules that narrow and widen it,
every C17 rule whose modelling changes, the order of the migration and
the obligation of each PR. Details are left to each PR (section 11). The
implementation starts only after docs/design/C17-PROFILE.md's PR 3d has
merged and this note is approved (section 10.1).

Inputs:
- `.decisions/resolved/52-subobject-provenance.md` and the design audit
  of 2026-12-17, section P2 (`.decisions/design-audit-2026-12-17.md`);
- ledger 182:a, the interim declared-type member rule for expat (C1 in
  `Expr.lean`, C2 in `Slice.lean`), which this design replaces;
- decision 51 and docs/design/C17-PROFILE.md: typed blocks (`Block.ty`,
  `Sub`, `Leaf`; PR 3b, merged), writability per bit (PR 3c, #1008) and
  volatility per bit (PR 3d, in progress). Its section 8 names this
  task's interface;
- decision 72: nothing may become less defined than C17 by accident;
- `VerifiedCCSpec/Spike/Mem.lean`,
  `VerifiedCCSpec/C/{Mem,Expr,Value,Step,Env,Layout,Subobject,Program,Tls}.lean`,
  docs/C-SEMANTICS.md (*Pointer operations*, *Pointer arithmetic within a
  structure*, *Arrays of arrays*, *Byte accesses through a member*,
  *Unsequenced accesses*, *Known imprecisions*), docs/TRUST.md, PLAN.md
  (*Hardening*), docs/design/OPT.md, docs/design/COMPILER-ARCH.md (*The
  memory bridge*);
- C17 (N2176), cited like docs/C-SEMANTICS.md by N1570's clause and
  paragraph numbers. In particular the qualifier rules are 6.7.3p6 (N1570;
  N2176's p7) throughout.

Issues folded in: #599 (the umbrella), #300 (fam-decay and
fam-ptr-decay), #783 (c17-153) and #455 (member-aware `Touch`).
Follow-ups filed: #1040 (designation-aware `ZeroDst`, c17-7) and #1041
(designating static and thread-local initialisers).

Queued items this replaces, not to be done separately (section 9):
subobject-ptr-bounds, fam-ptr-decay, fam-decay, char-member-followups,
designator-commit, arraydecay-commit. Section 9 also covers #217's interim
bit-field/character rule and #220's flexible-array layout requirement.

**Rulings.** On 2026-12-21 the coordinator ruled on the design
questions Q1 to Q9 and on the round-1 questions R1 to R6. After review
rounds 2 to 4 it ruled on further questions, listed by round as R2.x,
R3.x and R4.x. All of the rulings are in section 12, and the sections
that apply them cite them as *(ruling …)*.

## 1. The problem

A pointer value is one of three forms (`Spike/Mem.lean`): `.blk b off`, a
block and a byte offset; `.addr a`, an address with no provenance; or
`.amb b₁ b₂ i` (today's form, without the `PtrSub` section 2.2 adds), a pointer from an integer that may be one past the end of
`b₁` or the start of `b₂` (TS 6010). For a block pointer, the range
checks of arithmetic (`Mem.PtrAdd`), of accesses and decays
(`Mem.Resolve`), of member selection (`Red.member`), and of relational
comparison and subtraction (`Mem.SameObj`) are all against the whole
block. C17's bounds are those of the array object the pointer points into
(6.5.6p7, p8; J.2 "an array subscript is out of range, even if an object
is apparently accessible with the given subscript"). C17's accesses also
refer to the object an lvalue designates (6.5.2.3p3, p4; 6.7.2.1p15, p16;
6.7.3p6). The model cannot tell these apart, which has three
consequences:

1. **Spurious undefined behaviour and the refusals that keep it out**
   (the unsafe direction). The unsequenced-access check cannot tell a
   byte member reached through a pointer from a representation access,
   and judges `lvRepr` by the lvalue's syntax. Where that would make a
   defined program `wrong`, the intake refuses the program instead
   (`slice.union-addr`, `slice.union-unseq`, `slice.pun`,
   `Slice.checkBackCast`). A refused form costs a refusal, not a `wrong`
   execution. A form that no refusal catches (a pointer from foreign
   code, a `lvRepr` form the refusals do not match) is a `wrong`
   execution. Section 4.2's "Today" column gives which applies to each
   of D1 to D5. Separately, an empty
   flexible array member's decay through a pointer from foreign code is
   `wrong` (c17-153).
2. **Missing undefined behaviour** (more defined than C17). Row bounds,
   member-array bounds, decays of non-existent arrays, members through
   loaded pointers (c17-14, c17-17, c17-98, c17-100, c17-104, c17-108,
   c17-160), and qualifier checks that fall back to "every leaf"
   (C17-PROFILE section 4.3; c17-6, c17-15).
3. **Blocked optimisations.** Field-sensitive alias analysis, SROA of
   aggregates whose address escapes only into member pointers, and a
   subobject-precise `__builtin_object_size` (PLAN.md, *Hardening*).

There is also about 750 lines of trusted syntactic designation recovery:
`lvRepr`, `memberBaseCast`, `ptrCast`, `elemRepr`, `arrRepr` and their
bases (Expr.lean 108-257), and `namedObj`, `ptrObj`, `parentObj`,
`firstMemberObj` and `subscriptObj` behind `VolTouch` (Expr.lean
2700-3330). It exists only because pointers do not record what they
designate. It is conservative wherever a pointer passes through memory,
and it is the main source of the intake refusals above.

## 2. Representation

### 2.1 Where the types live

Three modules, so that no import cycle arises:

- `VerifiedCCSpec/C/Ptr.lean` (trusted, data only): `BlockId`, `Loc`,
  `Bound`, `Des`, `PtrSub`, `Ptr`, `Ptr.loc`, `AByte`, `PlaceCon`. It
  imports only the frontend's `QualType` and `SubobjectStep`. `C/Mem.lean`
  imports it and drops `export VerifiedCC.Spike (BlockId Ptr AByte
  PlaceCon)`. The memory relations read only `Bound` (section 3.3, 3.4).
- `VerifiedCCSpec/C/PtrSub.lean` (trusted): the constructors shared by C
  and the IR (`PtrSub.root`, `PtrSub.member`, `PtrSub.decay`,
  `PtrSub.conv`, `Des.resolve`, `Des.boundOf`). They import `Layout.lean`
  and `Ptr.lean`, and take everything else as explicit arguments, in
  the context record `PCtx` of section 3: the unit tables, the block
  size, the profile's `flexArrays` level, the unit correspondence of
  section 3.2, and the evaluated dimensions of a variably modified type. They do not read a `Block` or the
  linked program.
- `Des.Decl` (section 2.2), which reads `Block.ty` and the linked
  program's correspondence, lives beside the rules that use it, after
  `Linked` (`C/Expr.lean` or a new `C/Designate.lean`).

The move to `C/Ptr.lean` is #599's minimal separation, which
C17-PROFILE's PR 4 also waits for. The spike keeps its own `Spike.Ptr` and
`Spike.AByte`, unchanged with its proofs. The spike's `Event` and `Access`
carry no pointer (`Spike/Lang.lean`), so they stay where they are.
S0 edits docs/TRUST.md in two places: the entry "the spike's
`Spike/Lang.lean` and `Spike/Mem.lean`, still in the specification for
`Event`, `Access` and the pointer representation" loses its last item,
and the specification library's overview lists the new trusted modules
`C/Ptr.lean` (S0) and `C/PtrSub.lean` (S2a) with their definitions.

### 2.2 The types

The pointer metadata is named `PtrSub`, because `C.Sub` is already the
layout relation `Sub O n path o t q` (`Layout.lean`), which stays as it
is.

```lean
/-- Where a pointer is, without its subobject: what placements, recorded
comparisons, the environment and the flat memory see. Today's `Ptr`. -/
inductive Loc where
  | blk (b : BlockId) (off : Nat)
  | addr (a : BitVec 64)
  | amb (b₁ b₂ : BlockId) (i : Nat)

/-- The bytes `[lo, hi)` of its block that a pointer may range over.
Arithmetic stays within `[lo, hi]` (one past included, C17 6.5.6p8), and
an access within `[lo, hi)`. `past = false` only for the bound of a
hypothetical element (section 2.2): arithmetic then stays within
`[lo, hi)`, since no pointer one past that element may be formed
(6.7.2.1p18). -/
structure Bound where
  lo : Nat
  hi : Nat
  past : Bool

/-- How an lvalue chain designated an object: a root view (an object of
type `ty`, in unit `unit`'s tables, at byte `at` of the block, whose
storage ends at byte `lim`), and the path from it (the frontend's
`SubobjectStep`s, outermost first, in `unit`'s indices). `elems`: the
pointer ranges over the elements of the array at `path` (after a
decay), rather than designating the object at `path`. `chr`: the
pointer was converted to a character type since it was last bounded, so
no later conversion bounds it again (ruling R1). -/
structure Des where
  at : Nat
  lim : Nat
  unit : Nat
  ty : QualType
  path : List SubobjectStep
  elems : Bool
  chr : Bool

/-- The subobject part of a pointer's provenance. `bound = none`: the
bound is the whole block. `des = none`: no designation is known.
`hyp = some (lo, hi)`: the pointer was derived from a hypothetical
element occupying the bytes `[lo, hi)` (section 2.2), and no access may
touch those bytes (6.7.2.1p18). -/
structure PtrSub where
  bound : Option Bound
  des : Option Des
  hyp : Option (Nat × Nat)

def PtrSub.whole : PtrSub := ⟨none, none, none⟩

/-- `.amb b₁ b₂ i sub`: `sub` is the pointer's `PtrSub` when it
resolves to the start of `b₂`; resolving to the end of `b₁` gives
`PtrSub.whole` (section 3.2, *An ambiguous base*). -/
inductive Ptr where
  | blk (b : BlockId) (off : Nat) (sub : PtrSub)
  | addr (a : BitVec 64)
  | amb (b₁ b₂ : BlockId) (i : Nat) (sub : PtrSub)

def Ptr.loc : Ptr → Loc
```

The three combinations the rules produce:

| `bound` | `des` | Pointer | Made by |
|---|---|---|---|
| `none` | `none` | the whole block, nothing designated | an integer or byte round trip, the environment, `malloc`, a static or thread-local initialiser (R5), an array of zero-size elements (section 3.8) |
| `some r` | `some d` | bounded by, and designating, an array or object | the roots, member selection, decay, a conversion back along the designation (section 3.5) |
| `none` | `some d` | widened, designation kept | a conversion to a character type or `void *` (R1), or to another type that is not along the designation (Q1) |

No rule makes a bound without a designation (`bound = some r` with
`des = none`). `hyp` is orthogonal to the three combinations: it is set
by the rules of section 2.2 and kept by every later rule, conversions
included. The untrusted invariant `PtrSub.Coherent` states that a stored
bound is the one the designation gives (`Des.boundOf`, section 3). The
semantics is well defined without it.

**Why both a bound and a designation.** C17-PROFILE section 8 already
argues the point. A bound alone does not designate: in `union { const int
c; int i; } u`, both members have one range. The designated object is
also not the bound: `&a[1]` designates `a[1]` but may move within `a`.
When the bounds widen (`void *`), the designation is kept apart, so
`memcpy((void *)&u.x, …)` is still judged by `u.x` (section 5.2).

**The designated object at an offset.** In elements mode (`elems`), the
object designated at `off` is the element `i` of the array at `path`, of
element size `esz > 0`, at offset `o` within the root, when
`off = at + o + i * esz` and `i` is below the array's length (for a
flexible-like array, section 3.8, the elements that fit below `lim`). Its
path is `path ++ [.element i]`. The offset `at + o + n * esz` is the
array's one-past position.

**The hypothetical element** *(ruling R4.C)*. One exception to the
rule above: an empty flexible-like array (no element fits) has a
hypothetical element 0 at its start. Under 6.7.2.1p18 the array behaves
as if it had one element, but accessing that element, or forming a
pointer one past it, is undefined. Element 0 is designated there. The
pointer's bound is `[lo, lo + esz)` with `past = false`, and its `hyp`
is `some (lo, lo + esz)`. The two are kept apart:
- The bound governs arithmetic on the element pointer itself:
  `p->a + 0` is formed and `p->a + 1` is not.
- `hyp` governs accesses: no access of one or more bytes may touch
  `[lo, lo + esz)` (section 3.4).

  `hyp` is inherited by everything derived from the pointer: member
  selection, decay, arithmetic, and every conversion, `void *` and
  character types included. So it survives widening. In an allocation
  of `sizeof(struct S) + 1` bytes for `struct S { int n; int a[]; }`,
  one physical byte lies at the member's offset, but a one-byte
  `__builtin_memcpy` from `(void *)p->a` is still undefined there. Bytes
  outside `[lo, lo + esz)` are not affected, so `container_of` arithmetic
  from `(char *)p->a` back to `p->n` reads `n` as before.

A bound derived from the element's bound has `past = true`, like any
other bound:
- the range of a member selected into the element;
- the row of a decay, for an element of array type.

So one past a member or a row of the hypothetical element is a
formation the bound allows. The address coincides with one past the
element, and whether 6.7.2.1p18's "one past it" covers it is not
settled, so S2b names it as a more-defined case (section 4.3).

What can actually be formed is limited by the block checks, which stay
as they are today. `Red.member` asks that the structure fit within the
block, and `Mem.PtrAdd` asks that the result stay within it. A
hypothetical element extends past `lim` by definition, and `lim` is at
most the block's end. So member selection into the element, and
arithmetic past the block's end, stay undefined as today. Take
`struct S { int n; struct E { int x, y; } a[]; } s`:
- `&s.a[0].y` and `&s.a[0].x + 1` are `wrong`, as today, although C17
  permits forming them.
- That pre-existing less-defined case is named in docs/C-SEMANTICS.md
  beside c17-153: *Less defined than C17 (6.7.2.1p18): blocking* #1061.
- The bridge's `PtrTgt` invariant (`off ≤ blk.size`) is unchanged.

What this design adds for the hypothetical element:
- the formation of `p->a` and of `p->rows` for an empty member (D4);
- the decay of the hypothetical row `*r` for `int (*r)[2] = p->rows`,
  which asks 0 bytes (section 3.2);
- the `hyp` access restriction.

A hypothetical element is no layout object. The lemma `subAt?_sub` and
the qualifier checks are about real elements only. `subAt?` returns the
hypothetical element on a separate branch that no access consults.

Otherwise the
object designated is the one at `path`, at `at + o`. So the element
follows the offset, an index that comes back in bounds recovers the
element's path, and one past the end designates no object.

**Relation to `Block.ty`, `C.subobject`, `Sub` and `Leaf`.**
- A `Des` is a `Sub` witness of its own root view: `Sub O' n path o t q`,
  with `O'` the root's `ObjType` (the block's `Target`, `unit`'s tables,
  `ty`) and `n = lim - at`. C17-PROFILE's `Sub`, `Leaf`, `famElem` and
  `famElemIn` apply to the view, and S2b adds one rule for the elements
  of a flexible-like trailing array beyond its declared length (section
  3.8). The bound, the layout witness and the qualifier checks use one
  extent for a flexible-like array (`Des.boundOf`, section 3).

  Take a structure with a flexible member that is a member of a union
  with a larger alternative. Today `famElemIn` asks that the element
  fit within the size of the member structure holding it. For
  designated queries, the flexible member ranges to the root's `lim`
  instead, since 6.7.2.1p18 leaves "the object being accessed" open
  there *(ruling R2.4)*. S2b names this as a more-defined case.

  `famElemIn` itself is not changed. The extra elements come from the
  policy-gated rule of section 3.8 (`Sub.trailElem`, whose `FlexPolicy`
  also lists such a member), so fallback queries, which pass the empty
  policy, keep exactly today's witnesses (section 3.8).

  The function form is `C.subobject` generalised to flexible array
  members (`Layout.subAt?`, with the untrusted lemma `subAt?_sub` tying
  it to `Sub`, as 3b's lemma ties `subobject`).
- **Declared designations.** A designation is *declared* in block `blk`
  (`Des.Decl blk d path₀`) when its root is the block's declared object:
  `blk.ty = .declared O`, `d.at = 0`, `d.lim = blk.size`, `d.ty`
  compatible with `O.type`, and `path₀` is `d.path` translated from
  `d.unit`'s indices into `O.unit`'s, by the step translation of section
  3.2 (`Linked.stepMap`). A declared designation makes the attribute checks exact
  (section 5). Any other designation (a cast root, untyped storage, an
  environment object of `unknown` type) keeps the fallbacks. `Des.Decl`
  is how a designation becomes declared; `Block.ty` is also read, as
  today, by the qualifier fallbacks, by 182:a's declared-type test and by
  the layout attributes (`ConstAt`, `VolatileAt`, `AtomicAt`).
- `PtrSub.whole` starts with the block's bounds, no designation and no
  `hyp`, which is what today's `Ptr.blk b off` has. It does not make the
  rules that consume it behave as today:
  - a member selected through a whole base gets a narrowed `PtrSub`
    (section 3.2);
  - a whole fixed-array designator's decay asks #885's 0 bytes, where
    today's rule asks its extent (case (c), section 3.2).

**Equality and placement.** `PlaceCon`, `locOf`, `Consistent`,
`PlaceWith`, `MayAlias`, `ptrAddr`, `LivePtr`, `PtrToInt` and `Aligned`
are about locations and take `Loc` (through `Ptr.loc`). `PtrEq` ignores
`sub`: for `struct { int a[2], b[2]; } s`, `&s.a[0] + 2 == &s.b[0]` is
true when `s.b` immediately follows the array `s.a` in the address space
(6.5.9p6). So Correctness.lean's `pins`, which builds
`⟨.blk b 0, .addr …, true⟩ : C.PlaceCon`, keeps its text byte for byte.
Its meaning, a placement constraint, is unchanged. Only the
statement-deps goldens change *(ruling Q7)*.

`Ptr` keeps `DecidableEq`. `QualType`'s instance is lean-c-frontend's
(`Check/WellTyped.lean`). If importing it into `C/Ptr.lean` is unwanted,
`Des.ty` becomes an index into a per-unit type table; PR S2a decides.

## 3. Narrowing and widening

Every rule below that builds a `PtrSub` is a function of
`C/PtrSub.lean`, applied with the same arguments by the C semantics and
by the IR, so the lowering reproduces it (section 7).

**Resolution.** `Des.resolve d off T` finds the object of type `T`
(compatible, qualifiers aside) at `off` along the same-address chain of
`d`. Let `B` be the object `d` designates at `off` (section 2.2). The
candidates are:
1. `B` itself;
2. upward: `B`'s ancestors at the same address, each one an enclosing
   structure of which the previous is the initial member, a union of which
   it is a member (6.7.2.1p15, p16), or an array of which it is element 0;
3. downward: `B`'s descendants at the same address, each one the initial
   member of a structure, a member of a union, or element 0 of an array.

Siblings are never candidates (an ancestor's other members are reached
only by a member selection through it). The result is `B` if it matches.
Otherwise it is the unique matching candidate, if there is exactly one.
Several matches (`(struct S *)&u` for `union U { struct S a, b; } u`)
give no result, as does an offset where `d` designates no object (one
past, or outside the root view). Two restrictions:
- for an access of character type, only `B` itself is a candidate:
  `*(unsigned char *)&u` for `union { unsigned i; unsigned char c; } u`
  is a byte of `u`'s representation (6.3.2.3p7), not the member `c`,
  while `*(unsigned char *)(void *)&u.c` is `c` (section 5.1);
- one exception, used only by conversions (section 3.5), never by member
  selection, decay or an access. It has two cases:
  - at the one-past position of an elements-mode array, `T` compatible
    with the element type resolves to that position;
  - in object mode, at the one-past position of the designated object
    when that object is not an array element (an array of one, 6.5.6p7,
    array-typed objects included), `T` compatible with the object's type
    resolves to it.

  So a round trip of a one-past pointer is bounded by its array again.
  `(int *)(void *)(&s.a + 1)` for `struct { int a, b, c; } s` is bounded
  by `s.a` (N5). `(int (*)[2])(void *)(&s.a + 1)` for a member `int a[2]`
  followed by another member is bounded by `s.a` as an array of one.
  S2b pins this case: after the round trip, `- 1` returns to `&s.a` and
  a further `+ 1` is undefined;
- for the qualifier checks only (section 5.2), never for bounds or
  `Touch`, a candidate also matches when its type is the signed or
  unsigned type corresponding to a type compatible with `T` (6.5p7): so
  `*(unsigned int *)(void *)&u.v` for `union { volatile int v; int i; }
  u` is judged by `v`, as `ptrObj` judges it today.

**The bound of a resolved object.** `Des.boundOf d R` is the range of the
innermost array of which `R` is an element (the whole array, 6.5.6p7,
p8), or of `R` itself as an array of one, clipped to the range of every
flexible-like array above it. A flexible-like array (section 3.8)
ranges up to `d.lim`, rounded down to whole elements. When `d` is
declared (`Des.Decl`), an array is flexible-like if it is so in `d`'s
root type or in the block's declared type (translated path): a
compatible declaration in another unit with `char data[1]` for the
defining unit's `char data[]` (which `CompMatch` accepts) does not
shorten the defined object's flexible member (6.2.7p1, 6.7.2.1p18). The
constructors take the declared type as an argument for this.

**The context of a rule.** Every constructor of `C/PtrSub.lean` takes
one explicit context record, `PCtx`, which the C rule and the IR
instruction fill in alike:
- the acting unit `u`, the unit whose tables the operation's types are
  in. Each operation acts in exactly one unit, the unit of the
  expression that performs it:
  - a call's argument conversions act in the caller's unit, by the
    prototype in scope;
  - a return's conversion acts in the callee's unit;
  - a conversion inside a linked callee acts in that callee's unit;
- the unit tables of `u` and of `d.unit`;
- `Linked.stepMap` between them (section 3.2) and the rooted
  compatibility relation it is defined from;
- the block's size, and for a declared designation the block's declared
  type (`Block.ty`);
- the profile's `flexArrays` level of the root unit;
- for a variably modified type, the evaluated dimension vector: every
  run-time length of the type, outermost first, read from the
  activation's saved bounds as `vlaExact` reads them. This is the vector
  itself, not the byte extent `vlaExact` computes from it, so `int[2][3]`
  and `int[3][2]` stay distinct (6.7.6.2p6).

A designation of a VLA keeps its snapshot type, with every dimension a
constant (section 3.1). Resolution compares a variably modified `T`
with it dimension by dimension. The fresh roots made by decay and member
selection take their type from the context in the same way. The IR's
`ConvSub` and `Narrow` payloads carry the same unit index, target type
and dimension operands (section 6).

### 3.1 Roots

| Lvalue | Pointer |
|---|---|
| a variable, local or global (`Red.localVar`, `Red.globalVar`) | `.blk b 0 (PtrSub.root …)`: `des = ⟨0, blk.size, u, t, [], false, false⟩` (`t` the variable's type in the accessing unit `u`), `bound = [0, blk.size)` |
| a variable length array (`Red.localVar` of a `vlaTy` block) | the same, with `t` the snapshot type `vlaTy` gives `Block.ty` (its run-time lengths as constants), so the designation outlives the activation that saved the lengths |
| a compound literal (`Red.litDone`) | the same, with the literal's type |
| a string literal (`Red.stringLit`) | the same, with its array type |
| a function designator | `PtrSub.whole`: a function block is not an object |
| `__builtin_alloca` (`Step.alloca`), `malloc` and the other allocations | `PtrSub.whole`: untyped storage, with no declaration to snapshot (S2a pins `alloca` beside a VLA root) |
| a static or thread-local initialiser's address constant (`initItemBytes`, the TLS template) | `PtrSub.whole` *(ruling R5)*: the relocation records only a block and an offset, and `&s.a[1]` and `&s.b[0]` may coincide. More defined than C17 (named in S2b; #1041) |

A global defined in another unit gets a root in the accessing unit's
indices. `Des.Decl` translates it. An environment object whose block has
`ty = unknown` gets a root that is not declared.

### 3.2 Narrowing: member selection and array decay

**Unit correspondence.** A step appended to a designation is first
translated from the accessing unit's indices into `d.unit`'s. The
translation is a function, `Linked.stepMap (u, c) (u', c') i`, not the
existential `Linked.CompatBy`. It takes both composites: the source
composite `c` in unit `u` and the destination composite `c'` in unit
`u'`. The destination is not searched for: it is the type at the
resolved path `R.path` in `d.unit`'s tables (so several compatible
entries in a table never make it ambiguous). `Des.Decl` uses the same
function in the other direction, from `d.unit` to the block's declared
unit, with the composites read off the two paths. The member is
the one of the same name (6.2.7p1 requires the same member names), or
for an unnamed member the one `MembersCorrespond` pairs it with. An
`.element` step translates to itself; array types are compatible by
element type and length (6.7.6.2p6). A forward declaration is translated
at its completion's entry. S2a defines `stepMap` with the lemmas that it
gives a correspondence `CompatBy` and `MembersCorrespond` accept, that
the two directions are inverse, and that it is the identity within one
unit, and pins a union whose members are reordered across units. Where no translation exists,
the rule makes a fresh root in the accessing unit, as below. The IR
receives `stepMap`'s table with the unit tables (section 6).

**Member selection** (`Red.member`, the bit-field designator, and their
IR forms). For `e.m` or `p->m`, the designator is `.loc (.blk b off s)`
of type `struct c` (or union), member `i` at offset `mo`, in the
accessing unit `u`'s tables. The structure must fit within the pointer's
bound: `[off, off + size c) ⊆ bound s`, where `bound s` is `s.bound`'s
range, or the block's when it is `none`. For the bound of a hypothetical
element (section 2.2), the structure must be that element or lie within
it. Today's check, that the structure fits within the block, stays as a
separate premise. Section 4 lists the new undefined behaviour. The
result is `.blk b (off + mo) s'`, with `s'.hyp = s.hyp`:
- if `s.des = some d` and `Des.resolve d off (struct c) = some R`:
  `des' = {d with path := R.path ++ [.member c' i'], elems := false}`,
  where `c', i'` translate `c, i` into `d.unit`. The root, and so its
  `lim`, is kept;
- otherwise a fresh root: `des' = ⟨off, lim', u, struct c, [.member c i],
  false, false⟩`, with `lim'` the end of `bound s`;
- `bound' = Des.boundOf des' (the member)`. A flexible array member, and a
  trailing array that `flexArrays` treats as flexible, ranges up to the
  root's `lim` (section 3.8), never just to the end of the structure
  pointer's bound. So `r->a` for `r = (struct S *)&p->n`, with `p` into
  `malloc`ed storage, still reaches the allocated tail. Inside a
  hypothetical element, `bound'` is the member's own range, with
  `past = true` (section 2.2).

**An ambiguous base** *(ruling R4.D)*. `Red.member` normalises the base
and commits it by the structure's size, as today (`Mem.commitAdd`). An
ambiguous pointer `.amb b₁ b₂ i sub` carries the `PtrSub` it has when it
resolves to the start of `b₂`. When it resolves to the end of `b₁`, its
`PtrSub` is `PtrSub.whole`. `Mem.norm` gives `.blk b₂ 0 sub` or
`.blk b₁ (size b₁) PtrSub.whole`.

If the normalised base is still ambiguous and the member's offset is 0,
the result is the original `.amb` value with its `sub` replaced by
`sub'`. `sub'` is the member's `PtrSub` computed, by the rule above, for
the upper interpretation `.blk b₂ 0 sub`. So:
- `p->c` at offset 0 keeps the member's identity. For a shared
  `union U { unsigned i; unsigned char c; } u` reached as such a
  pointer, `((u.i = 1) != 0) + p->c` stays a member access of `c` and
  does not conflict with `u.i`, as today (section 5.1);
- the location and the choice identifier stay those of `Mem.PtrAdd.ambZero`
  today. Every copy keeps the identifier, so fragments mixed from it
  and from an alias reassemble by location (section 3.6), and its later
  uses see the commit through `Mem.norm`.

The bit-field designator does the same at offset 0: its `.amb` result
records the field's path in `sub'`.

If the offset is nonzero, `ambUp` gives `.blk b₂ mo`. The result is the
member's `PtrSub` for the upper interpretation, as above.

A base that normalisation resolved is a block pointer with the `PtrSub`
`Mem.norm` gave it, and is treated as one. S2a pins three cases:
- the offset-0 member;
- the offset-0 bit-field designator;
- a stored alias of each.

The bit-field designator becomes a reduction of its own, `Red.bfMember`.
In S2a it builds the designator: the structure's `PtrSub`, with the
field's member path recorded (a bit-field is no subobject,
`Leaf.bitField`), for `Touch` and for the field's qualifier witness. Its
failure is exactly today's: `RedUB.bitFieldAt`, which already refuses a
null, dead or short base when the base has been evaluated, before the
right operand of `p->f = g()` runs, applies at the new redex with the
same premises and at the same point, and `BFAt`'s check at the load or
store stays too. So S2a changes no trace. S2c adds the commit of an
ambiguous base (`Mem.commitAdd` by the structure's size, N11). It
commits only after the normalised candidate passes that check. If the
check fails, the existing `RedUB` applies and nothing is committed. This
is the only change to `Red.bfMember` after S2a, and the fit check does
not move.

After a commit to the upper block, the pointer is a pointer into that
block for its lifetime. Once that block dies, every later use of any
copy of the pointer is a use of a pointer to a dead object, undefined by
6.2.4p2. Such uses include equality, an ABI read, and arithmetic. Today
the uncommitted value would still normalise to the live lower block.

Take `p->f = g()` in a designator-first schedule, where `g` frees the
upper candidate, compares another copy of `p` with null, and exits
without returning. Today the copy normalises to the lower block and the
comparison is defined. After S2c it is undefined.

N11 lists this consequence alongside the later arithmetic one, and S2c
pins the interleaving next to the two subtraction orders.

**Array decay** (`Red.arrayDecay`). For the lvalue `.loc p` of array type
`T[n]` (or `T[]`, or variably modified), `p` is first normalised
(`Mem.norm`). Then, for `.blk b off s`, one of three cases applies:
- (a) `s.des = some d` and `Des.resolve d off (T[n])` (or `T[]`) gives
  the array object `R`: `des' = {d with path := R.path, elems := true}`.
  `R.path` includes the `.element i` step when `R` is an element of an
  enclosing elements-mode array, so a row of `u.rows` keeps its declared
  path. `bound' = R`'s own range as an array: `n` elements, or for an
  incomplete or flexible-like array the elements that fit below `d.lim`.
  A zero-length array of positive-size elements (GNU `int a[0]` that the
  profile level does not treat as flexible) resolves with the empty range
  `[lo, lo]`: `a + 0` is formed, nothing is accessed, `a + 1` is
  undefined. An empty flexible array member resolves (it is an object,
  at its offset), with an empty range, and its elements are the
  hypothetical one; so the hypothetical first row of an empty flexible
  member of array type (`int (*r)[2] = p->rows; *r`, section 2.2) also
  resolves. Its decay's bound is the row's range, with `past = true`,
  and `hyp` is kept (section 2.2). For a variably modified `T`, `R`
  matches only if its dimensions, as the designation's snapshot records
  them, equal the evaluated dimension vector of the accessing type,
  dimension by dimension (section 3, *The context of a rule*). An
  unspecified `[*]` or `[]` length matches any. For example, a
  captured pointer to `int[3]` reaching `int (*p)[n]` with `n = 4` does
  not resolve, and falls to case (b) or (c), which ask the run-time size
  as today. The IR's decay carries the same evaluated length operand;
- (b) otherwise, if `s.bound = some r`: the pointer must not be at or
  past the end of `r` (`off < r.hi`), and the array must fit
  (`off + total ≤ r.hi`, where `total` is `decayExtent`'s fixed or
  run-time size, 0 for an incomplete array). The result is a fresh root
  over one span, `[off, hi)` with `hi = off + total` for a complete type
  and `hi = r.hi` for an incomplete one: `des' = ⟨off, hi, u, T[k], [],
  true, false⟩`, `k` the elements of the span, and `bound' = [off, off +
  k * size T)`;
- (c) otherwise (`s.bound = none`: a whole or widened pointer): #885's
  rule, and a pointer at the end of its block is allowed. The result has
  `bound' = none` and, if `s.des = some d`, `des'` a fresh root as in (b)
  with the span `[off, block end)`, otherwise `des' = none`.

In every case the decay keeps today's `Mem.Resolve` call for the
location: a null, `.addr` or dead pointer, a function block, and a
misaligned one (an `int (*)[2]` from a misaligned `void *`) stay
undefined, through the decay's `RedUB` rule. Only the byte count it asks
changes, and it is stated here once:

| Case | Bytes asked |
|---|---|
| (a) | 0 |
| (b) | `total`: the fixed size, or for a variably modified array its run-time size from the saved bounds |
| (c) | #885's: the run-time size for a variably modified array, 0 for any other |
| an unresolved ambiguous base | 0, fixed or variably modified, judged by `ZeroPick` (below; ruling R4.A) |
| an element type of size 0 (GNU `int a[2][0]`) | today's `decayExtent` request, unchanged; the result is `PtrSub.whole` (section 3.8) |

Separately from validating the location, a variably modified `T`'s
designation records the snapshot type, its lengths taken from the saved
bounds as `vlaExact` gives them today.

**An unresolved ambiguous base** *(ruling R4.A)*. After normalisation,
an ambiguous pointer's decay asks 0 bytes, whether the array is fixed
or variably modified. It is judged as `ZeroPick` judges a zero-byte
argument. The pointer is valid both as the end of the lower block and
as the start of the upper one:
- when both candidates are valid (`ZeroArg`'s `ambLo` and `ambHi`),
  nothing is committed (`ZeroPick.both`). A foreign `s.rows` of an empty
  `int rows[][2]` at the end of a live block, with another block starting
  at that address, keeps its lower interpretation, whether the caller
  spells the row type `int (*)[2]` or `int (*)[n]` with `n == 2`;
- when only one candidate is valid, the pointer is committed to it
  (`ZeroPick.lo`, `ZeroPick.hi`).

`ZeroArg` has no alignment premise, so `ZeroPick` alone is not the whole
validation. The decay's alignment check, part of today's `Mem.Resolve`
call, comes first. A misaligned pointer fails it for both candidates
before `ZeroPick` runs, and nothing is recorded.

This rule replaces the commit to the upper block by the bytes asked,
which round 3 had proposed (N9, dropped). That commit would have made a
defined program `wrong`: once the upper block was freed, `p != 0` would
have been undefined for the foreign empty member above when spelled
with a run-time row length.

Asking 0 bytes for a variably modified row is more defined than today's
run-time size request, and it is named under c17-160 and c17-104 (section
4.3). c17-108, the ambiguity of an uncommitted decay, stays named
unchanged.

A commit by `ZeroPick.lo` or `ZeroPick.hi` happens only when the other
candidate is invalid. That candidate is dead, which lasts, or is no
object, which also lasts. A later use could therefore never have taken
it, and S2c proves that the commit makes no execution `wrong`: the
commit adds no row to section 4.1.

The decay's result is the original value `p`, as today, with its `sub`
replaced by the decay's `PtrSub` for the upper interpretation (*An
ambiguous base*, above). It is not the normalised form, so:
- every copy of that value, fragments included, keeps the same choice
  identifier;
- reassembling a pointer from fragments of the decay's result and of an
  alias agrees on `Ptr.loc` and sees the recorded choice through
  `Mem.norm`;
- no fresh ambiguity is minted.

A pointer whose ambiguity normalisation already resolved (a recorded
choice, or a dead candidate) commits nothing. A dead candidate is not a
choice, and the rule records none for it.

S2c's fixtures cover both spellings of the foreign empty row, `int (*)[2]`
and `int (*)[n]` with `n == 2`. In each, the decay records no choice, the
upper block is freed, and `p != 0` and an ABI read of `p` stay defined.
A misaligned `void *` converted to a row pointer fails at the decay,
both as a block pointer and as a reachable ambiguous address, and
records no choice.

**`&` and `*`** change nothing (`Red.addrOf`, `Red.deref`). `&*p` is `p`
(6.5.3.2p3), and `*p` of an array pointer is a designator whose decay is
judged above. So `*p` for `int (*p)[] = &s.data` decays by case (a),
even when the member is empty (#300, #783, c17-153).

**Complex parts** (`Red.complexPartLoc`). `__real__ z` and `__imag__ z`
keep the designator's bound, and keep today's checks (the whole complex
object's fit and alignment exception, and the commit by the complex
size). A complex object has the representation of an array of two
elements of its real type (6.2.5p13), so the bound, which is a byte
range, is the same for the complex object and for its two parts. The
designation is materialised to the complex object: if `d` is in elements
mode over an array of complex elements, `des' = {d with path := B.path,
elems := false}`, so `&__imag__ a[0]` for `double _Complex a[2]`
designates `a[0]`. What the access is of (the part or the whole) is
derived at the access, by containment in that object (section 5.1), not
from the syntax, so it survives storing `&__imag__ u.z` and loading it
back.

### 3.3 Arithmetic

`Mem.PtrAdd` on `.blk b off s` with byte offset `k`: both `off` and
`off + k` must lie within `[lo, hi]` of `bound s`, one past the end
included (6.5.6p8). For a bound with `past = false`, they must lie
within `[lo, hi)`, so no pointer one past a hypothetical element is
formed (6.7.2.1p18). The block checks (alive, an object, within the
block) stay as a separate premise. `s` is kept, `hyp` included, and the
designated element follows the offset.

An ambiguous pointer `.amb b₁ b₂ i sub`:
- `ambZero` keeps `sub`;
- `ambUp` is `PtrAdd` on the upper interpretation `.blk b₂ 0 sub`;
- `ambDown` is `PtrAdd` on `.blk b₁ (size b₁) PtrSub.whole`.

### 3.4 Accesses

`Mem.Resolve` of `n ≥ 1` bytes at `off`: `[off, off + n) ⊆ bound s`, as
well as within the block. If `s.hyp = some (l, h)`, then `[off, off + n)`
must also be disjoint from `[l, h)`: a hypothetical element is never
accessed (6.7.2.1p18, N13). This holds through a widened pointer too,
for a typed access, a character access and a builtin copy alike. So a
pointer one past its array is never dereferenced (6.5.6p8). The other
checks are unchanged. A zero-byte
request (the memcpy of 0 bytes, `ZeroArg`) keeps accepting a pointer one
past its bound.

The width of an access is that of its lvalue's type, or a library rule's
byte count. For an ordinary scalar dereference through a narrowed pointer
of the designated element's type, the access is one element. A complex
part reads half of its complex object (section 3.2). A library copy
(`Red.memcpy`) reads its byte count through pointers its call has already
converted to `void *`, which are widened (section 3.7).

### 3.5 Conversions (6.3.2.3p1, p2, p7)

Every pointer-to-pointer conversion goes through `PtrSub.conv`: the
explicit ones (`Conv.ptrToPtr`, `Conv.castPtr`) and the implicit ones
(`Red.convQualImplicit`, and the conversions of arguments, assignments
and returns). It takes the context of section 3, with `u` the unit in
which the conversion acts and, for a variably modified `T`, its
evaluated dimension vector. Every rule keeps `s.hyp`. On an ambiguous
pointer, the rules apply to its upper interpretation (section 3.2). For
a conversion from `S *` to `T *` on `.blk b off s`, the first of these
rules that applies gives the result:

1. **To a character type** (any qualifiers; 6.3.2.3p7): `⟨none, s.des
   with chr := true⟩`. The bounds widen to the whole block and the
   designation is kept *(ruling R1)*. This comes first, so a qualifier
   conversion to `const unsigned char *` widens too. It is
   docs/C-SEMANTICS.md's existing reading that a character view reaches
   the whole object (c17-5).
2. **Qualifiers only, or a compatible pointee type** (6.3.2.3p2;
   `castPtr`, `addsQuals`, and a conversion that drops qualifiers): `s` is
   kept. So `(int *)&u.v` still designates the volatile `u.v`.
3. **To `void`** (6.3.2.3p1): `⟨none, s.des⟩`, with `chr` unchanged.
   This is why `memcpy(d, a, sizeof a)` works (section 3.7).
4. **To another type.** With `R = Des.resolve d off T`, for
   `s.des = some d`. If `d.chr` is set, the bound stays `none`: the round
   trip through a character pointer stays widened, whatever `void *` or
   qualifier conversions come between, a kept more-defined case (R1,
   section 4.3). The designation is still resolved, independently of the
   bound:
   - if `R` is an ancestor of `B`, the designation is rebased as below,
     `chr` stays set, and the bound stays `none`;
   - otherwise the designation is unchanged.

   So `(union U *)(const volatile unsigned char *)&u.c` for
   `union U { volatile unsigned char c; unsigned i; } u` designates `u`,
   and a copy out of it is judged as a copy of the whole union (section
   5.2), as without the character step. S4's whole-union copy fixture has
   this variant.

   If `d.chr` is not set:
   - `R` is `B`, the object `d` designates at `off` (or the one-past
     position of its array): `⟨Des.boundOf d R, s.des⟩`, a round trip back
     to the pointer's own object;
   - `R` is an ancestor of `B`: the designation is *rebased* to `R`. If
     `R` is an element of an array, `des'` designates that array in
     elements mode (`path` the array's, `elems := true`); otherwise `des'`
     designates `R` (`path := R.path`, `elems := false`). `bound' =
     Des.boundOf d R` *(ruling R2.1)*;
   - otherwise (a downward match, no match, or no designation): `⟨none,
     s.des⟩`, the bounds widen and the designation is unchanged *(rulings
     Q1, Q2)*.

Member selection and decay set `chr := false` in the designation they
build. So the bound is restored only where the pointer comes back to its
own object or to one enclosing it (6.3.2.3p7: converted back, the result
compares equal to the original pointer; 6.7.2.1p15, p16). A downward
conversion, to an initial member, widens and keeps the designation, and
the accesses and member selections through it resolve downward at the
access. Consequences:
- `struct S { int first, second; } a[2]`: `struct S *r = (struct S
  *)(int *)&a[1]`: the `int *` is widened with the designation of `a`'s
  elements kept, and the conversion back is to `B = a[1]`, so `r` is
  bounded by `a` again: `r - 1` is defined, `r + 1` (one past) is
  formed, and `r + 2` is not (N5).
- `(union U *)&g.i` rebases to `g`, and `->c` selects `g.c`.
  `Slice.checkBackCast`'s case is exact (6.7.2.1p16).
- For `union U { int x, y; } a[2]`, `(union U *)&a[0].x` rebases to `a`'s
  elements, so `((union U *)&a[0].x + 1)->y` designates the declared
  `a[1].y`.
- `memcpy((union U *)&u.c, &v, sizeof u)` copies into `u`, rebased: it is
  judged as a copy over the whole union (section 5.2), not as a write to
  the `const` member `c`.
- `*(int *)&u` for `union U { volatile int v; unsigned char b[4]; } u`
  widens with `u`'s designation; the access resolves downward to `v`, and
  the qualifier check starts there (section 5.2).
- `(int *)(void *)&a[1]` for `int a[4]` returns to `a[1]` and is bounded
  by `a` (N5), while `(int *)(unsigned char *)&a[1]` stays widened.
- expat's `((const struct normal_encoding *)enc)->type[i]`, with `enc`
  pointing to the initial member of a `struct normal_encoding`, rebases
  upward and designates its `type` array, declared when the object is.
- `(struct S *)&u` for `union U { struct S a, b; } u` resolves to nothing
  (two candidates) and widens; `->x` makes a fresh root (section 3.2).

The alignment check of `ptrToPtr` is unchanged. Its `fromVoidPtr`
exemption (c17-4) stays; section 4.3 says why.

`Conv.intToPtr` and `Mem.IntToPtr` give `PtrSub.whole` (a `.blk` result)
or `.amb`. `Conv.ptrToInt` reads only `Ptr.loc`.

### 3.6 Bytes, memory and the environment

- A pointer stored whole keeps its `PtrSub`: its fragments carry the
  `Ptr`. `__builtin_memcpy` (`Red.memcpy`) copies the fragments, so its
  copy keeps it too. A member reached through a loaded pointer is
  therefore designated (c17-100).
- **Reassembly** (`wholePtr`, `Decode.ptrWhole`). The fragments of a
  pointer are compared by `Ptr.loc` and fragment index, not by the whole
  `Ptr`. If all fragments also agree on `PtrSub`, the result has it; if
  their locations agree but their `PtrSub`s differ (a pointer assembled
  from the bytes of `&u.a` and `&u.b`, 6.2.6.1p4, 7.24.2.1p2), the result
  has `PtrSub.whole`, as wide as today. This applies equally to `.amb`
  fragments, whose location includes the choice identifier `i`. Two
  ambiguity values with equal candidates and addresses but different
  identifiers have different locations, so fragments mixed from them do
  not reassemble as a pointer. They take the integer-byte decoding route
  (`Decode.ptrInts`), and S2a pins this as the negative case of its
  reassembly fixtures.
- A byte-wise copy through character reads exposes the fragments and
  reads integers (`Decode.int`, `ExposeFrags`). Reloading them as a
  pointer goes through `IntToPtr` (`Decode.ptrInts`), so the result has
  `PtrSub.whole`. This is the byte round trip.
- **The environment.** A foreign `memcpy`, and every other environment
  write (`EnvOps.write`), writes integer bytes, as today. `OfAbi.ptr` and
  pointer bytes the environment writes decode as `PtrSub.whole`. `ToAbi`
  reads only `Ptr.loc`. Nothing the environment, an asm contract or a
  library contract is given can show a designation:
  - `Mem.envView`, the memory view given to the environment, to
    `AsmContract.pre` and to the contracts, maps every stored fragment's
    pointer to `PtrSub.whole`;
  - `AsmContract.pre` also receives the operands as `List (Option Val)`
    (`Env.lean`); these are projected the same way (`Val.erase`: a pointer
    value, and every fragment inside an aggregate or mixed byte value, to
    `PtrSub.whole`), while the execution state keeps the actual values;
  - `AsmContract.allowed` receives the log, the ABI operands, the
    history and the event (`Env.lean`). The external contracts receive
    `AbiVal`s or `ArgView`s, with the `SharedView` of memory. These are
    built from `Ptr.loc` and `Mem.envView` already, and S2a checks that
    each reads no `PtrSub`.

  S2a proves each contract's precondition, its success and its failure,
  invariant under changing only the `PtrSub`s of fragments and values,
  so S2a's unchanged-definedness claim holds.
- When `Mem.norm` resolves an ambiguity, it gives the `.amb` value's
  `sub` for the upper block and `PtrSub.whole` for the lower one
  (section 3.2). `Mem.commit` is unchanged. `Conv.intToPtr` and
  `Mem.IntToPtr` make `.amb` values with `PtrSub.whole`.

### 3.7 `memcpy(d, a, sizeof a)`

`a` (`int a[4]`) decays to `⟨[0, 16), ⟨0, 16, u, int[4], [], true, false⟩⟩`. The
frontend converts the call's destination to `void *` and its source to
`const void *` (`Elab/Body.lean`), so both are widened to `⟨none, des⟩`.
`Red.memcpy` resolves 16 bytes within the whole block, which is defined
when the library's other preconditions hold (live, disjoint, the
destination writable). The same holds for `__builtin_memcpy(&s.a, src,
sizeof s - offsetof(S, a))`, which also executes `Red.memcpy`. The
semantics has no intrinsic rule for `memset` or `memmove`: those calls,
an external `memcpy`, and `qsort`'s byte swaps go through the
environment's contract (section 3.6), whose byte policy is the same
whole-object view, as today. For `__builtin_memcpy`, which the semantics
executes itself, the qualifiers are judged by the kept designation
(section 5.2). The external calls are judged as today.

S2b adds end-to-end fixtures, each also checking the converted pointers'
`PtrSub`:
- `__builtin_memcpy(d, a, sizeof a)`, elaborated by the frontend and
  lowered, checking every copied element: once for a root array and
  once for a member array;
- the same call to the external `memcpy`, through its contract, checking
  the full root-array copy after the ABI projection;
- `__builtin_memcpy(&s.a, src, sizeof s)` with `a` at offset 0 and
  smaller than `s`. Its copy span exceeds the member's bound, so a
  conversion that kept the bound would fail it. This tests the model's
  whole-block allowance for a widened pointer (c17-5's reading), which is
  broader than the ordinary `memcpy(d, a, sizeof a)` case of 7.24.2.1p2.

### 3.8 One past the end, flexible array members, zero-length arrays

- **One past**: `off = hi` is a valid result of arithmetic and of `&a[n]`
  (6.5.3.2p3). It compares equal to the start of an object that
  immediately follows the array in the address space (6.5.9p6). It
  cannot be dereferenced (3.4), selected through (3.2), or decayed by case
  (b) (3.2).
- **Flexible array members** (6.7.2.1p18): the member's bound runs from
  its offset to the root's `lim`, in whole elements. For a structure in
  untyped storage (`malloc`), the root is the fresh one made at the first
  member selection, whose `lim` is the block's end, so `p->a[k]` is
  bounded by the allocation, also after a conversion back from `&p->n`.
  An empty member has an empty range. Its decay is defined (case (a)),
  its elements are not accessible, and `p->a + 1` is undefined. For a
  member of array type (`int rows[][2]`), the hypothetical first row
  decays too. Its bound is the row's range, its `hyp` forbids accesses,
  and the block checks still apply (section 2.2).
- **Trailing arrays and `Profile.flexArrays`** *(ruling Q3)*. The levels
  are GCC's `-fstrict-flex-arrays`: level 0 treats every trailing array
  member as flexible, level 1 those declared `[]`, `[0]` or `[1]`, level 2
  `[]` or `[0]`, level 3 only `[]`. The default is 0. A member array is
  *trailing* when it is the last member of its structure, and every step
  of its path above it in the root view is to the last member of a
  structure or to a member of a union, with no `.element` step: a
  structure that is an array element, or a non-final member, has no
  trailing array, so a trailing array never reaches into a sibling
  element when the root view keeps the `.element` step. A whole pointer
  to `a[0]` from the environment has no such step: member selection makes
  a fresh root ending at the block's end, so there a trailing array of
  `a[0]` reaches the following elements, as today (a kept more-defined
  case, under c17-98). A flexible-like trailing array's bound runs to the root's `lim`
  like a flexible member's; its declared length is not a bound. S2b adds
  the layout rule for its elements beyond the declared length
  (`Sub.trailElem`, of the element type, inheriting the array's
  qualifiers, like `famElem`), so that the qualifier witnesses and the
  bound agree. `Sub` and `Leaf` have no profile argument today, so the
  rule takes an explicit policy: `Sub` and `Leaf` gain an argument `fx :
  FlexPolicy`, the set of array paths of the root view to treat as
  flexible-like, and `trailElem` applies only to a path in `fx`.

  `trailElem` also covers the union extent of section 2.2: for a path in
  `fx` that is a flexible member of a structure that is a union member,
  it gives the elements past the member structure's size up to the
  root's `lim`. `famElemIn` keeps its own fit condition, unchanged.

  `Des.boundOf` and the designated qualifier check (S4) pass the policy
  computed for the designation: the root unit's level, together with the
  defining declaration's flexible members through `stepMap` (section 3).
  Every other consumer, the 3c and 3d fallbacks included, passes the
  empty policy. Since `famElem` and `famElemIn` are not changed, every
  fallback witness set is exactly today's. S2b proves the lemma that,
  under the empty policy, the new `Sub` and `Leaf` coincide with the old
  ones.

  The level is the root unit's (`Linked.profile d.unit`), so
  that every unit computing a bound for one designation computes the same
  one; for a declared designation, the defining unit's declaration also
  makes an array flexible-like (section 3). S2b pins the levels with a
  table-driven fixture: trailing `[]`, `[0]`, `[1]` and `[2]` under each
  level, checking formation, one past, and a nonempty access separately,
  plus a trailing array inside an array element.
- **Zero-size elements** (GNU `int a[2][0]`, an array of empty
  structures): the offset does not determine the element, so the decay of
  such an array, and member selection into such an element, give
  `PtrSub.whole`, bounded by the block as today. This is distinct from an
  empty flexible member with elements of positive size, which is
  designated.

## 4. Every C17 rule this changes

The obligation is decision 72 plus C17-PROFILE section 9's *Retiring a
more-defined entry*, with the grouping of section 8.1 *(ruling R2)*.
Every new `wrong` execution either has a `wrong` counterpart today, or
carries the retired entry's C17 clause and anchor from the table below.
Anything else is a stop. Every newly defined execution is defined in C17,
or has a *More defined than C17* entry naming what it forbids.

### 4.1 New undefined behaviour, with citations

| # | Case | Example (isolating) | C17 | Anchors updated (part) | PR |
|---|---|---|---|---|---|
| N1 | forming a pointer past a member array, a row, or a non-array object, beyond one past | `s.a + 3` for `int a[2]`; `a[0] + 4` for `int a[2][3]`; `&s.a + 2` for `struct { int a, b, c; } s`; each evaluated and discarded (a static initialiser's address constant, 6.6p9, keeps `PtrSub.whole` and is not in this row: R5, #1041) | 6.5.6p7, p8, J.2 | c17-14 (formation), c17-17 (row index), c17-98, c17-104 (rows) | S2b |
| N2 | an access at one past, or beyond, a member array, a row or a non-array member, the pointer's formation being defined | `*(s.a + 2)` for `int a[2]` followed by `int b`; `*(a[0] + 3)`; `(&s.x)[1]` | 6.5.6p8 (no `*` of one past), J.2 | c17-14, c17-17, c17-98, c17-104 | S2b |
| N3 | member selection through a pointer one past its array, or with the structure overrunning its bound | `(&arr[3])->m` for `struct S arr[3]` as a member followed by other members | 6.5.2.3p4, 6.5.6p8 | no anchor today: S2b first adds the case to c17-14's body and summary row (member selection past a member array's bound), then retires it | S2b |
| N4 | decay of an array designator one past its bounded array, or overrunning its bound | `*(&s.a2[2])`, that is `s.a2[2]` decayed, for a member `int a2[2][3]` followed by enough members that the block has the bytes | 6.5.6p8, 6.5.3.2p4, 6.3.2.1p3 | c17-104 (decay), c17-160 for designated pointers (if #885 has landed) | S2b |
| N5 | a conversion back along the designation is bounded again | `((int *)(void *)&s.a[1])[5]` for `struct { int a[2]; int b[8]; } s`; `(struct S *)(int *)&t.a[1] - 2` for `struct { long pad[4]; struct S a[2]; } t` (both stay inside the block, so today's rule accepts them) | 6.3.2.3p1, p7; 6.5.6p8 | c17-14 (for that pointer) | S2b |
| N6 | a byte read through a member reached through a loaded pointer that points into another object, unsequenced with a store to that object | `(x = 1) + p->c` for `int x`, with `p` a `union u *` read from memory holding `(union u *)&x` (no `union u` there) | 6.5.2.3p4, 6.5p2 | c17-100 | S3 |
| N7 | modifying a `const` member through a designation that keeps it, by a store or a nonempty copy | `*(int *)&u.x = 1`, `__builtin_memcpy((void *)&u.x, &v, sizeof u.x)` for `union { const int x; int y; }` (the table in section 5.2 gives each case) | 6.7.3p6 | c17-6, c17-15 (designated cases); c17-7 not retired *(ruling R3)* | S4 |
| N8 | a non-volatile access to a volatile object whose designation was kept | `int *p = (int *)&u.v; *p` | 6.7.3p6 | the anchor 3d adds for its candidate rule (C17-PROFILE 4.3's "designation lost" case); if 3d adds none, S4 first adds the case to c17-6's body and summary row | S4 |
| N10 | a known representation byte access unsequenced with a bit-field access whose bits that byte holds, one of them a write *(ruling Q9)* | `(s.f = 1) + *(unsigned char *)&s` | 6.5p2, with the reading of `(x = 1) + *(unsigned char *)&x` | c17-29, c17-34 (its dependent form `((unsigned char *)&s)[s.a++ - 1]`), c17-114; #217's interim rule | S3 |
| N11 | the bit-field designator commits an ambiguous base at designation, before the right operand runs; once the upper block dies, every copy of the pointer is a pointer to a dead object | `p->f = g(p)`, with `g`'s `p - 1` choosing the other block, in a designator-first schedule; `g` freeing the upper block and comparing a copy of `p` with null before exiting | TS 6010, 6.5.2.3, 6.5.16p3; 6.5.6p8 for the later subtraction that goes wrong; 6.2.4p2 for the use after the upper block's end | c17-112 | S2c |
| N12 | an access through a stored pointer to a complex part, unsequenced with an access of the whole complex object, one of them a write | `double *p = &__imag__ z; (z = 1.0) + *p`; the real half, and parts of complex array elements | 6.5p2, with the model's reading of 6.2.5p13 (a part is an element of the complex object) | the C-SEMANTICS entry for complex parts under *Unsequenced accesses* (`isPartLv` sees no part through a load); S3 adds the case to it first if it is not named | S3 |
| N13 | an access, of any type and through any pointer derived from it (widened ones included), of a byte of a hypothetical element that the block physically has | `__builtin_memcpy(&c, (void *)p->a, 1)` for `struct S { int n; int a[]; }` in an allocation of `sizeof(struct S) + 1` bytes | 6.7.2.1p18 ("it would be undefined to access it") | no anchor today: S2b first adds the case to C-SEMANTICS's entry for the empty flexible member (beside c17-153), then retires it | S2b |

N9 is not used. It was the commit of an ambiguous decay that asks
bytes, dropped after review round 4 *(ruling R4.A)*: an ambiguous
decay asks 0 bytes (section 3.2).

For N6: the stored pointer keeps `x`'s designation (section 3.6). The
member selection finds no `union u` along it, so it makes a fresh root
that is not declared (section 3.2), and the byte read is `named` in a
block whose declared type has no character scalar there, hence `repr`
(section 5.1, 182:a's test): it conflicts with the store to `x`. Today
the read is a member access and does not conflict.

Each PR that adds rows has one table per row, giving the obligation, the
fixture showing today's defined step and its flip, the mutant that
restores the old premise, and the anchor updates, body and summary row
*(ruling R2)*.

### 4.2 Newly defined, where today is undefined (less defined than C17)

| # | Case | C17 | Today | PR |
|---|---|---|---|---|
| D1 | a byte member, or a byte element of a member array, reached through a pointer with a declared designation, unsequenced with an overlapping wider member | 6.5p2, 6.2.5p20 | *A byte member reached through a pointer*, kept out by `slice.union-addr` | S3 |
| D2 | the syntactic forms `lvRepr` flags conservatively: `*(k ? &g.c : q)` when both arms designate `g.c`, `*(&g.c + (1 - 1))`, and the conversion back to an enclosing union `((union u *)&g.i)->c` | 6.5.15p4, 6.5.6p8, 6.7.2.1p16 | *The classification is syntactic and conservative*, `Slice.checkBackCast` | S3 |
| D3 | distinct members of a union with the same size and offset, both with declared designations | 6.2.5p20, 6.5p2 | *Union members of the same size at the same offset*, `slice.union-unseq` | S3 |
| D5 | a representation byte of one union member, unsequenced with an access of another member, both declared and their paths diverging at the union's member step: `(u.a = 1) + *(unsigned char *)&u.b` for `union { unsigned a, b; } u` | 6.2.5p20, 6.5p2, 6.3.2.3p7, under D3's reading that distinct members are distinct objects. Whether a representation byte of `u.b` is the same scalar object as `u.a` is open, so S3 names the case as a more-defined entry in any case, which is safe under either reading *(ruling R3.2)* | `lvRepr` makes the byte a representation access, which conflicts | S3 |
| D4 | the decay of an empty flexible array member through a pointer: by case (a) when designated, by case (c) when the pointer came from the environment (`SemTestsMultidim.flex_row_decay_stuck`, at the end of an `unknown` block), also through `void *` | 6.7.2.1p18 | c17-153 (#783), #300 | S2b |

### 4.3 What stays as it is

- **More-defined entries kept**, with their scope stated:
  - New entries this design adds take the anchors `c17-1037-2` onward,
    in the order their PRs add them; #1061's entry is `c17-1037-1`.
  - c17-5: a character pointer derived from an element or a member
    ranges over the whole block, including after a round trip through a
    character pointer *(ruling R1)*;
  - c17-14's remainder: pointers converted to another, non-character
    type that is not along their designation (punned pointers, ruling
    Q1) are bounded by the block; and c17-14's and c17-17's subtraction
    and relational comparison between distinct members or rows stay
    block-level for every pointer, designated or not *(ruling Q4)*;
  - c17-98 for trailing arrays that `flexArrays` treats as flexible
    *(ruling Q3)*;
  - c17-104's decay of a whole or widened pointer (case (c)): it asks no
    bytes for an array that is not variably modified, and allows the
    block's end. If #885 has landed first, this is its rule and c17-160
    names it. If not, S2b brings the rule, and the entry, with case (c).
    In that case S2b defines more than D4: any whole or widened
    fixed-array pointer then decays even where the block has fewer bytes
    left than the array, with no flexible-array reading. For example,
    `*(int (*)[4])(void *)(buf + 6)` for `char buf[8]` decays, and its
    accesses are judged as usual;
  - an unresolved ambiguous base's decay asks 0 bytes for a variably
    modified array too, where today it asks the run-time size *(ruling
    R4.A)*. It is named under c17-160 and c17-104 in S2c, and c17-108
    stays named;
  - one past a member or a row of a hypothetical element (`r[0] + 2` for
    the hypothetical row of `int rows[][2]`, where the block has its
    bytes), which coincides with one past the element, is formed. It is
    named in S2b, since 6.7.2.1p18's "one past it" may be read to include
    it (section 2.2);
  - c17-4: conversion from `void *` is not alignment-checked. 6.3.2.3p7
    applies whatever the history, and an `.addr` pointer has no
    `PtrSub`, so the designation does not help. The audit's "`void *`
    round trip loses its type" is fixed for bounds (N5) and designation
    (section 5), not for alignment;
  - c17-7: a zero-length copy's destination is judged by its block
    *(ruling R3; #1040)*;
  - a new entry, in S2b: pointers from static and thread-local
    initialisers have the whole block's bound and no designation
    *(ruling R5; #1041)*;
  - a new entry, in S2b: a flexible member of a structure that is a
    union member ranges to the end of the union's storage, not of the
    structure's size, for designated queries, whose witnesses agree
    through `trailElem` while `famElemIn` is unchanged (sections 2.2 and
    3.8; 6.7.2.1p18 leaves "the object being accessed" open there);
  - the "every leaf" qualifier fallbacks where no declared designation
    exists (section 5.2), and C17-PROFILE section 8's remaining
    whole-object cases.
- **Kept as today, not a change**: ledger 182:a's C1 rule, that a member
  selected through a cast in declared storage is a member access when the
  declared type has a scalar of the accessed type there, stays as the
  test for designations that are not declared (section 5.1, ruling Q5).
  C17 6.5.2.3p4 asks for the actual object; that rule is 182:a's model
  choice, unchanged here.
- **Less defined than today?** Only the rows of 4.1, each a C17
  undefined behaviour. Everything else is equally or more defined: a
  widened or whole pointer is bounded by the block, as today; a member
  selection through a cast is bounded by the widened bound, as today
  (Q5); a byte access is a representation access where it is today or
  less often, except N6's (a member through a loaded pointer into an
  object with no such member, now `repr`), and an access of unknown
  designation is treated as today's `lvRepr` treats it (section 5.1).

## 5. Unsequenced accesses and the attribute checks, by designation

### 5.1 `Touch`

`Touch.repr : Bool` (from `lvRepr`) is replaced by what the access is
of, computed at the access from the pointer's `PtrSub`, the access type
and the block:

```lean
inductive TObj where
  | decl (path : List SubobjectStep)              -- a declared object at `path` of `Block.ty` (block-unit indices)
  | named                                         -- a designated object of the access type, not declared
  | repr (owner : Option (List SubobjectStep))    -- a byte of the representation of a designated object of another type;
                                                  -- `owner`: that object's declared path, when declared
  | agg (path : List SubobjectStep)               -- a byte or bit of a typed access to the declared aggregate at `path`
  | unknown                                       -- no designation covers the access
```

For an access of type `T` and `n` bytes at `off` through `.blk b off s`,
shared by ordinary accesses and the asm items' accesses:
1. `s.des = some d` and `Des.resolve d off T = some R`, `R` a scalar of
   `T`'s type (for a character `T`, only `B` itself is a candidate,
   section 3): `decl path₀` if `Des.Decl blk d path₀` holds of `R`'s path,
   otherwise `named`. For `named` in a declared block whose type has no
   scalar of the accessed type at `off`, the access is `repr none`: ledger
   182:a's declared-type test, now applied only where the designation is
   not declared, with its `SubAt` lemmas (Q5).
2. `T` is a character type, `s.des = some d`, case 1 does not apply, and
   some object on `d`'s path (from `B` up to the root) contains the
   byte: `repr owner`, with `owner` the innermost such object's declared
   path (or `none` if `d` is not declared). This is a byte of the
   representation of a larger or differently typed object (`*(unsigned
   char *)&u.i`; `*(unsigned char *)&u` for `union { unsigned i; unsigned
   char c; } u`, whose owner is `u`; a character read of a `_Bool`),
   including a widened character pointer moved within its root view.
3. A typed aggregate access (an aggregate load or store, `aggTouches` and
   `aggBits`) through a declared designation of an aggregate at `path`:
   every entry is `agg path`. Without a declared designation, `repr none`,
   as today.
4. Otherwise `unknown`: no designation (an environment pointer, a byte
   round trip), a non-unique resolution, or an offset outside the root
   view.

Complex parts: when the object on `d`'s path containing the access is a
complex object of real type `T` (section 3.2 materialises it), and the
access is at its start or its midpoint, the touch is of that complex
object's part (`TouchKind.part`), identified by the complex object. Its
`TObj` is the complex object's: `decl c` when the complex object's
designation is declared, with `c` its path, otherwise `named`. So the
part's declared path is the complex object's path `c`, and the union
exception below applies to it:
- `(u.a = 1.0) + *p` for `union { double _Complex a, b; } u` with
  `double *p = &__imag__ u.b` is defined: `u.a` and `u.b` diverge at
  the union's member step;
- `(u.b = 1.0) + *p` conflicts: the same complex object, its whole and
  its part (N12).

This replaces `isPartLv`'s syntax for `Touch`, also through stored
pointers (`double *p = &__imag__ u.z; *p`) and for array elements
(`&__imag__ a[0]`). S3 pins the same-owner and the different-owner
cases through stored pointers, for both halves.

`Touch.Same` keeps today's clauses, with `x.repr` read as "`x.obj` is
`repr`, `agg` or `unknown`": an access of unknown designation is treated
as `lvRepr` treats a dereference of an unknown pointer today, and the
entries of a typed aggregate access stay representation bytes and bits,
in the same list and order. So `aggSrc` and `AggSrcOverlap` see the
encoding they see today: the inexact-overlap check of 6.5.16.1p3 for
`u.a = u.w.b` compares byte and bit positions only and ignores `TObj`,
unchanged. `memberFp`, which appends a fresh `aggTouches` suffix for the
projected member (`(0, u.a).s`), tags that suffix `agg (p ++ m)`, with
`p` the source aggregate's declared path and `m` the member's path. So
the owner is preserved. In `sink(u.b.x = 1, (0, u.a).s)`, with `a` and
`b` different alternatives, the projection adds no conflict with
`u.b.x`, while `AggSrcOverlap` still compares the old footprint's
positions. S3 tests both properties.

`Touch.Same` gains one exception, which needs a declared path on both sides. The
declared path of a touch is: `p` for `decl p` and `agg p`; the owner `o`
for `repr (some o)`; and for a bit-field touch, its field's path (a
bit-field touch is `decl f`, with `f` the path to the field, below). Two
touches whose declared paths diverge at a union's member step are
different objects (6.2.5p20), whatever their kinds:
- two `decl` touches: D3;
- an `agg` entry or bit and a `decl` touch or bit-field touch: a typed
  read of `u.a` does not conflict with a write to `u.b.x` or to a
  bit-field `u.b.f` of another alternative, and still conflicts with
  `u.a.x`;
- a `repr (some o)` byte and a `decl` touch: `(u.a = 1) + *(unsigned
  char *)&u.b` for `union { unsigned a, b; } u` is defined (D5), while a
  byte whose owner is the union itself or the same member still
  conflicts.

Paths diverging elsewhere designate disjoint bytes, which the existing
clauses already separate.

The representation-versus-bit-field conflict (N10) is new, and is
stated by owner: a `repr (some o)` byte conflicts with a bit-field touch
of field path `f`, one of them a write, when the byte holds one of the
field's bits and `o` is a prefix of `f` (the byte belongs to the field's
containing structure or an enclosing object). If `o` and `f` diverge at a
union's member step, they are distinct members and do not conflict:
`(u.s.f = 1) + (*(unsigned char *)&u.j = 0)` for `union U { unsigned j;
struct { unsigned f:1; } s; } u` stays defined. `repr none` and `unknown`
never meet N10: an environment pointer to `u.c` read unsequenced with a
store to `u.f` stays defined. S3 pins a byte of the enclosing union, of
the field's containing structure, and of a separate alternative.

**Bit-field producers.** Every touch of a bit-field carries the field's
path, from its own producer:
- loads and stores through the designator (`Red.bfMember`), including
  the early, held and deferred stores of the increment and compound forms
  (`Red.bfIncDec` and its relatives);
- the initialisation of a compound literal's fields, explicit and
  implicit (`bfInitFoot`), with paths from the literal's root;
- the synthetic bits of a typed aggregate read or write (`aggBits`,
  `aggBitWrites`), each bit tagged `agg path` of the aggregate, at the
  same bit coordinates (`bfTouchBase`) as today, so a field's touch and an
  aggregate's bits still meet by position, and are separated by the
  union exception only when their paths diverge there.

The other initialisation producers carry paths the same way, with paths
from the literal's root (a compound literal's block is declared):
- a compound literal's ordinary member stores (`litStore`) are `decl`
  touches of the stored scalar, as an ordinary store is;
- the byte-wise producers keep their bytes and today's
  representation-byte matching, and gain an owner:
  - `zeroWrites` and `litZero`, the implicit zero of a scalar, are
    `repr (some c)`, `c` the zeroed scalar's path;
  - `litZeroAgg`, the implicit zero of a nested aggregate, is
    `repr (some a)`, `a` the aggregate's path;
  - `litString`, a string literal initialising an array member (narrow
    and wide alike, both written byte-wise), is `repr (some a)`, `a` the
    array's path.

  Re-evaluate `(struct S){.x = 1}` with `struct S { int x, y; }`, and
  read its `y` through a saved pointer in the other operand of `+`. The
  implicit zero bytes of `y` still match the full-width read of `y`
  (6.7.9p19, p21; 6.5p2), as they do today. A zero write of one union
  alternative and an access of another are separated by the union
  exception through the owner;
- `litZeroAgg`'s missing bit coordinates are pre-existing, #1062.

The early, held and deferred forms of each producer keep its tag.

`Conflict`, `WriteClash`, `BFClash` and their `RedUB` rules all go
through `Touch.Same`, so the identity applies to each alike. Each
producer has a positive and a negative fixture in S3. For compound
literals this includes `lit_bf_full_byte_char_defined`, which tests
`Conflict` on constructed footprints, and a reachable program: an
initialised literal whose saved pointer is used when the literal is
evaluated again, checking the conflict with a byte of the enclosing
object and the absence of one with a separate union alternative.

`lvRepr`, `memberBaseCast`, `ptrCast`, `ptrCastBase`, `elemRepr`,
`elemReprBase`, `arrRepr` and `arrReprBase` are deleted. So are ledger
182:a's C1 trigger and the asm item's `repr := lvRepr e`, and every use
goes with them. Counted by `git grep -w` at this design's base commit
`cd486542526c0b28672ce5c4ae946bbc37c8c9d2`, `lvRepr` alone has 69
matching lines in `VerifiedCCSpec` and 106 in `VerifiedCC` and
`VerifiedCCLogic`. The whole family has 159 and 112. `isMemberLv` stays: it is
about alignment, not designation. `isPartLv` stays for `touchKind`'s
callers outside `Touch` until S3 shows none remain.

### 5.2 Volatility (PR 3d) and writability (PR 3c)

PR 3d judges an aggregate access by the designated object's qualifiers
where the expression still names it (`namedObj`, `ptrObj`, `addrObj`:
#162's syntactic recovery). With the designation lost, it judges over
the typed `Sub` candidates (`VolAggAt`), and it is undefined only when
every candidate is volatile. PR 3c's `WritableAt` asks for a writable
witness of each bit written. With `PtrSub`, the check is per accessed
byte (per bit for a bit-field), and keeps every premise 3c and 3d have
besides the witness choice: the block kind (a string literal's block is
read-only, `StrBlock`, 6.4.5p7; a function block is no object), the
initialisation exemption, the requirement of a nonempty witness set, and
the read and write masks.

**The anchor.** Each access has one anchor object, fixed by its class,
and every byte of the access is judged against it:
- a typed scalar access (not of character type): the object `R` that
  `Des.resolve d off T` gives (downward included, and with the
  corresponding signed or unsigned type, section 3). So `*(int *)&u` for
  `union U { volatile int v; unsigned char b[4]; } u` is anchored at `v`,
  which is volatile, and so is `*(unsigned int *)(void *)&u.v`;
- a bit-field load or store: the field's `Leaf.bitField` witness at its
  path, for the field's bits only;
- a typed aggregate access (an aggregate load or store, `*(struct S
  *)&u.v` included): the aggregate `R` that `Des.resolve` gives. It is
  judged as 3d's designated case judges it: by `R`'s own inherited
  qualifiers, the `q` of its `Sub` witness, as one access of the
  aggregate's type (6.7.3p6). This is a typed `Sub` test, not a per-byte
  `Leaf` test. Its bytes are the type's `sizeof` bytes, so a structure
  copy ignores a flexible tail, as 3d's does. With no declared
  designation, or no unique `R`, 3d's lost-designation test over its
  typed `Sub` candidates is the fallback, unchanged;
- a character access: the innermost object on `d`'s current path (after
  any rebase, section 3.5) containing its byte;
- a builtin copy or fill: `B`, the object `d` currently designates at the
  pointer's offset, without climbing. So `__builtin_memcpy((union U
  *)&u.c, &v, sizeof u)` is anchored at `u`, `__builtin_memcpy((void
  *)&u.c, …)` at `c`, and for `__builtin_memcpy(dst, (const void
  *)&u.s.x, sizeof u.s)` the anchor is `x`: the bytes of `s.y` lie
  outside it.

Then, in this order:

1. **Bytes inside the anchor.** If `d` is declared, and the anchor
   contains the byte: if it is a scalar, the byte
   is judged exactly by its inherited qualifiers (the `q` of its `Sub`
   witness in `Block.ty`): `const` for a write, `volatile` for the access
   kind. If it is an aggregate and the access is byte-wise (a character
   access or a builtin copy), the byte is judged per byte by the `Leaf`
   witnesses under that object only (3c's witnesses and 3d's per-byte
   candidates restricted to that object), so a union's other
   alternatives outside the designated member never supply a witness.
   The bytes of a flexible tail are judged by their own leaves
   (`famElem`, `trailElem`). A typed aggregate access is judged by the
   anchor's `Sub` test above, not per byte. A one-byte write through
   `(unsigned char *)&u.x` for `union { const int x; int y; } u` is
   therefore undefined (N7), though the touch is `repr`.
2. **Every other byte**, including the bytes of a copy that extend past
   the anchor into an adjacent member, and every byte of an
   access without a declared designation: 3c's `WritableAt` and 3d's
   `VolatileAt` and `VolAggAt` stay as they are, the fallback.

**Where case 1 applies.** Case 1 needs the designation, so it applies to
ordinary accesses and to the builtin copies the semantics executes
itself, which today is `Red.memcpy` (`__builtin_memcpy`) alone; a later
intrinsic rule for `memmove` or `memset` would apply case 1 the same way
when it is added, with its own overlap and zero-count rules, and is not
part of this design. A call to an external
library function goes through the environment, which sees only erased
values (section 3.6): its writes are judged as today, by the contract's
view and the byte rules, and c17-6 stays named for that route. For the
volatile rows, the non-volatile lvalues are the copy's own character
accesses (7.24.1p3: each character is accessed as an `unsigned char`).

Case 1 is bounded in both directions. It restricts 3c's witnesses and
3d's candidates to the anchor, which is one of them, so it is
never more defined than they are. It is never less defined than C17: it
applies only to declared designations, so the object is one *defined*
with its type (6.7.3p6 speaks of objects defined with a qualified type;
untyped and `malloc`ed storage keeps the fallback), and each case it
refuses is undefined by the clause below. Every refusal it adds over 3c
and 3d is in N7 or N8.

| Refused by case 1 | Example | C17 |
|---|---|---|
| a store (assignment, `++`, `--`, compound assignment, bit-field store) whose written bits lie in a declared scalar whose inherited qualifiers include `const` | `*(int *)&u.x = 1` for `union { const int x; int y; } u` | 6.7.3p6, first sentence: modifying an object defined with a const-qualified type through a non-const lvalue; a member of a `const` object is part of that object (6.5.2.3p3 gives the member the qualification) |
| a character store into a byte of such a scalar | `*(unsigned char *)&u.x = 0` | 6.7.3p6, first sentence (the `unsigned char` lvalue is not const-qualified; 6.5p7 permits the access type, not the modification) |
| a nonempty copy by `__builtin_memcpy` writing a byte of such a scalar | `__builtin_memcpy((void *)&u.x, &v, sizeof u.x)` | 6.7.3p6, first sentence, through the copy's character accesses (7.24.2.1p2; 7.24.1p3); 7.1.4p1 |
| a write to a byte under a declared designated aggregate, where every leaf of that aggregate holding the written bit is `const` | `__builtin_memcpy((void *)&s.in, src, n)` for a member `const struct { int a, b; } in` | 6.7.3p6, first sentence: every object the byte belongs to within the designated aggregate is defined const, so the write modifies one |
| a typed aggregate load or store through a non-volatile lvalue of a declared designated aggregate whose inherited qualifiers include `volatile` | `out = *(struct S *)&u.v` for a member `volatile struct S v` | 6.7.3p6, second sentence; the same decision as 3d's designated case, now also through a stored or converted pointer |
| an access through a non-volatile lvalue (a load, a store, a character access, a builtin copy's character accesses) to a byte of a declared scalar whose inherited qualifiers include `volatile` | `int *p = (int *)&u.v; *p` | 6.7.3p6, second sentence: referring to an object defined with a volatile-qualified type through a non-volatile lvalue |
| such an access to a byte under a declared designated aggregate, where every leaf of that aggregate holding it is volatile (3d's `VolAggAt`, restricted to the aggregate) | a non-volatile `__builtin_memcpy` out of `(void *)&s.regs`, a member `volatile struct { int a, b; } regs` | 6.7.3p6, second sentence |

Case 1 refuses nothing else: reads of `const` objects, volatile lvalues
referring to non-volatile objects, a zero-length copy (c17-7, ruling R3),
external library calls, and the bytes outside the anchor (case
2) are judged as today.

`VolTouch`, `VolTouchAgg`, `BFTouch` and the store's `WritableAt` read the
designation instead of `namedObj`. The other consumers of the recovered
object (`addrObj`) are listed one by one. Each reads the designation of
the evaluated pointer in its place, and keeps 3d's fallback where there
is no declared designation. 3d replaces `Block.volatile` in each of them,
and S4 then replaces only the recovery:

| Consumer | Input today | With `PtrSub` | Positive and failure fixtures |
|---|---|---|---|
| the overflow builtins' result store (`__builtin_add_overflow` and its relatives, `ovfTarget`) | `addrObj` of the third argument | a typed scalar store through the third argument's pointer, anchored as an ordinary store | `(int *)&u.i` stores to `u.i`, defined; `__builtin_add_overflow(1, 2, (int *)&u.v)` with `volatile int v` stays undefined (`SemTestsVolatile`'s overflow regression) |
| `va_start`, `va_arg`, `va_copy`, `va_end` (`Red.vaStart` and the others) | `addrObj` of the `va_list` argument expression | the `va_list` object designated by the argument's pointer, judged as a typed access of `va_list` | `ap` for `va_list ap`, defined; `volatile va_list ap` stays undefined through the non-volatile accesses |
| the builtin copy's volatility route (`RedUB.volCopy`) | `addrObj` of the copy's operand | the copy's anchor (above) | the fixtures of the table above |
| asm output write-back (`Step.lean`'s asm rule) | `VolTouch` with the output operand's lvalue expression, recovered by `namedObj` | a typed store through the operand's evaluated pointer, anchored as an ordinary store | a non-volatile output into a volatile member through a cast stays undefined; a plain output stays defined |

External library calls keep today's checks *(ruling R2.2)*. The syntactic recovery (`namedObj`,
`ptrObj`, `parentObj`, `firstMemberObj`, `subscriptObj`, `addrObj` and
their helpers, about 600 trusted lines) is deleted. S4's obligation for
the deletion: for every form the recovery recognises (each arm of
`namedObj` and its helpers), a fixture shows that the designation gives
the same object or a narrower one, so every refusal of 3d's recovery is
kept; S4 lists them in a table. So `PtrSub` replaces candidate-guessing
wherever the designation is declared: named objects and everything
reached from them by member selection, subscripts, decays, conversions
(which keep or rebase the designation), and whole-pointer copies
through memory. It cannot replace it for pointers from integers, bytes,
the environment, static initialisers or untyped storage.

The zero-length copy (c17-7, `ZeroDst`) is unchanged *(ruling R3)*; a
designation-aware `ZeroDst` is #1040. C17-PROFILE section 8's remaining
whole-object cases stay open and named: a byte copy over a whole union
whose writable witnesses come from an alternative other than the one
last stored, and a structure's copy over a `const` flexible element.

This is why the work waits for 3d. 3d rewrites the same `VolTouch` users
and allocation premises; doing 52 first would repair them twice.

## 6. Optimiser payoff, and what the IR needs

What the semantics licenses, once S2b's bounds hold in C and in the IR:
- **Field-sensitive alias analysis.** An access through `p` touches only
  `bound p.sub`. Two accesses through pointers with disjoint bounds in
  one block, or into different blocks, do not alias. So `s.a[i]` does not
  alias `s.b` (N1, N2): an out-of-bounds index is a `wrong` source run,
  which the pass may assume away.
- **SROA.** A slot may be split into one slot per part only when:
  - the parts are a disjoint partition of its bytes in every alternative:
    a union, and any aggregate with overlapping alternatives, stays one
    region;
  - every pointer into the slot is narrowed to one part and never
    widened (never converted to a character, `void *`, integer or other
    type, never stored where the environment can read it, never passed to
    the environment);
  - no relational comparison, subtraction or equality comparison between
    pointers into different parts is reachable, since each is defined
    within one block (`&s.a < &s.b`, 6.5.8p5; `&s.a[0] + 2 ==
    &s.b[0]` for `int a[2], b[2]`, true when `s.b` follows `s.a`,
    6.5.9p6; and Q4's block-level cases), unless the pass proves the
    split preserves each result.
  The pass relates `(slot, part)` to the new slots; the bounds guarantee
  that no access crosses a part.
- **DSE and LICM across member stores** use the same disjointness.
- **SROA, other allocations.** The pass also preserves every placement
  observation involving a split pointer and a pointer outside the slot:
  `&other + 1 == &s.b` is false while `s.b` is interior to `s`, but could
  be true once `s.b` is a slot of its own placed after `other` (6.5.9p6).
  It either excludes such comparisons or proves their results unchanged.
- **`__builtin_object_size(p, type)` and
  `__builtin_dynamic_object_size`.** `Red.objectSize` today gives only
  GCC's unknown answer (`(size_t)-1` for types 0 and 1, 0 for types 2 and
  3). S5 changes only type 0, under these rulings:
  - *(ruling R6)* the operand is not evaluated. Facts come only from an
    evaluation-free address chain rooted at a named object or a compound
    literal: `&x`, `x` decayed, `&x.m`, `&x.a[k]` and `x.a + k` with `k`
    an integer constant expression, and conversions of these. The chain is
    eligible only if its layout is known statically: the root's type is
    complete and not variably modified (a VLA, `int a[n]`, gets the
    unknown answer from both forms), and the chain's offset `off`, computed
    with signed arithmetic, lies in `[0, size]` of the root (`&a[0] - 1`
    gets the unknown answer; the one-past offset `size` gives 0). An
    operand naming an incomplete object (`&s` for `extern struct S s`
    with `struct S` incomplete) stays refused by the intake as today, so
    S5 adds no linking work. The answer is computed from the layout, not
    from a run-time value. Every other operand, for both forms, gets the
    unknown answer;
  - *(rulings R4, R4.B)* a precise answer is given only where an abort
    on it implies C17 undefined behaviour. That is decided by the
    builtin's syntactic context, since a checking function receives the
    size as an ordinary integer after the ABI boundary and cannot tell
    where it came from:
    - **Eligible context.** The `__builtin_object_size(d', 0)` (or
      `__builtin_dynamic_object_size(d', 0)`) is the size argument of a
      call to one of the destination-relative checking builtins below.
      `d'` is the same evaluation-free chain, token for token, as the
      call's destination `d`. This is the form glibc's wrappers expand
      to, `__builtin___memcpy_chk(d, s, n, __glibc_objsize0(d))`, with
      the macro argument `d` written twice. There the answer is exactly
      `R`, the bytes from `off` to the end of the root object, as GCC's
      *Object Size Checking* gives it when the chain identifies one
      object. The unknown answer stays allowed too, and no other value
      is (ruling R3.3).
    - **Every other context** gets the unknown answer. This covers the
      formatted family (`__sprintf_chk`, `__snprintf_chk`,
      `__vsprintf_chk`, `__vsnprintf_chk`), a size argument whose chain
      differs from the destination's, and any use as a value (printed,
      compared, branched on). So no program can observe `R` except
      through the abort it implies, and the direct and the wrapper
      spellings of a formatted call, which `Contract.chk` cannot tell
      apart, never receive a precise size.

    Types 1 to 3 keep the unknown answer in every context. Types 1 and
    3 bound the closest subobject (1 the maximum, 3 the minimum
    estimate), and a character view reaches the whole object (c17-5), so
    an abort on them does not imply undefined behaviour. Type 2 can make
    an argument check abort on a defined call (its unknown answer 0 is
    #1049). glibc's wrappers at `_FORTIFY_SOURCE=2` use type 0
    (`__glibc_objsize0`) for `memcpy`, `memmove`, `memset` and their
    relatives, and type 1 (`__glibc_objsize`) for the `strcpy` family.
    At `_FORTIFY_SOURCE=3`, `<sys/cdefs.h>` spells the same modes with
    `__builtin_dynamic_object_size`. The guarantee covers both
    spellings: the dynamic form in an eligible context gives the same
    answer as the static one, and only for type 0.
  - **The destination-relative checking builtins and their contracts.**
    Each contract in `Builtins.lean` (`ChkSpec`) is tightened to glibc
    2.34's exact abort condition, the glibc of TRUST.md's environment.
    Each condition below is read from the cited function in glibc's
    `debug/` directory, with `v` the size argument. S5 also checks the
    x86-64 multiarch entry points against the same condition. Each
    condition implies that the write the C17 function performs leaves
    `[d, d + v)`. When `v = R`, that write leaves the object, which
    7.1.4p1 and 7.24.1p1 make undefined.

    | Builtin | glibc 2.34 function | Aborts exactly when | The C17 write |
    |---|---|---|---|
    | `__builtin___memcpy_chk` | `__memcpy_chk`, debug/memcpy_chk.c | `v < n` | `n` bytes from `d` (7.24.2.1p2) |
    | `__builtin___memmove_chk` | `__memmove_chk`, debug/memmove_chk.c | `v < n` | `n` bytes (7.24.2.2p2) |
    | `__builtin___mempcpy_chk` | `__mempcpy_chk`, debug/mempcpy_chk.c | `v < n` | `n` bytes (GNU, as `memcpy`) |
    | `__builtin___memset_chk` | `__memset_chk`, debug/memset_chk.c | `v < n` | `n` bytes (7.24.6.1p2) |
    | `__builtin___strcpy_chk` | `__strcpy_chk`, debug/strcpy_chk.c | `strlen(s) >= v` | `strlen(s) + 1` bytes (7.24.2.3p2) |
    | `__builtin___stpcpy_chk` | `__stpcpy_chk`, debug/stpcpy_chk.c | `strlen(s) >= v` | `strlen(s) + 1` bytes (POSIX) |
    | `__builtin___strncpy_chk` | `__strncpy_chk`, debug/strncpy_chk.c | `v < n` | `n` bytes, padded (7.24.2.4p2, p3) |
    | `__builtin___stpncpy_chk` | `__stpncpy_chk`, debug/stpncpy_chk.c | `v < n` | `n` bytes, padded (POSIX) |
    | `__builtin___strcat_chk` | `__strcat_chk`, debug/strcat_chk.c | `strlen(d) + strlen(s) + 1 > v` | from `d`'s terminator, `strlen(s) + 1` bytes (7.24.3.1p2) |
    | `__builtin___strncat_chk` | `__strncat_chk`, debug/strncat_chk.c | `strlen(d) + min(n, strlen(s)) + 1 > v` | from `d`'s terminator, `min(n, strlen(s))` bytes and a terminator (7.24.3.2p2) |

    Today's `ChkSpec.MayFire` lets a content check abort without an
    overflow (`__strcpy_chk(d, "a", 8)`). The tightened contract replaces
    it: the call aborts if and only if the condition holds, and
    otherwise behaves as the base contract. So the success case and the
    abort case are complementary, and no separate write-range witness
    is needed.

    `__strcat_chk` and `__strncat_chk` check while they copy. On abort
    they have already written the bytes up to `d + v`, and the contract
    allows exactly that prefix before the abort. The condition already
    makes the C17 call undefined, so the prefix adds no new behaviour.
    For `strcat(d, "x")` with `char d[8] = "abcdefg"`, the condition
    is `7 + 1 + 1 > 8`: the call writes bytes 7 and 8, which leaves the
    object, though it writes only two.

    S5 adds one boundary test per builtin, comparing our contract with
    the real glibc abort:
    - the largest defined call does not abort (for example
      `__memcpy_chk(d, s, 8, 8)`, or `__strcat_chk` with
      `strlen(d) + strlen(s) + 1 == v`);
    - the same call one byte longer aborts.

    Each test is a C program run against TRUST.md's glibc, paired with
    the same call evaluated by the contract, and S5 reports both
    results. This tightens TRUST's environment assumption for these
    functions, and S5's TRUST.md diff says so.

    A direct call with a size of the program's own choosing
    (`__strcpy_chk(large, "abcd", 2)`) is a call to a GNU function, not
    to the C17 one, and gets the abort the table gives *(ruling R3.3)*.
    The contracts of the formatted family are not changed by S5: they
    never receive a precise size. Their fortify-only aborts (`maxlen >
    v`, the extra checks of flag > 0) remain the later Profile decision
    of section 11.
  - **Delivery.** S5 includes the intake (`slice.builtin` admits both
    forms on every operand it does not refuse for another reason: an
    eligible chain in an eligible context gets the type-0 fact, every other
    operand the unknown answer, unevaluated) and the lowering: the answer is a constant of the
    lowering, computed by the same function from the same chain, so the
    IR and the flat code emit one of the permitted answers. S5 pins both
    forms in four cases:
    - an eligible chain in an eligible context;
    - the same chain used as a value, which gets the unknown answer;
    - the same chain as the size of `__snprintf_chk`, which also gets
      the unknown answer;
    - an operand that must stay unevaluated, which gets the unknown
      answer.

What the IR needs (section 7 gives the proofs):
1. The pointer-producing instructions compute `PtrSub` with the shared
   functions:
   - `ptrAdd`'s `whole : Option Nat` becomes `nar : Narrow` (member,
     bit-field designator, decay or complex part, with the static data
     `PtrSub.member` and `PtrSub.decay` take);
   - a pointer-conversion instruction `ptrConv x p (cv : ConvSub)`
     replaces the plain copy a conversion lowers to today;
   - roots: `.sym` and `.slot` stay pure `Expr.eval` cases with no
     memory, evaluating to `PtrSub.whole`. A root needs the block's size
     (an incomplete extern array's size is its block's) and the accessing
     unit's declared type, so S2a adds a memory-aware instruction `root x
     a ty`, which reads the block of the address `a` and builds
     `PtrSub.root` with the static type `ty` the lowering supplies (the
     accessing unit's declaration, as C's `Red.globalVar` uses it, not the
     defining unit's `Block.ty`). The lowering emits `root` wherever C
     makes a root, and uses a bare `.sym` or `.slot` operand only where
     C's pointer is whole (a function designator). A dynamic (VLA) slot's
     root is built by its allocation instruction from its length operand,
     with the snapshot type C's `vlaTy` builds.

     `root`'s block-side premise, that the address's block exists, is
     guaranteed without a new check:
     - for `.sym`, by the symbol invariant: every linked global has its
       block;
     - for a fixed `.slot`, by the frame invariant: the slot is
       allocated at entry;
     - for a dynamic slot, by its allocation instruction, which builds
       the root itself from the allocation-time length operand. A later
       `root` of a dynamic slot reads the snapshot the allocation
       recorded, not the current operand.

     S2a pins the incomplete extern root at C, IR and flat level: an
     array declared `extern int a[];` in the accessing unit and completed
     in another unit.

   `Func.tables` (3b) supplies the tables, and the program supplies the
   unit correspondence of section 3.2 and each unit's `flexArrays`.
2. The IR's block semantics uses the same `Mem.PtrAdd` and `Mem.Resolve`
   as C, so S2b's bounds hold in the IR from S2b on. S2b repairs the IR's
   proofs in the same PR. There is no separate IR enforcement PR.
3. A pointer-fact analysis over temporaries (an abstract `PtrSub` per
   temporary) and the passes that use it are milestone-8 pass PRs
   (docs/design/OPT.md section 3), outside this task.
4. The flat side (`Cfg/Flat.lean`, `Mx`): `nar` erases its metadata and
   keeps its address computation: a member selection adds the member's
   offset; a decay, a bit-field designator and a complex part's real
   half add 0, the imaginary half its offset. `ptrConv` is a move. `root
   x a ty` is a move of the symbol's or the slot's address, the flat
   side's `.sym` or `.slot` value, which has no `Block` record.

## 7. The lowering, the bridge, and the compiler's proofs

**Lowering (C → `Lc` → `Cfg`).** The IR reproduces every `PtrSub` C
computes, so `MemEq` stays an equality *(ruling Q6)*. The obligation is
a per-instruction simulation: for each lowered root, member selection,
bit-field designator, decay, complex part and conversion, from states
related by `MemEq` with equal operand values,
- C's step and the IR instruction's step give equal results, location and
  `PtrSub`, and equal memory updates (the commit at a decay, at a
  bit-field designator and at a member selection, so `ambChoice` agrees);
- when one of C's premises fails, C's `RedUB` rule applies at that point
  and the IR's step is `Undef` there (or absent, with C `wrong`), so the
  backward simulation's `SilentBad` branch applies. Where an old premise
  failed before, the same branch applies as today. The C semantics'
  progress invariant (`SInvAt`) gets the new `RedUB` rules so that C is
  never stuck there;
- a fixture continues after a commit with an alias of the committed
  pointer, and checks that C and the IR agree on its later uses.

The pointer obligations are not enough once S3 and S4 judge accesses by
designation. Equal pointers and `MemEq` do not make the IR's range-based
decisions (`NoVolHit`, the copy rule's checks) equal C's. So S4 adds
per-access obligations for the bounds and attribute checks, for each
affected load, store, copy, and eventful (volatile, asm) path: the IR
access rule computes the anchor of section 5.2 with the same functions
from the same pointer, and takes the same decision as C's rule,
accepting or refusing. The unsequenced-access checks (`Conflict`,
`WriteClash`, `BFClash`) need footprints, which the IR does not have, so
they are not reproduced: as today, the simulation covers only source
runs that do not go `wrong` by them, and a source run that does is
matched by the `SilentBad` branch. S3 changes which source runs those
are and adds no IR obligation.
Where the pointer alone does not determine the decision, the instruction
carries what C's rule reads: the access class (an intrinsic byte copy or
a typed aggregate assignment, which the IR's one `copy` instruction
serves today), the access type, and the bit-field mask. A stale IR
refusal would be an IR `Undef` branch C cannot match where C accepts the
designated access, so the IR rule must not refuse more than C's.

**The bridge (`Cfg` blocks → flat).** `sub` is erased in the target:
- `PtrTgt ta m (.blk b off s) t` does not mention `s`, and `ByteRel
  (.frag p j)` goes through `PtrTgt`, so `MemInv` is unchanged in
  substance: pattern edits, and `MemInv.cons` relating the recorded
  constraints' `Loc` fields instead of `Ptr`s. The permission and
  alignment proofs of the bridge's load and store cases are kept as they
  are, since the flat side checks what it checks today;
- **simulation obligation**, by instruction: a member selection's flat
  step adds the member's offset, and its block step adds the same offset
  to `Ptr.loc`, so `PtrTgt` relates the results; a decay, a conversion,
  a bit-field designator and a complex part's real half keep the address
  on both sides; the imaginary half adds its offset on both. `root`
  moves the address on both sides: its block result's `Ptr.loc` is the
  `.sym` or `.slot` location that `PtrTgt` already relates to the flat
  address, and its block-side premise holds by the invariants of section
  6. For every
  block rule with a `PtrSub` premise (bounds), failure is `wrong` on the
  block side (the IR's `Undef` cases), never stuck;
- the event and ABI representation still projects locations: pointer
  equality, `ptrToInt`, `ToAbi` and the environment's view read only
  `Ptr.loc` (section 3.6), and `__builtin_object_size` is a constant of
  the lowering (section 6). Behaviour itself changes in both directions:
  a source run newly goes `wrong` (section 4.1) or an ambiguity commits
  earlier (N11), and a run that goes `wrong` today becomes defined
  (D1-D5, section 4.2). S2b's case (c) and the more-defined entries of
  section 4.3 also define runs. S0, S1 and S2a promise unchanged behaviour; S2b,
  S2c, S3 and S4 change it only by their rows.

`Correctness.lean`'s text is unchanged (section 2.2). `Refines`,
`RefinesAt` and the TRUST premises are not touched.

## 8. The migration

`Ptr.blk` has about 3,400 uses outside the spike today (`\.blk\b` in
`.lean` files):

| Area | Uses |
|---|---|
| VerifiedCC/C (tests) | 2,469 |
| TrackerTheorems | 220 |
| VerifiedCC/IR | 215 |
| VerifiedCCLogic | 148 |
| VerifiedCC/Proof | 107 |
| VerifiedCCSpec/C | 99 |
| tests | 85 |
| VerifiedCC/Bridge | 20 |
| VerifiedCC/Target | 4 |
| Correctness.lean | 1 |
| VerifiedCC/Spike, VerifiedCCSpec/Spike | 429, untouched (the spike keeps its own `Ptr`) |

**No default argument.** `| blk (b off) (sub : PtrSub := .whole)` would
let terms like `.blk b 0` elaborate unchanged. But in a proposition, `p ≠
.blk b o` would then silently mean `p ≠ .blk b o .whole` (checked on the
pinned toolchain: the default is filled in, and the display hides it).
That would weaken every trusted premise of the form `∀ b o₁ o₂, ¬ (p =
.blk b o₁ ∧ q = .blk b o₂)`, the pair guard of `PtrEq.known`,
`PtrEq.unknownNe` and `PtrEq.unknownMay`, which exclude two pointers into
one block, without an error: with the default, the guard would exclude
only pairs of whole pointers. So the field has no
default, and every site is touched once, mechanically. A site that
forgot the argument is then a type error wherever a `Ptr` is expected.
Lean still accepts `Ptr.blk b off` as a partial application where a
function `PtrSub → Ptr` is expected, so the mechanical audit also lists
every use of the constructor as a function.

**The subsingleton stage.** PR S1 adds the field while `PtrSub` has no
fields (`structure PtrSub` with `PtrSub.whole := ⟨⟩`), so the change
cannot alter any behaviour:
- terms become `.blk b off .whole`;
- patterns become `.blk b off _`;
- trusted propositions quantify over the sub (`∀ b o s, p ≠ .blk b o s`),
  and never pin `.whole` unless the rule builds a pointer.

PR S2a then adds `PtrSub`'s fields. The arity no longer changes, so Lean
reports nothing: an existing equality of pointers silently becomes
stronger, and an existing pattern `_` silently accepts every `PtrSub`.
That is covered by S1's quantified forms and by explicit checks in S2a,
not by the elaborator: every trusted use of `=` and of `DecidableEq` on
`Ptr`, and on the types containing it (`AByte`, `Val`, lists of
fragments and values, `PlaceCon`), is listed and either moved to
`Ptr.loc` (or `Val.erase`) or justified. S2a adds a fixture whose two
pointers have one location and different designations, pinning
`PtrEq`, the recorded placement constraint and `wholePtr`, one with
mixed fragments, and one ordinary whole-pointer reload that keeps its
`PtrSub`.

### 8.1 PR sequence

All of these come after 3d has merged (section 10.1). Each trusted diff
goes to the coordinator as a comment-stripped token diff before pushing.
Each PR that adds new undefined behaviour runs the corpus gate of section
10.3 for its rows before it merges.

| PR | Content | Trusted | Untrusted | Size |
|---|---|---|---|---|
| S0 | `C/Ptr.lean`: `Ptr`, `AByte`, `BlockId`, `PlaceCon` copied from the spike and used by C; spike untouched; TRUST.md | ~180 added, ~20 changed | ~50 qualification edits | S |
| S1 | `Loc`; `PlaceCon` over `Loc`; `PtrSub` as a subsingleton; `Ptr.blk b off sub`; every site, mechanically | ~150 | ~3,300 mechanical | M (mechanical) |
| S2a | `Bound`, `Des`, `hyp`, the `.amb` `PtrSub`, `C/PtrSub.lean`'s constructors with `PCtx`, `Des.resolve` and `Linked.stepMap`; roots (the IR's `root`), narrowing, conversions, `wholePtr` by location, `envView` and `Val.erase` at every contract and asm boundary; `Red.bfMember`, which keeps the existing checks and adds no commit; no check reads `PtrSub` yet, so definedness does not change; IR annotations and the lowering's per-instruction lemmas; the same-location fixture | ~400 | ~2,000 (lowering, IR, bridge patterns) | L |
| S2b | the bounds: `PtrAdd`, `Resolve`, member, decay cases (a)-(c), with their `RedUB` rules (N1-N5, N13, D4); `flexArrays` and `Sub.trailElem`; the static-initialiser, union-extent and hypothetical-element entries; IR proofs; per-row tables, retirements, fixtures and mutants | ~150 | ~800 (C progress, IR, fixtures) | M |
| S2c | the commits: `Red.arrayDecay`'s `ZeroPick` commit (no row: it makes no execution `wrong`) and `Red.bfMember` (N11), with N11's table and the ambiguous-decay entry under c17-160 | ~30 | ~200 | S |
| S3 | `TObj`, `Touch.Same` by designation, the path-carrying producers, the bit-field conflict (N6, N10, N12, D1-D3, D5); `lvRepr` and its family deleted, 182:a's C1 trigger subsumed; no IR obligation (section 7) | ~120 added, ~200 deleted | ~500 | M |
| S4 | the qualifier checks by designation (N7, N8); the `namedObj` family deleted, with its table of preserved refusals; the IR's per-access obligations for the qualifier checks | ~100 added, ~600 deleted | ~800 | M-L |
| S5 | `__builtin_object_size` and `__builtin_dynamic_object_size` type-0 answers (R4, R6); the checking contracts tightened; intake and lowering | ~120 | ~400 | M |
| S6 | intake: lift `slice.union-addr`, `slice.union-unseq`, `checkBackCast` and C2's member-chain `slice.pun`, and admit flexible-array structures (`Slice.compShallowOk`), each only for the forms below | Slice only | tests | M, several PRs |

**S6's scope.** The intake is static. An access of unknown designation
still executes in the semantics, but `Touch.Same` treats it
conservatively, as `lvRepr` does today (section 5.1), so a program the
intake admitted could still meet a conflict the old guard was there to
keep out. So each lift applies only to accesses whose pointer the
semantics is sure to designate declared:
pointers formed in the same function from a named object or a compound
literal by `&`, `*`, member selection, subscripts, decay, qualifier-only
conversions and the conversions of section 3.5 that resolve to an
ancestor, without passing through memory, a call, an integer, the
environment or a static initialiser (R5). A pointer loaded from memory
keeps its designation in the semantics, but the intake cannot see where
it came from, so those forms stay refused. Two `named` touches (for
instance `(p->a = 1) + p->b` for a union in `malloc`ed storage) stay
refused by `slice.union-unseq`. S6 states the accepted forms' invariant
as a lemma: an access the intake admits has a declared designation in
every execution, and it is the path the syntax names, also after
arithmetic within an array (`((union U *)&a[0].x + 1)->y` designates
`a[1].y`, section 3.5). Each lift has an intake test that is accepted
and one that stays refused.

Admitting flexible-array structures takes more than removing
`compShallowOk`'s guard. `s.data[0]`, with `data` declared `int[]`,
still meets `Slice.checkConv .arrayDecay`, whose array branch requires
a fixed length. S6 adds the admission of an incomplete member array's
decay there. It lowers to case (a), which asks 0 bytes, with its lowering
lemma and the intake proof updated. It comes with an accepted `s.data`
decay test that passes the full intake, and an accepted `p->data[i]`
for `p` from `malloc`. Compound literals of a type with a flexible
member stay refused, by their independent `slice.expr` and
`Red.litStartAgg` guards. They are not part of S6.

S2a is split from S2b and S2c so that the representation, with all of
its proof repair, lands with no change in definedness. The new undefined
behaviour lands in small trusted PRs grouped as ruled *(ruling R2)*: S2b
(N1-N5, N13), S2c (N11), S3 (N6, N10, N12), S4 (N7, N8), one table per row.
C17-PROFILE section 9's wording is amended in this PR to allow such
grouping.

## 9. The items this replaces

| Item | Lands in | How |
|---|---|---|
| subobject-ptr-bounds (#192) | S2b | N1, N2: bounds by the array (sections 3.3, 3.4); c17-14, c17-17 and c17-98 partly retired |
| fam-ptr-decay (#157, #300) | S2b | the decay resolves the member by designation (case (a)), and a whole pointer asks no bytes (case (c)); D4 |
| fam-decay (#173, #300) | S2b | the member's decay asks nothing beyond the designation; `decayExtent`'s `.member` case goes (or #885's rule, if it has landed, is kept for case (c)) |
| char-member-followups (#192) | S3, S6 | the enclosing-union back-cast (section 3.5, D2); members through loaded pointers (N6, c17-100); the repr tests for VolRMW's pointer variants, rewritten against `TObj`; the compound and postfix whole-expression traces, as S3's fixtures |
| designator-commit (#154) | S2a, S2c | `Red.bfMember` is added in S2a; S2c makes it commit an ambiguous base as `Red.member` does (`Mem.commitAdd` by the structure's size; N11, c17-112), with both operand orders pinned |
| arraydecay-commit (#181) | S2c | `Red.arrayDecay` asks 0 bytes of an unresolved ambiguous base and commits it by `ZeroPick` only when exactly one candidate is valid; with two valid candidates nothing is committed, and c17-108 stays named *(ruling R4.A)* |
| #217's bit-field/character interim rule | S3 | N10 |
| #220's flexible-array layout requirement | not changed | the same-layout requirement of `CompMatch` is about cross-unit compatibility, not provenance; `Des.Decl`'s translation needs only the member correspondence |
| ledger 182:a's C1 and C2 | S3, S6 | C1's syntactic trigger goes; its declared-type test remains only for non-declared designations (section 5.1); C2's `slice.pun` lifting is widened to the forms of S6's scope |

## 10. Dependencies and risks

### 10.1 Dependencies

S0 onward waits for 3d to merge:
- 3d replaces `Block.volatile` in `VolTouch`, `BFTouch`, the asm
  write-back, the `va_list` accesses and the allocation premises, and
  adds `VolAggAt`. S4 rewrites the same users by designation.
- S1 touches every pointer pattern in the memory proofs that 3d is
  repairing.

3c (#1008) must have merged too: S4 reads `WritableAt`.

C17-PROFILE's PR 4 (the `AByte` redesign) waits for S0, the separation
from the spike, and also for the rest of PR 3 (3e included) and for
#267's choice record and its threading (C17-PROFILE section 9). S0 and S1
land right after 3d; S2 then runs in parallel with PR 4 once PR 4's
other prerequisites hold *(ruling Q8)*.

### 10.2 Other in-flight work and follow-ups

- **#885** (`decayExtent` gives 0 for non-run-time arrays; c17-160).
  Either order works. If #885 lands first, S2b's case (c) is its rule,
  and N4 retires c17-160 for designated pointers only. If S2b lands
  first, S2b brings that rule for case (c), and the c17-160 entry with
  it, and #885 then has nothing left for non-run-time arrays.
- **Ledger 182:a's C1 and C2** (the void-ptr agent) land first. S3
  replaces C1's trigger and keeps its test (section 5.1).
- **#455** is subsumed by S3 and S6.
- **#1040**: the designation-aware `ZeroDst` (c17-7 stays named until
  then; ruling R3).
- **#1041**: designating static and thread-local initialisers (ruling
  R5).
- **#1061**: forming addresses inside a hypothetical element past the
  block's end (ruling R4.C), pre-existing and blocking.
- **#1062**: `litZeroAgg`'s missing bit coordinates, pre-existing.

### 10.3 Risks

- **Real programs that rely on struct-hack trailing arrays, cross-row
  indexing, or cross-row and cross-member comparison.** Three cases:
  - trailing arrays: Q3's default (`flexArrays = 0`) keeps every
    trailing array flexible-like;
  - cross-row and cross-member subtraction and relational comparison:
    Q4 keeps them block-level;
  - cross-row indexing: N1 and N2 make `a[0][3]` for `int a[2][3]`
    undefined, as J.2's own example says. No ruling keeps it defined.

  **The Phase 2 gate estimate (2026-12-21).** Every tracker program
  was built and run with gcc 11.5 at `-O1` with a trapping
  `-fsanitize=bounds`, and again with `-fsanitize=bounds-strict`. The
  evidence is each run's completion status and trap count; outputs were
  not compared. The tracker's own runs
  (`scripts/tracker/collect.py`) and the `bench/run.py` smoke workloads
  were both covered; the outputs are in /var/tmp/ptrsub-est.
  - `-fsanitize=bounds` treats trailing arrays as flexible, close to
    `flexArrays = 0`. It trapped in none of the 73 tracker rows that run
    (each ran to a successful exit: in the three tracker invocations the
    collector made each sanitized `-O1` run its own reference and checked
    that run's exit status, not its output against a stored expectation),
    nor in the 15 runtime smoke
    workloads (coremark, embench, benchmarksgame, sqlite speedtest1, lua,
    fib, hanoi), which ran to completion; the smoke run also has a
    separate compile-time measurement of `sqlite3.c`. There is no plain
    smoke run to compare outputs with: a trap aborts the run, and none
    occurred.
  - `-fsanitize=bounds-strict` instruments more: GCC 11.5's manual says
    it also checks flexible members and flexible-member-like arrays where
    it can. It is a proxy with different coverage, not level 3. It trapped
    in nauty-dreadnaut and in lua (lua-tables, lua-objects). The saved
    logs record the workloads' trap exits, not the trapping source sites,
    so they show that the stricter instrumentation found violations that
    the default one does not. That is consistent with trailing arrays
    indexed past their declared length, which Q3's default keeps
    defined, but the logs alone do not establish the sites; S2b's corpus
    gate records them.
  - Limits. The sanitizer checks subscripts whose array bound is known
    statically: member arrays and rows, the main shape of N1 and N2. It
    does not see N3 to N5: arithmetic on a decayed pointer passed
    elsewhere, the round trip restoring a member array's bound (Q2), and
    member selection or decay one past. The 37 tracker rows that are
    compiled but not run (expat, zlib, inih, quake, and most crypto
    libraries) are not covered dynamically.

  **The corpus gate of each retirement PR.** Before S2b, S2c, S3 and S4
  merge, the PR measures its rows (N1-N5 and N13 for S2b, N5 in
  particular; N11 for S2c; N6, N10 and N12 for S3; N7 and N8 for S4) over the whole
  tracker corpus, the compile-only rows included. `Red` and `Step` are
  relations with no executable interpreter, so the measurement is by
  proxy, per row:
  - *static, every row*: an instrumented intake pass (`Slice`, run on
    every admitted unit) lists every operation site of the kinds that can
    reach the row, unless a local analysis proves that the site cannot:
    every subscript, pointer arithmetic, member selection through a
    pointer and decay of an array designator (N1-N4), with pointers that
    are loaded, parameters, call results or environment values counted as
    unknown. A site whose root is a named object in the same expression
    is excluded only when the analysis establishes that its designation
    exists and fits (a constant index within the declared length), so
    N4's `*(&s.a2[2])` is listed;
    every pointer conversion and every access through a converted or
    unknown pointer (N5, N8, N10, in any unit: a pointer converted in
    another unit is unknown here); every member selection through a
    pointer that is loaded, a parameter or a call result (N6); every
    store or builtin copy through such a pointer or through a pointer
    whose referenced type drops `const` or `volatile` from the object's
    (N7, N8, including the downward case `(int *)&u` reaching a volatile
    member); every decay and bit-field designator of a pointer that is not
    provably a block pointer, including one from `OfAbi` (N11); every
    complex part whose address is taken (N12); every access through a
    pointer derived from an empty flexible member (N13). Each site is reviewed by
    hand. A site-level list covers every schedule and every operand
    order, which a run would not;
  - *dynamic, where a proxy exists*: gcc's trapping `-fsanitize=bounds`
    and `-fsanitize=bounds-strict` (N1, N2, as above) and
    `-fsanitize=object-size` at `-O2` (some N3-N5 shapes), on the rows
    that run.

  The PR lists every site and hit, each row's count and the resulting
  decision, and reports them to the coordinator. If real code reaches a
  row, a Profile switch is added for that case (ruling Q2).
- **A wrong resolution** (section 3) would be a P1: it could make a
  defined access undefined through the wrong declared member. The rule
  is restricted to C17's same-address chains, never reaches siblings,
  gives nothing when the match is not unique, has a fixture per chain
  kind (upward to a structure, to a union, to an array; downward; one
  past; non-unique), and has mutants that drop each direction.
- **Cross-unit translation**. Where no translation exists, the rule makes
  a fresh root or the designation is not declared, and the fallback is
  today's rule.

## 11. Deferred to the implementing PRs, and open items

Deferred:
- The exact spelling of `Des.boundOf`, `subAt?` and `Des.Decl`, and
  whether `Des.ty` is a `QualType` or a table index (section 2.2).
- The `Narrow` and `ConvSub` payloads of the IR instructions (S2a).
- The full fixture list per row of section 4, and the mutants.
- The instrumented intake pass of the corpus gate (section 10.3).

Open, each a later decision, not part of this design's PRs:
- Today's unknown answer for types 2 and 3 is 0, and a checking contract
  fed with it aborts a defined call. glibc's wrappers use only types 0
  and 1, and S5 does not change types 2 and 3. This is pre-existing:
  #1049.
- **Fortify-only aborts** *(ruling R4)*: whether a Profile switch lets
  the checking contracts abort where glibc's fortification does but C17
  defines the program (type 1 answers for `strcpy` into a member, and
  `__snprintf_chk`'s argument check).
- C17-PROFILE section 8's remaining whole-object qualifier cases (a
  union's last-stored member; a structure copy over a `const` flexible
  element).
- #1040, #1041, #1061 and #1062 (section 10.2).
- Array members of aggregate rvalues (`f().a[0]`, 6.2.4p8) have no decay
  route today (docs/C-SEMANTICS.md); when they get one, its temporary
  object gets a root like a compound literal's.

## 12. Rulings

Ruled by the coordinator, 2026-12-21, on the design questions:

- Q1. A conversion to another non-character, non-void pointee type
  widens to the whole block and keeps the designation. c17-14 stays,
  named, for punned pointers. R2.1 later made upward conversions rebase
  the designation (section 3.5).
- Q2. Re-designation along the 6.7.2.1p15/p16 chain and on a round trip
  back to the designated type. Each new undefined behaviour is listed
  with its C17 citation (section 4.1). Before Phase 2, the tracker corpus
  is measured for programs that would newly hit it. If real code does, a
  Profile switch is added. The estimate of section 10.3 is the accepted
  evidence; N3-N5 are measured by S2b's corpus gate.
- Q3. `Profile.flexArrays`, with GCC's levels 0 to 3 and default 0.
- Q4. Subtraction and relational comparison stay block-level, as named
  more-defined entries.
- Q5. A member selected through a pointer whose designation has no such
  structure stays defined, bounded by the pointer's bound. 182:a's test
  decides repr.
- Q6. The IR reproduces `PtrSub`, and `MemEq` stays an equality.
- Q7. `PlaceCon` is over a sub-free `Loc`, so Correctness.lean's text
  stays byte-identical. If that proves impossible, the work stops and
  the question goes to Kim.
- Q8. S0 and S1 come right after 3d, then S2 in parallel with PR 4.
- Q9. C17-PROFILE section 8's byte versus bit-field conflict (6.5p2)
  lands in the Touch PR (S3).

Ruled after review round 1:

- R1. Character (and `void`) destinations always widen to the
  whole-block view (c17-5 kept); the round trip through a character
  pointer is a kept more-defined case.
- R2. The retirements are grouped: S2b (N1-N5), S3 (N6, N10), S4 (N7,
  N8), each PR with a table per row of obligation, fixture, mutant and
  anchor update; C17-PROFILE section 9's wording is amended to allow it.
  Later rounds added N12 to S3 (R3.1), N13 to S2b (round 4), and S2c with
  N11 alone (N9 dropped, R4.A).
- R3. c17-7 stays named and is not in N7; the designation-aware
  `ZeroDst` is #1040.
- R4. S5 gives a precise answer only where the contract's abort implies
  C17 undefined behaviour, the unknown answer elsewhere; fortify-only
  aborts are a later Profile decision (section 11).
- R5. Static and thread-local initialisers keep `PtrSub.whole`,
  documented as more defined; designating them is #1041; S6 does not
  rely on them.
- R6. Object-size facts come only from evaluation-free address chains
  rooted at a named object or a compound literal; everything else, for
  both forms, gets the unknown answer.
- The other round-1 changes were accepted, including dropping the
  separate IR enforcement PR and the `PtrSub` name. Also accepted after
  round 1: the S2c split; the amendment of C17-PROFILE section 9; and
  that the designated qualifier check is bounded both ways, never more
  defined than 3c and 3d and never less defined than C17 (section 5.2's
  table).

Ruled after review round 2:

- R2.1. Upward conversions, to an ancestor along the same-address chain
  (6.7.2.1p15, p16), rebase the designation: to the enclosing array in
  elements mode when the ancestor is an element. Downward conversions
  keep it. The rebase only widens (section 3.5).
- R2.2. The designated qualifier checks cover ordinary accesses and the
  builtins the semantics executes. External library calls keep today's
  check, and c17-6 stays named for that route (section 5.2).
- R2.3. S5 covers object-size type 0 only and tightens the checking
  contracts first; types 1 to 3 keep the unknown answer. #1049 is
  pre-existing.
- R2.4. A flexible member of a structure that is a union member ranges
  to the end of the union's storage, named as a more-defined entry in
  S2b. After round 4 this goes through `trailElem`, with `famElemIn`
  unchanged (sections 2.2, 3.8).

Ruled after review round 3:

- R3.1. N12: an access through a stored pointer to a complex part,
  unsequenced with a write of the whole complex object, is 6.5p2
  undefined behaviour, in S3's group.
- R3.2. D5 is defined, and is named as a more-defined entry in S3
  unconditionally.
- R3.3. S5's guarantee is for glibc's wrapper form. A direct call to a
  checking function with a size of the program's choosing gets that
  function's abort. Type 0 answers exactly `R` or unknown, and the
  eligibility rule is settled. R4.B narrows where `R` is given.
- R3.4. The ambiguous decay that asks 0 bytes follows `ZeroPick`. Its
  second half, the commit to the upper block of a decay that asks
  bytes, was withdrawn by R4.A.
- R3.5. For the qualifier checks only, resolution also matches the
  corresponding signed or unsigned type (6.5p7; section 3).

Ruled after review round 4:

- R4.A. N9 is dropped. An unresolved ambiguous base's decay always asks
  0 bytes and follows `ZeroPick`, named under c17-160 and c17-104;
  c17-108 stays named (section 3.2).
- R4.B. `Red.objectSize` gives `R` only as the size argument of a
  destination-relative checking builtin whose destination is the same
  chain. Every other context gets the unknown answer. Each tightened
  contract states glibc's exact abort condition, with a boundary test
  per builtin (section 6).
- R4.C. A hypothetical element of an empty flexible member keeps today's
  block checks, so member selection into it, and arithmetic past the
  block, stay undefined. This is named as less defined than C17,
  blocking #1061. The `hyp` marker is kept (section 2.2).
- R4.D. `Ptr.amb` carries a `PtrSub` for its upper interpretation.
  Reassembly compares by location and falls back to whole (sections
  2.2, 3.2, 3.6).
