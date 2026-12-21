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

**Rulings.** The coordinator ruled the design questions Q1 to Q9 and the
round-1 questions R1 to R6 on 2026-12-21 (section 12). Sections citing
*(ruling Qn)* or *(ruling Rn)* follow them.

## 1. The problem

A pointer value is one of three forms (`Spike/Mem.lean`): `.blk b off`, a
block and a byte offset; `.addr a`, an address with no provenance; or
`.amb b₁ b₂ i`, a pointer from an integer that may be one past the end of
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

1. **Spurious undefined behaviour** (the unsafe direction). The
   unsequenced-access check cannot tell a byte member reached through a
   pointer from a representation access, and judges `lvRepr` by the
   lvalue's syntax. The intake refuses these programs: `slice.union-addr`,
   `slice.union-unseq`, `slice.pun`, `Slice.checkBackCast`. Separately, an
   empty flexible array member's decay through a pointer is undefined here
   (c17-153).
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
  and `Ptr.lean`, and take everything else as explicit arguments: the
  unit tables, the block size, the profile's `flexArrays` level, the
  unit correspondence of section 3.2. They do not read a `Block` or the
  linked program.
- `Des.Decl` (section 2.2), which reads `Block.ty` and the linked
  program's correspondence, lives beside the rules that use it, after
  `Linked` (`C/Expr.lean` or a new `C/Designate.lean`).

The move to `C/Ptr.lean` is #599's minimal separation, which
C17-PROFILE's PR 4 also waits for. The spike keeps its own `Spike.Ptr` and
`Spike.AByte`, unchanged with its proofs. The spike's `Event` and `Access`
carry no pointer (`Spike/Lang.lean`), so they stay where they are.
docs/TRUST.md's entry "the spike's `Spike/Lang.lean` and `Spike/Mem.lean`,
still in the specification for `Event`, `Access` and the pointer
representation" loses its last item.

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

/-- The bytes `[lo, hi)` of its block that a pointer may range over:
arithmetic stays within `[lo, hi]` (one past included, C17 6.5.6p8), an
access within `[lo, hi)`. -/
structure Bound where
  lo : Nat
  hi : Nat

/-- How an lvalue chain designated an object: a root view (an object of
type `ty`, in unit `unit`'s tables, at byte `at` of the block, whose
storage ends at byte `lim`), and the path from it (the frontend's
`SubobjectStep`s, outermost first, in `unit`'s indices). `elems`: the
pointer ranges over the elements of the array at `path` (after a
decay), rather than designating the object at `path`. -/
structure Des where
  at : Nat
  lim : Nat
  unit : Nat
  ty : QualType
  path : List SubobjectStep
  elems : Bool

/-- The subobject part of a block pointer's provenance. `bound = none`:
the bound is the whole block. `des = none`: no designation is known. -/
structure PtrSub where
  bound : Option Bound
  des : Option Des

def PtrSub.whole : PtrSub := ⟨none, none⟩

inductive Ptr where
  | blk (b : BlockId) (off : Nat) (sub : PtrSub)
  | addr (a : BitVec 64)
  | amb (b₁ b₂ : BlockId) (i : Nat)

def Ptr.loc : Ptr → Loc
```

The three combinations the rules produce:

| `bound` | `des` | Pointer | Made by |
|---|---|---|---|
| `none` | `none` | the whole block, nothing designated | an integer or byte round trip, the environment, `malloc`, a static or thread-local initialiser (R5), an array of zero-size elements (section 3.8) |
| `some r` | `some d` | bounded by, and designating, an array or object | the roots, member selection, decay, a conversion back along the designation (section 3.5) |
| `none` | `some d` | widened, designation kept | a conversion to a character type or `void *` (R1), or to another type that is not along the designation (Q1) |

No rule makes `⟨some r, none⟩`. The untrusted invariant `PtrSub.Coherent`
states that a stored bound is the one the designation gives
(`Des.boundOf`, section 3). The semantics is well defined without it.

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
array's one-past position. Otherwise the object designated is the one at
`path`, at `at + o`. So the element follows the offset, an index that
comes back in bounds recovers the element's path, and one past the end
designates no object.

**Relation to `Block.ty`, `C.subobject`, `Sub` and `Leaf`.**
- A `Des` is a `Sub` witness of its own root view: `Sub O' n path o t q`,
  with `O'` the root's `ObjType` (the block's `Target`, `unit`'s tables,
  `ty`) and `n = lim - at`. C17-PROFILE's `Sub`, `Leaf`, `famElem` and
  `famElemIn` apply to the view, and S2b adds one rule for the elements
  of a flexible-like trailing array beyond its declared length (section
  3.8). The function form is `C.subobject` generalised to flexible array
  members (`Layout.subAt?`, with the untrusted lemma `subAt?_sub` tying
  it to `Sub`, as 3b's lemma ties `subobject`).
- **Declared designations.** A designation is *declared* in block `blk`
  (`Des.Decl blk d path₀`) when its root is the block's declared object:
  `blk.ty = .declared O`, `d.at = 0`, `d.lim = blk.size`, `d.ty`
  compatible with `O.type`, and `path₀` is `d.path` translated from
  `d.unit`'s indices into `O.unit`'s. The translation runs through the
  linked correspondence of compatible entries (`Linked.CompatBy`), for
  both fields of each `.member` step: the composite index and the
  member's ordinal, since compatible unions may order their members
  differently (6.2.7p1; C17-PROFILE section 4.3 left this definition to
  decision 52). A declared designation makes the attribute checks exact
  (section 5). Any other designation (a cast root, untyped storage, an
  environment object of `unknown` type) keeps the fallbacks. `Des.Decl`
  is how a designation becomes declared; `Block.ty` is also read, as
  today, by the qualifier fallbacks, by 182:a's declared-type test and by
  the layout attributes (`ConstAt`, `VolatileAt`, `AtomicAt`).
- `PtrSub.whole` is the semantics of today's `Ptr.blk b off`,
  everywhere.

**Equality and placement.** `PlaceCon`, `locOf`, `Consistent`,
`PlaceWith`, `MayAlias`, `ptrAddr`, `LivePtr`, `PtrToInt` and `Aligned`
are about locations and take `Loc` (through `Ptr.loc`). `PtrEq` ignores
`sub`: `&s.a + 1 == &s.b` may be true when `s.b` immediately follows the
array `s.a` (6.5.9p6). So Correctness.lean's `pins`, which builds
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
past, or outside the root view). One exception, used only by
conversions (section 3.5), never by member selection, decay or an
access: at the one-past position of an elements-mode array, `T`
compatible with the element type resolves to that position, so a round
trip of a one-past pointer is bounded by its array again.

**The bound of a resolved object.** `Des.boundOf d R` is the range of the
innermost array of which `R` is an element (the whole array, 6.5.6p7,
p8), or of `R` itself as an array of one. A flexible-like array (section
3.8) ranges up to `d.lim`, rounded down to whole elements.

### 3.1 Roots

| Lvalue | Pointer |
|---|---|
| a variable, local or global (`Red.localVar`, `Red.globalVar`) | `.blk b 0 (PtrSub.root …)`: `des = ⟨0, blk.size, u, t, [], false⟩` (`t` the variable's type in the accessing unit `u`), `bound = [0, blk.size)` |
| a variable length array (`Red.localVar` of a `vlaTy` block) | the same, with `t` the snapshot type `vlaTy` gives `Block.ty` (its run-time lengths as constants), so the designation outlives the activation that saved the lengths |
| a compound literal (`Red.litDone`) | the same, with the literal's type |
| a string literal (`Red.stringLit`) | the same, with its array type |
| a function designator | `PtrSub.whole`: a function block is not an object |
| a static or thread-local initialiser's address constant (`initItemBytes`, the TLS template) | `PtrSub.whole` *(ruling R5)*: the relocation records only a block and an offset, and `&s.a[1]` and `&s.b[0]` may coincide. More defined than C17 (named in S2b; #1041) |

A global defined in another unit gets a root in the accessing unit's
indices. `Des.Decl` translates it. An environment object whose block has
`ty = unknown` gets a root that is not declared.

### 3.2 Narrowing: member selection and array decay

**Unit correspondence.** A step appended to a designation is first
translated from the accessing unit's indices into `d.unit`'s, through
the linked correspondence (`Linked.CompatBy`: the composite index and
the member ordinal of each `.member` step). Where no translation exists,
the rule makes a fresh root in the accessing unit, as below. The IR
receives the correspondence with the unit tables (section 6).

**Member selection** (`Red.member`, the bit-field designator, and their
IR forms). For `e.m` or `p->m`, the designator is `.loc (.blk b off s)`
of type `struct c` (or union), member `i` at offset `mo`, in the
accessing unit `u`'s tables. The structure must fit within the pointer's
bound: `[off, off + size c) ⊆ bound s`, where `bound s` is `s.bound`'s
range, or the block's when it is `none`. Today the whole block is asked;
section 4 lists the new undefined behaviour. The result is
`.blk b (off + mo) s'`:
- if `s.des = some d` and `Des.resolve d off (struct c) = some R`:
  `des' = {d with path := R.path ++ [.member c' i'], elems := false}`,
  where `c', i'` translate `c, i` into `d.unit`. The root, and so its
  `lim`, is kept;
- otherwise a fresh root: `des' = ⟨off, lim', u, struct c, [.member c i],
  false⟩`, with `lim'` the end of `bound s`;
- `bound' = Des.boundOf des' (the member)`. A flexible array member, and a
  trailing array that `flexArrays` treats as flexible, ranges up to the
  root's `lim` (section 3.8), never just to the end of the structure
  pointer's bound. So `r->a` for `r = (struct S *)&p->n`, with `p` into
  `malloc`ed storage, still reaches the allocated tail.

The bit-field designator becomes a reduction of its own, `Red.bfMember`,
like `Red.member`: it checks the fit, commits an ambiguous base
(`Mem.commitAdd` by the structure's size, N11), and gives a designator
whose `PtrSub` is the structure's, with the member step recorded for
`Touch` (a bit-field is no subobject, `Leaf.bitField`).

**Array decay** (`Red.arrayDecay`). For the lvalue `.loc p` of array type
`T[n]` (or `T[]`, or variably modified), `p` is first normalised
(`Mem.norm`). Then, for `.blk b off s`, one of three cases applies:
- (a) `s.des = some d` and `Des.resolve d off (T[n])` (or `T[]`) gives
  the array object `R`: `des' = {d with path := R.path, elems := true}`.
  `R.path` includes the `.element i` step when `R` is an element of an
  enclosing elements-mode array, so a row of `u.rows` keeps its declared
  path. `bound' = Des.boundOf des' (element 0's array)`, which is `R`'s
  range: `n` elements, or for an incomplete or flexible-like array the
  elements that fit below `d.lim`. An empty flexible array member
  resolves (it is an object, at its offset), with an empty range;
- (b) otherwise, if `s.bound = some r`: the pointer must not be at or
  past the end of `r` (`off < r.hi`), and the array must fit
  (`off + total ≤ r.hi`, where `total` is `decayExtent`'s fixed or
  run-time size, 0 for an incomplete array). The result is a fresh root
  over one span, `[off, hi)` with `hi = off + total` for a complete type
  and `hi = r.hi` for an incomplete one: `des' = ⟨off, hi, u, T[k], [],
  true⟩`, `k` the elements of the span, and `bound' = [off, off + k *
  size T)`;
- (c) otherwise (`s.bound = none`: a whole or widened pointer): the decay
  asks no bytes, as #885's rule does for an array that is not variably
  modified (the run-time size for a variably modified one), and allows a
  pointer at the end of its block. The result has `bound' = none` and,
  if `s.des = some d`, `des'` a fresh root as in (b) with the span
  `[off, block end)`, otherwise `des' = none`.

In all three cases the decay keeps today's `Mem.Resolve` checks of the
location: a null, `.addr` or dead pointer, a function block, and a
misaligned one (an `int (*)[2]` from a misaligned `void *`) stay
undefined, through the decay's `RedUB` rule. Only the byte count changes:
0 in (a) and (c), `total` in (b). A variably modified `T` takes its
lengths from the saved bounds, as `vlaExact` gives them today, and the
designation records the snapshot type. An element type of size 0 (GNU
`int a[2][0]`) gives `⟨none, none⟩` (section 3.8).

An unresolved ambiguous pointer, after normalisation, is resolved as
`Resolve.amb` picks (the upper candidate), and committed to it
(`commit p true`): later uses of any copy of that value see the choice
(N9). A pointer whose ambiguity normalisation already resolved (a
recorded choice, or a dead candidate) is a block pointer and commits
nothing. The result has `PtrSub.whole`'s bound and no designation.

**`&` and `*`** change nothing (`Red.addrOf`, `Red.deref`). `&*p` is `p`
(6.5.3.2p3), and `*p` of an array pointer is a designator whose decay is
judged above. So `*p` for `int (*p)[] = &s.data` decays by case (a),
even when the member is empty (#300, #783, c17-153).

**Complex parts** (`Red.complexPartLoc`). `__real__ z` and `__imag__ z`
keep the designator's `PtrSub`. A complex object has the representation of
an array of two elements of its real type (6.2.5p13), so the bound, which
is a byte range, is the same for the complex object and for its two
parts. What the access is of (the part or the whole) is derived at the
access from the designation, not from the syntax (section 5.1), so it
survives storing `&__imag__ u.z` and loading it back.

### 3.3 Arithmetic

`Mem.PtrAdd` on `.blk b off s` with byte offset `k`: both `off` and
`off + k` must lie within `[lo, hi]` of `bound s`, one past the end
included (6.5.6p8). The block checks (alive, an object, within the block)
stay as a separate premise. `s` is kept, and the designated element
follows the offset. An ambiguous pointer has no `PtrSub`; its `ambUp` and
`ambDown` results are `PtrSub.whole`.

### 3.4 Accesses

`Mem.Resolve` of `n ≥ 1` bytes at `off`: `[off, off + n) ⊆ bound s`, as
well as within the block. So a pointer one past its array is never
dereferenced (6.5.6p8). The other checks are unchanged. A zero-byte
request (the memcpy of 0 bytes, `ZeroArg`) keeps accepting a pointer one
past its bound.

The width of an access is that of its lvalue's type, or a library rule's
byte count. For an ordinary scalar dereference through a narrowed pointer
of the designated element's type, the access is one element. A complex
part reads half of its complex object (section 3.2). A library copy
(`Red.memcpy`) reads its byte count through pointers its call has already
converted to `void *`, which are widened (section 3.7).

### 3.5 Conversions (6.3.2.3p1, p2, p7)

`Conv.ptrToPtr`, `Conv.castPtr` and the implicit qualifier conversions,
from `S *` to `T *`, on `.blk b off s`, give `PtrSub.conv`:

1. **Qualifiers only, or a compatible pointee type** (6.3.2.3p2;
   `castPtr`, `addsQuals`, and a conversion that drops qualifiers): `s` is
   kept. So `(int *)&u.v` still designates the volatile `u.v`.
2. **To a character type or `void`** (6.3.2.3p1, p7): `⟨none, s.des⟩`.
   The bounds widen to the whole block and the designation is kept
   *(ruling R1)*. This is docs/C-SEMANTICS.md's existing reading that a
   character view reaches the whole object (c17-5), so that `memcpy(d, a,
   sizeof a)` works (section 3.7). A conversion back from a character
   pointer to a character type is in this case too: the round trip
   through a character pointer stays widened, a kept more-defined case
   (section 4.3).
3. **To another type.** The designation is never changed by a
   conversion: `des' = s.des`. Only the bound is chosen. If `s.des = some
   d` and `Des.resolve d off T = some R`, and `R` is `B` (the object `d`
   designates at `off`) or one of its ancestors, then `bound' =
   Des.boundOf d R`. Otherwise `bound' = none`: the bounds widen *(rulings
   Q1, Q2)*.

So the bound is restored only where the pointer comes back to its own
object or to one enclosing it (6.3.2.3p7: converted back, the result
compares equal to the original pointer; 6.7.2.1p15, p16). A downward
conversion, to an initial member, widens. Member selection, decay and
the attribute checks then use `Des.resolve` on the unchanged designation.
Consequences:
- `struct S { int first, second; } a[2]`: `struct S *r = (struct S
  *)(int *)&a[1]` is bounded by `a` again, so `r - 1` is defined and
  `r - 2` is not (N5). The intermediate `int *` is widened.
- `(union U *)&g.i` resolves to `g` (an ancestor), and `->c` selects
  `g.c`. `Slice.checkBackCast`'s case is exact (6.7.2.1p16).
- `(int *)(void *)&a[1]` resolves to `a[1]` itself and is bounded by `a`
  (N5).
- expat's `((const struct normal_encoding *)enc)->type[i]`, with `enc`
  pointing to the initial member of a `struct normal_encoding`, resolves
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
  has `PtrSub.whole`, as wide as today.
- A byte-wise copy through character reads exposes the fragments and
  reads integers (`Decode.int`, `ExposeFrags`). Reloading them as a
  pointer goes through `IntToPtr` (`Decode.ptrInts`), so the result has
  `PtrSub.whole`. This is the byte round trip.
- **The environment.** A foreign `memcpy`, and every other environment
  write (`EnvOps.write`), writes integer bytes, as today. `OfAbi.ptr` and
  pointer bytes the environment writes decode as `PtrSub.whole`. `ToAbi`
  reads only `Ptr.loc`. `Mem.envView`, the view given to the
  environment, to `AsmContract.pre` and to the contracts, maps every
  stored fragment's pointer to `PtrSub.whole`, so no precondition can
  observe a designation. S2a proves each of them invariant under changing
  only the `PtrSub`s of fragments.
- `Mem.norm` gives `PtrSub.whole` when it resolves an ambiguity.
  `Mem.commit` is unchanged.

### 3.7 `memcpy(d, a, sizeof a)`

`a` (`int a[4]`) decays to `⟨[0, 16), ⟨0, 16, u, int[4], [], true⟩⟩`. The
frontend converts the call's destination to `void *` and its source to
`const void *` (`Elab/Body.lean`), so both are widened to `⟨none, des⟩`.
`Red.memcpy` resolves 16 bytes within the whole block, which is defined
when the library's other preconditions hold (live, disjoint, the
destination writable). The same holds for `memset(&s, 0, sizeof s)`, for
`memcpy(&s.a, src, sizeof s - offsetof(S, a))`, and for `qsort`'s byte
swaps: the character view reaches the block, as today. Copies stay
judged by the kept designation for qualifiers (section 5.2). S2b adds an
end-to-end fixture: `__builtin_memcpy(d, a, sizeof a)` elaborated by the
frontend and lowered, checking every copied element, once for a root
array and once for a member array.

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
  its elements are not accessible, and `p->a + 1` is undefined.
- **Trailing arrays and `Profile.flexArrays`** *(ruling Q3)*. The levels
  are GCC's `-fstrict-flex-arrays`: level 0 treats every trailing array
  member as flexible, level 1 those declared `[]`, `[0]` or `[1]`, level 2
  `[]` or `[0]`, level 3 only `[]`. The default is 0. A member array is
  *trailing* when it is the last member of its structure, and every step
  of its path above it in the root view is to the last member of a
  structure or to a member of a union, with no `.element` step: a
  structure that is an array element, or a non-final member, has no
  trailing array, so a trailing array never reaches into a sibling
  element. A flexible-like trailing array's bound runs to the root's `lim`
  like a flexible member's; its declared length is not a bound. S2b adds
  the layout rule for its elements beyond the declared length
  (`Sub.trailElem`, of the element type, inheriting the array's
  qualifiers, like `famElem`), so that the qualifier witnesses and the
  bound agree. The level is the root unit's (`Linked.profile d.unit`), so
  that every unit computing a bound for one designation computes the same
  one.
- **Zero-size elements** (GNU `int a[2][0]`, an array of empty
  structures): the offset does not determine the element, so the decay of
  such an array, and member selection into such an element, give
  `⟨none, none⟩`, bounded by the block as today. This is distinct from an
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
| N1 | forming a pointer past a member array, a row, or a non-array object, beyond one past | `s.a + 3` for `int a[2]`; `a[0] + 4` for `int a[2][3]`; `&s.a + 2` for `struct { int a, b, c; } s`, also as an address constant (6.6p9); each evaluated and discarded | 6.5.6p7, p8, J.2 | c17-14 (formation), c17-17 (row index), c17-98, c17-104 (rows) | S2b |
| N2 | an access at one past, or beyond, a member array, a row or a non-array member, the pointer's formation being defined | `*(s.a + 2)` for `int a[2]` followed by `int b`; `*(a[0] + 3)`; `(&s.x)[1]` | 6.5.6p8 (no `*` of one past), J.2 | c17-14, c17-17, c17-98, c17-104 | S2b |
| N3 | member selection through a pointer one past its array, or with the structure overrunning its bound | `(&arr[3])->m` for `struct S arr[3]` as a member followed by other members | 6.5.2.3p4, 6.5.6p8 | (block-level today) | S2b |
| N4 | decay of an array designator one past its bounded array, or overrunning its bound | `*(&s.a2[2])`, that is `s.a2[2]` decayed, for a member `int a2[2][3]` followed by enough members that the block has the bytes | 6.5.6p8, 6.5.3.2p4, 6.3.2.1p3 | c17-104 (decay), c17-160 for designated pointers (if #885 has landed) | S2b |
| N5 | a conversion back along the designation is bounded again | `((int *)(void *)&s.a[1])[5]`; `(struct S *)(int *)&a[1] - 2` | 6.3.2.3p1, p7; 6.5.6p8 | c17-14 (for that pointer) | S2b |
| N6 | a byte read through a member reached through a loaded pointer that points into another object, unsequenced with a store to that object | `(x = 1) + p->c` for `int x`, with `p` a `union u *` read from memory holding `(union u *)&x` (no `union u` there) | 6.5.2.3p4, 6.5p2 | c17-100 | S3 |
| N7 | modifying a `const` member through a designation that keeps it, by a store or a nonempty copy | `*(int *)&u.x = 1`, `memcpy((void *)&u.x, &v, sizeof u.x)` for `union { const int x; int y; }` | 6.7.3p6 | c17-6, c17-15 (designated cases); c17-7 not retired *(ruling R3)* | S4 |
| N8 | a non-volatile access to a volatile object whose designation was kept | `int *p = (int *)&u.v; *p` | 6.7.3p6 | C17-PROFILE 4.3's "designation lost" case | S4 |
| N9 | the decay of an unresolved ambiguous pointer commits it, so the lower block is no longer reachable | `*p - 1` after `*p` decays to `b`'s array | 6.5.3.2p4, 6.5.6p8, TS 6010 | c17-108 | S2c |
| N10 | a known representation byte access unsequenced with a bit-field access whose bits that byte holds, one of them a write *(ruling Q9)* | `(s.f = 1) + *(unsigned char *)&s` | 6.5p2, with the reading of `(x = 1) + *(unsigned char *)&x` | c17-29, c17-114; #217's interim rule | S3 |
| N11 | the bit-field designator commits an ambiguous base at designation, before the right operand runs | `p->f = g(p)`, with `g`'s `p - 1` choosing the other block, in a designator-first schedule | TS 6010, 6.5.2.3, 6.5.16p3 | c17-112 | S2c |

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
| D4 | the decay of an empty flexible array member through a pointer: by case (a) when designated, by case (c) when the pointer came from the environment (`SemTestsMultidim.flex_row_decay_stuck`, at the end of an `unknown` block), also through `void *` | 6.7.2.1p18 | c17-153 (#783), #300 | S2b |

### 4.3 What stays as it is

- **More-defined entries kept**, with their scope stated:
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
  - c17-104's and c17-160's decay of a whole or widened pointer (case
    (c)): it asks no bytes and allows the block's end;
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
  less often, and an access of unknown designation is treated as today's
  `lvRepr` treats it (section 5.1).

## 5. Unsequenced accesses and the attribute checks, by designation

### 5.1 `Touch`

`Touch.repr : Bool` (from `lvRepr`) is replaced by what the access is
of, computed at the access from the pointer's `PtrSub`, the access type
and the block:

```lean
inductive TObj where
  | decl (path : List SubobjectStep)  -- a declared object at `path` of `Block.ty` (block-unit indices)
  | named                             -- a designated object of the access type, not declared
  | repr                              -- a byte of a designated object of another type: its representation
  | unknown                           -- no designation covers the access
```

For an access of type `T` and `n` bytes at `off` through `.blk b off s`,
shared by ordinary accesses and the asm items' accesses:
1. `s.des = some d` and `Des.resolve d off T = some R`, `R` a scalar
   (or, for a typed aggregate access, an aggregate) of `T`'s type: `decl
   path₀` if `Des.Decl blk d path₀` holds of `R`'s path, otherwise
   `named`. For `named` in a declared block whose type has no scalar of
   the accessed type at `off`, the access is `repr`: ledger 182:a's
   declared-type test, now applied only where the designation is not
   declared, with its `SubAt` lemmas (Q5).
2. `T` is a character type, `s.des = some d`, case 1 does not apply, and
   some object on `d`'s path (from `B` up to the root) contains the
   byte: `repr`. This is a byte of the representation of a larger or
   differently typed object (`*(unsigned char *)&u.i`, a character read
   of a `_Bool`), including a widened character pointer moved within its
   root view.
3. Otherwise `unknown`: no designation (an environment pointer, a byte
   round trip), a non-unique resolution, or an offset outside the root
   view.

Complex parts: when the object on `d`'s path containing the access is a
complex object of real type `T`, and the access is at its start or its
midpoint, the touch is of that complex object's part (`TouchKind.part`),
identified by the complex object. This replaces `isPartLv`'s syntax for
`Touch`, also through stored pointers (`double *p = &__imag__ u.z; *p`).

`Touch.Same` keeps today's clauses, with `x.repr` read as `x.obj = .repr
∨ x.obj = .unknown`: an access of unknown designation is treated as
`lvRepr` treats a dereference of an unknown pointer today. It gains one
exception: two `decl` touches whose paths diverge at a union's member
step are different objects (6.2.5p20; D3). Paths diverging elsewhere
designate disjoint bytes, which the existing clauses already separate.
The representation-versus-bit-field conflict (N10) applies to `repr`
only, never to `unknown`: an environment pointer to `u.c` read
unsequenced with a store to `u.f` stays defined.

Two producers carry paths as well:
- a typed whole-aggregate access (an aggregate load or store) through a
  declared designation records one touch per scalar leaf under it, each
  `decl` with its own path, instead of representation bytes (`aggTouches`
  stays for representation copies and for aggregates without a declared
  designation). So a typed read of `u.a` does not conflict with a write
  to `u.b.x` of another alternative, and still conflicts with `u.a.x`;
- a bit-field access's touch (`bfTouch`) carries the field's member path
  from the designator (`Red.bfMember`), so that two bit-fields of the
  same layout in distinct union members are different objects (D3), and
  its synthetic bits (`aggBits`) stay for representation copies.

Each producer has a positive and a negative fixture in S3.

`lvRepr`, `memberBaseCast`, `ptrCast`, `ptrCastBase`, `elemRepr`,
`elemReprBase`, `arrRepr` and `arrReprBase` are deleted. So are ledger
182:a's C1 trigger and the asm item's `repr := lvRepr e`. Their 69
trusted and 106 proof uses go (section 10). `isMemberLv` stays: it is
about alignment, not designation. `isPartLv` stays for `touchKind`'s
callers outside `Touch` until S3 shows none remain.

### 5.2 Volatility (PR 3d) and writability (PR 3c)

PR 3d judges an aggregate access by the designated object's qualifiers
where the expression still names it (`namedObj`, `ptrObj`, `addrObj`:
#162's syntactic recovery). With the designation lost, it judges over
the typed `Sub` candidates (`VolAggAt`), and it is undefined only when
every candidate is volatile. PR 3c's `WritableAt` asks for a writable
witness of each bit written. With `PtrSub`, the check is per accessed
byte, in this order:

1. **Bytes inside a declared designated object.** For an access of `n`
   bytes at `off` through a pointer with a declared designation `d`, take
   for each byte the innermost object on `d`'s path (from `B` up to the
   root) whose range contains it. If that object is a scalar, the byte is
   judged exactly by its inherited qualifiers (the `q` of its `Sub`
   witness in `Block.ty`): `const` for a write, `volatile` for the access
   kind. If it is an aggregate, the byte is judged by the leaves under
   that object only (3c's witnesses and 3d's `VolAggAt` candidates
   restricted to that object), so a union's other alternatives outside
   the designated member never supply a witness. A one-byte write through
   `(unsigned char *)&u.x` for `union { const int x; int y; } u` is
   therefore undefined (N7), though the touch is `repr`.
Case 1 is bounded in both directions. It restricts 3c's witnesses and
3d's candidates to the designated object, which is one of them, so it is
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
| a nonempty library copy or fill (`memcpy`, `memmove`, `memset`, and their builtins) writing a byte of such a scalar | `memcpy((void *)&u.x, &v, sizeof u.x)` | 6.7.3p6, first sentence, through the copy's character accesses (7.24.2.1p2, 7.24.6.1p2); 7.1.4p1 |
| a write to a byte under a declared designated aggregate, where every leaf of that aggregate holding the written bit is `const` | `memcpy((void *)&s.in, src, n)` for a member `const struct { int a, b; } in` | 6.7.3p6, first sentence: every object the byte belongs to within the designated aggregate is defined const, so the write modifies one |
| an access through a non-volatile lvalue (a load, a store, a character access, a library copy's accesses) to a byte of a declared scalar whose inherited qualifiers include `volatile` | `int *p = (int *)&u.v; *p` | 6.7.3p6, second sentence: referring to an object defined with a volatile-qualified type through a non-volatile lvalue |
| such an access to a byte under a declared designated aggregate, where every leaf of that aggregate holding it is volatile (3d's `VolAggAt`, restricted to the aggregate) | a non-volatile copy out of `(void *)&s.regs`, a member `volatile struct { int a, b; } regs` | 6.7.3p6, second sentence |

Case 1 refuses nothing else: reads of `const` objects, volatile lvalues
referring to non-volatile objects, a zero-length copy (c17-7, ruling R3),
and the bytes outside the designated object (case 2) are judged as
today.

2. **Every other byte**, including the bytes of a copy that extend past
   the designated object into an adjacent member, and every byte of an
   access without a declared designation: 3c's `WritableAt` and 3d's
   `VolatileAt` and `VolAggAt` stay as they are, the fallback.

`VolTouch`, `VolTouchAgg`, `BFTouch` and the store's `WritableAt` read the
designation instead of `namedObj`. The syntactic recovery (`namedObj`,
`ptrObj`, `parentObj`, `firstMemberObj`, `subscriptObj`, `addrObj` and
their helpers, about 600 trusted lines) is deleted. So `PtrSub` replaces
candidate-guessing wherever the designation is declared: named objects
and everything reached from them by member selection, subscripts,
decays, conversions (which keep the designation), and whole-pointer
copies through memory. It cannot replace it for pointers from integers,
bytes, the environment, static initialisers or untyped storage.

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
    within one block (`&s.a < &s.b`, 6.5.8p5; `&s.a + 1 == &s.b`,
    6.5.9p6; and Q4's block-level cases), unless the pass proves the
    split preserves each result.
  The pass relates `(slot, part)` to the new slots; the bounds guarantee
  that no access crosses a part.
- **DSE and LICM across member stores** use the same disjointness.
- **`__builtin_object_size(p, type)` and
  `__builtin_dynamic_object_size`.** `Red.objectSize` today gives only
  GCC's unknown answer. S5 gives precise facts only under two rulings:
  - *(ruling R6)* the operand is not evaluated. Facts come only from an
    evaluation-free address chain rooted at a named object or a compound
    literal of complete type: `&x`, `x` decayed, `&x.m`, `&x.a[k]` and
    `x.a + k` with `k` an integer constant expression, and conversions of
    these. The answer is computed from the layout of the chain, not from
    a run-time value. Every other operand, for both forms, gets the
    unknown answer (`(size_t)-1` for types 0 and 1, 0 for types 2 and 3);
  - *(ruling R4)* a precise answer is given only where the checking
    contracts' abort on it implies C17 undefined behaviour. For a chain
    designating offset `off` of its root, `R` is the bytes from `off` to
    the end of the root object (types 0 and 2), or to the end of the
    innermost array containing the designated object, else of the object
    itself (types 1 and 3; GCC's "closest surrounding subobject", so
    `&s->a[1]` for `int a[4]` gives 12; a flexible-like trailing array
    per Q3). Types 0 and 1 allow the unknown answer or any `v ≥ R`; types
    2 and 3, any `v ≤ R`. S5's obligation is contract by contract: with
    any permitted answer, each checking contract (`__memcpy_chk`,
    `__strcpy_chk`, …; docs/C-SEMANTICS.md, *Builtins*) aborts only where
    the C17 operation is undefined. glibc's `memcpy`, `memmove` and
    `memset` wrappers use `__glibc_objsize0` (type 0), and its `strcpy`
    family uses `__glibc_objsize` (type 1 at `_FORTIFY_SOURCE=2`).
    Type 1's bound is a subobject, and a character view reaches the whole
    object (c17-5), so for contracts fed by type 1 or 3 the abort does
    not imply C17 undefined behaviour and those types keep the unknown
    answer. A contract that aborts on an argument rather than on the
    bytes accessed (`__snprintf_chk` when `maxlen > os`, though C17
    7.21.6.5p2 writes only what fits) does not meet the obligation; S5
    either changes it to abort only on the bytes written, or gives the
    unknown answer. Aborts that only fortification wants are a later
    Profile decision (section 11).
  S5 shows that the IR and the flat code emit one of the permitted
  answers: the answer is a constant of the lowering, computed by the same
  function from the same chain.

What the IR needs (section 7 gives the proofs):
1. The pointer-producing instructions compute `PtrSub` with the shared
   functions:
   - `ptrAdd`'s `whole : Option Nat` becomes `nar : Narrow` (member,
     bit-field designator, decay or complex part, with the static data
     `PtrSub.member` and `PtrSub.decay` take);
   - a pointer-conversion instruction `ptrConv x p (cv : ConvSub)`
     replaces the plain copy a conversion lowers to today;
   - slot and symbol addresses get their roots (`SlotDecl.type`, 3b); a
     dynamic (VLA) slot's root uses the snapshot type built from its
     length operand, as C's `vlaTy` does.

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
   half add 0, the imaginary half its offset. `ptrConv` is a move.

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

**The bridge (`Cfg` blocks → flat).** `sub` is erased in the target:
- `PtrTgt ta m (.blk b off s) t` does not mention `s`, and `ByteRel
  (.frag p j)` goes through `PtrTgt`, so `MemInv` is unchanged in
  substance (pattern edits only);
- **simulation obligation**, by instruction: a member selection's flat
  step adds the member's offset, and its block step adds the same offset
  to `Ptr.loc`, so `PtrTgt` relates the results; a decay, a conversion,
  a bit-field designator and a complex part's real half keep the address
  on both sides; the imaginary half adds its offset on both. For every
  block rule with a `PtrSub` premise (bounds), failure is `wrong` on the
  block side (the IR's `Undef` cases), never stuck;
- the event and ABI representation still projects locations: pointer
  equality, `ptrToInt`, `ToAbi` and the environment's view read only
  `Ptr.loc` (section 3.6), and `__builtin_object_size` is a constant of
  the lowering (section 6). Behaviour itself changes where a source run
  newly goes `wrong` (section 4.1) or an ambiguity commits earlier (N9,
  N11). S0, S1 and S2a promise unchanged behaviour; S2b, S2c, S3 and S4
  change it only by their rows.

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
That would weaken every trusted premise of the form `∀ b o, p ≠ .blk b o`
(`PtrEq.known`, `PtrEq.unknownNe`) without an error. So the field has no
default, and every site is touched once, mechanically. The missing
argument is then an arity error at every site that forgot it.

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
not by the elaborator: every trusted use of `=` on `Ptr` is listed and
either moved to `Ptr.loc` or justified, and S2a adds a fixture whose two
pointers have one location and different designations, pinning `PtrEq`,
the recorded placement constraint and `wholePtr`.

### 8.1 PR sequence

All of these come after 3d has merged (section 10.1). Each trusted diff
goes to the coordinator as a comment-stripped token diff before pushing.
Each PR that adds new undefined behaviour runs the corpus gate of section
10.3 for its rows before it merges.

| PR | Content | Trusted | Untrusted | Size |
|---|---|---|---|---|
| S0 | `C/Ptr.lean`: `Ptr`, `AByte`, `BlockId`, `PlaceCon` copied from the spike and used by C; spike untouched; TRUST.md | ~180 added, ~20 changed | ~50 qualification edits | S |
| S1 | `Loc`; `PlaceCon` over `Loc`; `PtrSub` as a subsingleton; `Ptr.blk b off sub`; every site, mechanically | ~150 | ~3,300 mechanical | M (mechanical) |
| S2a | `Bound`, `Des`, `C/PtrSub.lean`'s constructors and `Des.resolve`; roots, narrowing, conversions, `wholePtr` by location, `envView` erasure; `Red.bfMember` without its commit; no check reads `PtrSub` yet, so definedness does not change; IR annotations and the lowering's per-instruction lemmas; the same-location fixture | ~400 | ~2,000 (lowering, IR, bridge patterns) | L |
| S2b | the bounds: `PtrAdd`, `Resolve`, member, decay cases (a)-(c), with their `RedUB` rules (N1-N5, D4); `flexArrays` and `Sub.trailElem`; the static-initialiser entry; IR proofs; per-row tables, retirements, fixtures and mutants | ~150 | ~800 (C progress, IR, fixtures) | M |
| S2c | the commits: `Red.arrayDecay` (N9) and `Red.bfMember` (N11), with per-row tables | ~30 | ~200 | S |
| S3 | `TObj`, `Touch.Same` by designation, the path-carrying producers, the bit-field conflict (N6, N10, D1-D3); `lvRepr` and its family deleted, 182:a's C1 trigger subsumed | ~120 added, ~200 deleted | ~500 | M |
| S4 | the qualifier checks by designation (N7, N8); the `namedObj` family deleted | ~100 added, ~600 deleted | ~800 | M-L |
| S5 | `__builtin_object_size` and `__builtin_dynamic_object_size` answers (R4, R6) | ~60 | ~300 | M |
| S6 | intake: lift `slice.union-addr`, `slice.union-unseq`, `checkBackCast` and C2's member-chain `slice.pun`, and admit flexible-array structures (`Slice.compShallowOk`), each only for the forms below | Slice only | tests | M, several PRs |

**S6's scope.** The intake is static, and the semantics still rejects
accesses of unknown designation (section 5.1). So each lift applies only
to accesses whose pointer the semantics is sure to designate declared:
pointers formed in the same function from a named object or a compound
literal by `&`, `*`, member selection, subscripts, decay, qualifier-only
conversions and the conversions of section 3.5 that resolve to an
ancestor, without passing through memory, a call, an integer, the
environment or a static initialiser (R5). A pointer loaded from memory
keeps its designation in the semantics, but the intake cannot see where
it came from, so those forms stay refused. Two `named` touches (for
instance `(p->a = 1) + p->b` for a union in `malloc`ed storage) stay
refused by `slice.union-unseq`. Each lift has an intake test that is
accepted and one that stays refused.

S2a is split from S2b and S2c so that the representation, with all of
its proof repair, lands with no change in definedness. The new undefined
behaviour lands in small trusted PRs grouped as ruled *(ruling R2)*: S2b
(N1-N5), S2c (N9, N11), S3 (N6, N10), S4 (N7, N8), one table per row.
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
| arraydecay-commit (#181) | S2c | `Red.arrayDecay` commits an unresolved ambiguous base to the candidate `Resolve.amb` picks, after normalisation (N9; c17-108) |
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
  Either order works. S2b's case (c) is #885's rule; N4 retires c17-160
  for designated pointers only.
- **Ledger 182:a's C1 and C2** (the void-ptr agent) land first. S3
  replaces C1's trigger and keeps its test (section 5.1).
- **#455** is subsumed by S3 and S6.
- **#1040**: the designation-aware `ZeroDst` (c17-7 stays named until
  then; ruling R3).
- **#1041**: designating static and thread-local initialisers (ruling
  R5).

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
  `-fsanitize=bounds`, and again with `-fsanitize=bounds-strict`, and the
  results were compared with plain gcc. The tracker's own runs
  (`scripts/tracker/collect.py`) and the `bench/run.py` smoke workloads
  were both covered; the outputs are in /var/tmp/ptrsub-est.
  - `-fsanitize=bounds` treats trailing arrays as flexible, close to
    `flexArrays = 0`. It trapped in none of the 73 tracker rows that run,
    nor in the 16 smoke workloads (coremark, embench, benchmarksgame,
    sqlite speedtest1, lua).
  - `-fsanitize=bounds-strict` treats only true flexible members as
    flexible, close to level 3. It traps in nauty-dreadnaut and in lua
    (lua-tables, lua-objects). This supports Q3's default.
  - Limits. The sanitizer checks subscripts whose array bound is known
    statically: member arrays and rows, the main shape of N1 and N2. It
    does not see N3 to N5: arithmetic on a decayed pointer passed
    elsewhere, the round trip restoring a member array's bound (Q2), and
    member selection or decay one past. The 37 tracker rows that are
    compiled but not run (expat, zlib, inih, quake, and most crypto
    libraries) are not covered dynamically.

  **The corpus gate of each retirement PR.** Before S2b, S2c, S3 and S4
  merge, the corpus is run through the semantics of the PR before,
  instrumented to report every execution reaching one of that PR's rows
  (N1-N5 for S2b, N5 in particular; N9 and N11 for S2c; N6 and N10 for
  S3; N7 and N8 for S4). Every hit is listed in the PR, with each row's
  measured hits and the resulting decision, and reported to the
  coordinator. If real code hits a row, a Profile switch is added for
  that case (ruling Q2).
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

Open, each a later decision, not part of this design's PRs:
- **Fortify-only aborts** *(ruling R4)*: whether a Profile switch lets
  the checking contracts abort where glibc's fortification does but C17
  defines the program (type 1 answers for `strcpy` into a member, and
  `__snprintf_chk`'s argument check).
- C17-PROFILE section 8's remaining whole-object qualifier cases (a
  union's last-stored member; a structure copy over a `const` flexible
  element).
- #1040 and #1041 (section 10.2).
- Array members of aggregate rvalues (`f().a[0]`, 6.2.4p8) have no decay
  route today (docs/C-SEMANTICS.md); when they get one, its temporary
  object gets a root like a compound literal's.

## 12. Rulings

Ruled by the coordinator, 2026-12-21, on the design questions:

- Q1. A conversion to another non-character, non-void pointee type
  widens to the whole block and keeps the designation. c17-14 stays,
  named, for punned pointers.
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
  (S2c, N9 and N11, follows the same rule.)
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
  separate IR enforcement PR and the `PtrSub` name.
