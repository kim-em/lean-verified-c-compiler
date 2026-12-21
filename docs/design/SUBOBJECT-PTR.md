# Pointers that carry the subobject they designate: design

Status: **design note** for decision 52:b (2026-12-17; staffed 2026-12-21
under ledger 182:a). It adds no Lean code. It fixes the representation of a
pointer's subobject provenance, the rules that narrow and widen it, every
C17 rule whose modelling changes, the order of the migration and the
obligation of each PR. Details are left to each PR (section 11). The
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
- `VerifiedCCSpec/Spike/Mem.lean`, `VerifiedCCSpec/C/{Mem,Expr,Value,Step,Env,Layout,Subobject}.lean`,
  docs/C-SEMANTICS.md (*Pointer operations*, *Pointer arithmetic within a
  structure*, *Arrays of arrays*, *Byte accesses through a member*,
  *Unsequenced accesses*, *Known imprecisions*), docs/TRUST.md, PLAN.md
  (*Hardening*), docs/design/OPT.md, docs/design/COMPILER-ARCH.md (*The
  memory bridge*);
- C17 (N2176), cited like docs/C-SEMANTICS.md by N1570's clause and
  paragraph numbers.

Issues folded in: #599 (the umbrella), #300 (fam-decay and
fam-ptr-decay), #783 (c17-153) and #455 (member-aware `Touch`).

Queued items this replaces, not to be done separately (section 9):
subobject-ptr-bounds, fam-ptr-decay, fam-decay, char-member-followups,
designator-commit, arraydecay-commit. Section 9 also covers #217's interim
bit-field/character rule and #220's flexible-array layout requirement.

**Rulings.** The coordinator ruled the design questions Q1 to Q9 on
2026-12-21 (section 12). Sections citing *(ruling Qn)* follow them.

## 1. The problem

A pointer value is `Ptr.blk b off`: a block and a byte offset
(`Spike/Mem.lean`). The bound of every pointer operation is the whole
block. C17's bounds are those of the array object the pointer points into
(6.5.6p7, p8; J.2 "an array subscript is out of range, even if an object
is apparently accessible with the given subscript"). C17's accesses also
refer to the object an lvalue designates (6.5.2.3p3, p4; 6.7.2.1p15, p16;
6.7.3p6, p7). The model cannot tell these apart, which has three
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
   loaded pointers (c17-14, c17-98, c17-100, c17-104, c17-108, c17-160),
   and qualifier checks that fall back to "every leaf" (C17-PROFILE
   section 4.3; c17-6, c17-7, c17-15).
3. **Blocked optimisations.** Field-sensitive alias analysis, SROA of
   aggregates whose address escapes only into member pointers, and
   `__builtin_object_size(p, 1)` for `_FORTIFY_SOURCE` (PLAN.md,
   *Hardening*).

There is also about 750 lines of trusted syntactic designation recovery:
`lvRepr`, `memberBaseCast`, `ptrCast`, `elemRepr`, `arrRepr` and their
bases (Expr.lean 108-257), and `namedObj`, `ptrObj`, `parentObj`,
`firstMemberObj` and `subscriptObj` behind `VolTouch` (Expr.lean
2700-3330). It exists only because pointers do not record what they
designate. It is conservative wherever a pointer passes through memory,
and it is the main source of the intake refusals above.

## 2. Representation

### 2.1 Where the types live

`Ptr`, `AByte`, `BlockId` and `PlaceCon` move from `Spike/Mem.lean` into
a new trusted module `VerifiedCCSpec/C/Ptr.lean`. The move is #599's
minimal separation, which C17-PROFILE's PR 4 also waits for. The spike
keeps its own `Spike.Ptr` and `Spike.AByte`, unchanged with its proofs.
`C/Mem.lean` drops `export VerifiedCC.Spike (BlockId Ptr AByte PlaceCon)`.
The spike's `Event` and `Access` carry no pointer (`Spike/Lang.lean`), so
they stay where they are. docs/TRUST.md's entry "the spike's
`Spike/Lang.lean` and `Spike/Mem.lean`, still in the specification for
`Event`, `Access` and the pointer representation" loses its last item.

### 2.2 The types

```lean
/-- Where a pointer is, without its subobject: what placements, recorded
comparisons and the flat memory see. Today's `Ptr`. -/
inductive Loc where
  | blk (b : BlockId) (off : Nat)
  | addr (a : BitVec 64)
  | amb (b₁ b₂ i : Nat)

/-- The array object a pointer is in (C17 6.5.6p8): `len` elements of
`esz` bytes from byte `lo` of its block. A non-array object counts as an
array of one element (6.5.6p7). -/
structure Extent where
  lo : Nat
  esz : Nat
  len : Nat

/-- How an lvalue chain designated that array or object: a root view (an
object of type `ty`, in unit `unit`'s tables, at byte `at` of the block,
whose storage for an incomplete array ends at byte `lim`), and the path
from it (the frontend's `SubobjectStep`s, outermost first). `elems`: the
pointer ranges over the elements of the array at `path` (after a decay),
rather than over the object at `path` as an array of one. -/
structure Des where
  at : Nat
  lim : Nat
  unit : Nat
  ty : QualType
  path : List SubobjectStep
  elems : Bool

/-- The subobject part of a block pointer's provenance. `ext = none`: the
bound is the whole block. `des = none`: no designation is known. -/
structure Sub where
  ext : Option Extent
  des : Option Des

def Sub.whole : Sub := ⟨none, none⟩

inductive Ptr where
  | blk (b : BlockId) (off : Nat) (sub : Sub)
  | addr (a : BitVec 64)
  | amb (b₁ b₂ : BlockId) (i : Nat)

def Ptr.loc : Ptr → Loc
```

The four combinations:

| `ext` | `des` | Pointer | Made by |
|---|---|---|---|
| `none` | `none` | the whole block, nothing designated | an integer or byte round trip, the environment, `malloc` |
| `some e` | `some d` | bounded by, and designating, an array or object | member selection, decay, the roots, a conversion back to the designated type |
| `none` | `some d` | widened, designation kept | a conversion to a character type or `void *`, or to another type (Q1) |
| `some e` | `none` | bounded, nothing designated | a decay of a variably modified array whose elements are variably modified (section 3.2) |

**Why both an extent and a designation.** C17-PROFILE section 8 already
argues the point. An extent alone does not designate: in `union { const
int c; int i; } u`, both members have one extent. The designated object
is also not the bound: `&a[1]` designates `a[1]` but may move within `a`.
So the pointer keeps the enclosing array's designation, and its element
is derived from the offset: element `i` when `off = o + i * esz` and
`i < len`, where `o` is the array's offset. One past the end has no
element, and an index that comes back in bounds recovers the element's
path. When the bounds widen (`void *`), the designation is kept apart, so
`memcpy((void *)&u.x, …)` is still judged by `u.x` (section 5).

**Why the extent is stored.** The memory-level relations (`Mem.PtrAdd`,
`Mem.Resolve`, `Mem.SameObj`) have no composite tables. The rule that
builds a `Sub` (section 3) computes `ext` from `des` with the unit's
tables (`Sub.ofDes`). The untrusted invariant `Sub.Coherent` states that
the stored extent is the one the designation gives: `ext = ofDes des`
whenever both are `some`. The semantics stays well defined without that
invariant; it only makes the two views agree.

**Relation to `Block.ty`, `C.subobject`, `Sub` and `Leaf`.**
- A `Des` is a `Sub` witness of its own root view: `Sub O' n path o t q`,
  with `O'` the root's `ObjType` (the block's `Target`, `unit`'s tables,
  `ty`) and `n = lim - at`. C17-PROFILE's `Sub`, `Leaf`, `famElem` and
  `famElemIn` apply to the view unchanged. So the extent of a
  fixed-size path is `[at + o, at + o + size t)`, and for an incomplete
  array it runs to `lim`, rounded down to whole elements (C17-PROFILE
  section 4.3). The function form is `C.subobject` generalised to
  flexible array members (`Layout.subAt?`, untrusted lemma `subAt?_sub`
  tying it to `Sub`, as 3b's lemma ties `subobject`).
- **Declared designations.** A designation is *declared* in block `blk`
  (`Des.Decl blk d path₀`) when its root is the block's declared object:
  `blk.ty = .declared O`, `d.at = 0`, `d.lim = blk.size`, `d.ty`
  compatible with `O.type`, and `path₀` is `d.path` translated into
  `O.unit`'s indices. The translation runs through the linked
  correspondence of compatible entries (`Linked.CompatBy`), for both
  fields of each `.member` step: the composite index and the member's
  ordinal, since compatible unions may order their members differently
  (6.2.7p1; C17-PROFILE section 4.3 left this definition to decision 52).
  `Des.Decl` is the only place `Block.ty` is read. A declared designation
  makes the attribute checks exact (section 5). Any other designation
  (a cast root, untyped storage, an environment object of `unknown` type)
  keeps the fallbacks.
- `Sub.whole` is the semantics of today's `Ptr.blk b off`, everywhere.

**Equality and placement.** `PlaceCon`, `locOf`, `Consistent`,
`PlaceWith`, `MayAlias`, `ptrAddr`, `LivePtr`, `PtrToInt` and `Aligned`
are about locations and take `Loc` (through `Ptr.loc`). `PtrEq` ignores
`sub`: `&s.a + 1 == &s.b` may be true (6.5.9p6). So Correctness.lean's
`pins`, which builds `⟨.blk b 0, .addr …, true⟩ : C.PlaceCon`, keeps its
text byte for byte. Its meaning, a placement constraint, is unchanged.
Only the statement-deps goldens change *(ruling Q7)*.

`Ptr` keeps `DecidableEq` (`wholePtr` compares fragments). `QualType`'s
instance is lean-c-frontend's (`Check/WellTyped.lean`). If importing it
into `C/Ptr.lean` is unwanted, `Des.ty` becomes an index into a per-unit
type table; PR S2a decides.

## 3. Narrowing and widening

Every rule below that builds a `Sub` is a function shared by the C
semantics and the IR (`C/Ptr.lean`, `Sub.member`, `Sub.decay`,
`Sub.conv`, `Sub.root`), so the lowering reproduces it (section 7).

### 3.1 Roots

| Lvalue | Pointer |
|---|---|
| a variable, local or global (`Red.var`, `Red.globalVar`) | `.blk b 0 (Sub.root blk t)`: `des = ⟨0, blk.size, u, t, [], false⟩` (`t` the variable's type in the accessing unit `u`), `ext` its extent: the object as an array of one, `⟨0, blk.size, 1⟩` |
| a compound literal (`Red.litDone`) | the same, with the literal's type |
| a string literal (`Red.stringLit`) | the same, with its array type |
| a function designator | `Sub.whole`: a function block is not an object |

A global defined in another unit gets a root in the accessing unit's
indices. `Des.Decl` translates it. An environment object whose block has
`ty = unknown` gets a root that is not declared.

### 3.2 Narrowing: member selection and array decay

**Member selection** (`Red.member`, the bit-field designators, and their
IR forms). For `e.m` or `p->m`, the designator is `.loc (.blk b off s)`
of type `struct c` (or union), member `i` with offset `mo`, in the
accessing unit's tables. The structure must fit within the pointer's
bound: `[off, off + size c) ⊆ bound s`, where `bound s` is `ext`'s range
`[lo, lo + len * esz]`, or the block's range when `ext = none`. Today the
whole block is asked; section 4 lists the new undefined behaviour. The
result is `.blk b (off + mo) s'`, where:
- if `s.des` designates at `off` an object of type `struct c` (compatible,
  qualifiers aside): its element at `off` when `elems`, or the object at
  `path` when `off = at + o`. Then `des' = ⟨…, path ++ [.element k]? ++
  [.member c i], false⟩`, and the root is kept;
- otherwise `des'` is a fresh root: `⟨off, hi, u, struct c, [.member c i],
  false⟩`, with `hi` the end of `bound s`;
- `ext' = Sub.ofDes des'`. For a flexible array member, and a trailing
  array under `flexArrays = 0` (Q3), the extent runs to the end of the
  enclosing bound, rounded down to whole elements (6.7.2.1p18; `famElem`).
  A bit-field member's designator keeps the structure's `Sub` (a
  bit-field is no subobject, `Leaf.bitField`), with its member step
  recorded for `Touch` (section 5).

**Array decay** (`Red.arrayDecay`). For the lvalue `.loc (.blk b off s)`
of array type `T[n]` (or `T[]`, or variably modified):
- the pointer must designate an object there, not one past it. That means
  either `off < end (bound s)`, or `s` has an element at `off`, which
  covers an empty flexible array member at its start. A one-past pointer
  has no element. Its rows must also fit: `off + total ≤ end (bound s)`,
  where `total` is the array's size (`decayExtent`'s fixed or run-time
  size, 0 for an incomplete array). This replaces `decayExtent`'s byte
  request with the pointer's own extent;
- if `s.des` designates the array object at `off`
  (`elems = false`, `off = at + o`, the type at `path` is `T[n]`), then
  `des' = {des with elems := true}`. Otherwise
  `des' = ⟨off, off + total, u, T[], [], true⟩`, a fresh root of the
  incomplete array of `T`, whose elements are those within `total`, for
  `T` not variably modified. A variably modified `T` gets `des' = none`;
- `ext' = ⟨off, size T, n⟩`. For a run-time length, `n` and `size T` come
  from the saved bounds, as `vlaExact` gives them today. For an
  incomplete array, `n` is the number of elements within the bound.

**`&` and `*`** change nothing (`Red.addrOf`, `Red.deref`). So `&s.data`
for a flexible member `data` is a pointer to the member object, an array
of one, and `*p` for `int (*p)[] = &s.data` decays because the pointer
has an element at its offset even when the member is empty (#300, #783,
c17-153; section 9).

### 3.3 Arithmetic

`Mem.PtrAdd` on `.blk b off s` with byte offset `k`: the result
`off + k` must lie within `bound s`, one past the end included
(6.5.6p8). `s` is kept, and the designated element follows the offset.
An ambiguous pointer has `Sub.whole` (it comes from `IntToPtr`); its
`ambUp` and `ambDown` results are `Sub.whole` too.

### 3.4 Accesses

`Mem.Resolve` of `n ≥ 1` bytes at `off`: `[off, off + n) ⊆ bound s`. So
a pointer one past its array is never dereferenced (6.5.6p8). The other
checks are unchanged. A zero-byte request (the memcpy of 0 bytes,
`ZeroArg`) keeps accepting a pointer one past its bound. An access
through a narrowed pointer is always of its designated element's type or
of a qualified version of it: every other pointee type comes from a
conversion, which widens (section 3.5). So an access never straddles two
elements.

### 3.5 Conversions (6.3.2.3p1, p2, p7)

`Conv.ptrToPtr`, `Conv.castPtr` and the implicit qualifier conversions,
from `S *` to `T *`, on `.blk b off s`, give `Sub.conv tables S T s off`:

1. **Qualifiers only, or a compatible type** (6.3.2.3p2; `castPtr`,
   `addsQuals`, and a conversion that drops qualifiers): `s` is kept. So
   `(int *)&u.v` still designates the volatile `u.v`.
2. **To a character type or `void`** (6.3.2.3p1, p7): `⟨none, s.des⟩`.
   The bounds widen to the whole block and the designation is kept. This
   is docs/C-SEMANTICS.md's existing reading that a character view
   reaches the whole object, so that `memcpy(d, a, sizeof a)` works
   (section 3.7).
3. **To another type.** The conversion first tries to *re-designate*
   along the same-address chain of `s.des`'s root:
   - upward, to an enclosing structure or union whose initial member,
     or a union whose member, is at `off` (6.7.2.1p15, p16);
   - downward, to the initial member of a structure designated at `off`,
     or a union's member, of type `T`;
   - to an array at `off` whose element type is `T` (`elems := true`).

   If one is found, `des'` is it. The bounds are restored to
   `ofDes des'` only when `des'` is a designation `s` already had, or an
   upward one (the enclosing object contains the old bound). Otherwise
   `ext' = none`. If none is found, `⟨none, s.des⟩`: the bounds widen and
   the designation is kept for qualifiers and repr, but it no longer
   matches the pointee type *(ruling Q1, Q2)*.

   Consequences:
   - `(union U *)&g.i` designates `g`, and `->c` designates `g.c`;
     `Slice.checkBackCast`'s case is exact (6.7.2.1p16).
   - `(int *)(void *)&a[1]` designates `a` again, bounded by it
     (6.3.2.3p1: the result compares equal to the original pointer).
   - expat's `((const struct normal_encoding *)enc)->type[i]`, with `enc`
     pointing to the initial member of a `struct normal_encoding`,
     designates its `type` array, declared when the object is.

   The alignment check of `ptrToPtr` is unchanged. Its `fromVoidPtr`
   exemption (c17-4) stays; section 4.3 says why.

`Conv.intToPtr` and `Mem.IntToPtr` give `Sub.whole` (a `.blk` result) or
`.amb`. `Conv.ptrToInt` ignores `sub`.

### 3.6 Bytes, memory and the environment

- A pointer stored whole keeps its `Sub`: its fragments carry the `Ptr`,
  and `Decode.ptrWhole` gives it back. So does `memcpy`, which copies the
  fragments. A member reached through a loaded pointer is therefore
  designated (c17-100).
- A byte-wise copy through character reads exposes the fragments and
  reads integers (`Decode.int`, `ExposeFrags`). Reloading them as a
  pointer goes through `IntToPtr` (`Decode.ptrInts`), so the result has
  `Sub.whole`. This is the byte round trip.
- **The environment.** `OfAbi.ptr` and pointer bytes the environment
  writes decode as `Sub.whole`. `ToAbi` and the environment's reads of
  fragments see `Ptr.loc` only.
- `Mem.norm` gives `Sub.whole` when it resolves an ambiguity.
  `Mem.commit` is unchanged.

### 3.7 `memcpy(d, a, sizeof a)`

`a` (`int a[4]`) decays to `⟨⟨0, 4, 4⟩, ⟨0, 16, u, int[4], [], true⟩⟩`.
The call's conversion to `void *` (an implicit `pointerToPointer`)
widens it to `⟨none, des⟩`. `Red.memcpy` resolves 16 bytes within the
whole block, which is defined. The same holds for `memset(&s, 0, sizeof
s)`, `memcpy(&s.a, src, sizeof s)` and `qsort`'s byte swaps: the
character view reaches the block, as today. Copies stay judged by the
kept designation for qualifiers (section 5).

### 3.8 One past the end, flexible array members, zero-length arrays

- One past: `off = lo + len * esz` is a valid result of arithmetic and of
  `&a[n]` (6.5.3.2p3), and it compares equal to the start of the next
  object. It cannot be dereferenced (3.4), selected through (3.2), or
  decayed (3.2).
- Flexible array members (6.7.2.1p18): the extent runs from the member's
  offset to the enclosing bound, in whole elements. For a structure in
  untyped storage (`malloc`), the enclosing bound is the block, so
  `p->a[k]` is bounded by the allocation. An empty member has `len = 0`.
  Its decay is defined (an element of the one-element view at its start),
  its elements are not accessible, and `p->a + 1` is undefined.
- GNU zero-length arrays and C90-style trailing arrays (`int data[1]`):
  see Q3. With `flexArrays = 0` (GCC's default `-fstrict-flex-arrays=0`),
  every trailing array member of a structure gets a flexible member's
  extent. Its declared length is not a bound.

## 4. Every C17 rule this changes

The obligation is decision 72 plus C17-PROFILE section 9's *Retiring a
more-defined entry*. Every new `wrong` execution either has a `wrong`
counterpart today, or carries the retired entry's C17 clause and anchor
from the table below. Anything else is a stop. Every newly defined
execution is defined in C17, or has a *More defined than C17* entry
naming what it forbids.

### 4.1 New undefined behaviour, with citations

| # | Case | Example | C17 | Entry retired (part) |
|---|---|---|---|---|
| N1 | arithmetic past a member array or a row, beyond one past | `s.a + 3` for `int a[2]`; `a[0] + 4` for `int a[2][3]` | 6.5.6p8, J.2 | c17-14 (formation), c17-98, c17-104 (rows) |
| N2 | access at one past, or beyond, a member array, row or non-array member | `s.a[2]`, `a[0][3]`, `(&s.x)[1]`, `((s.b = 2) != 0) + s.a[4]` | 6.5.6p8 (no `*` of one past), J.2 | c17-98, c17-104 |
| N3 | member selection through a pointer one past its array, or with the structure overrunning its bound | `(&arr[3])->m` for `struct S arr[3]` inside a larger object | 6.5.2.3p4, 6.5.6p8 | (block-level today) |
| N4 | decay of an array designator one past its array, or overrunning its bound | `a2[2]` (so `&a2[2][0]`) for a member `int a2[2][3]`; `*(&a + 1)` | 6.5.6p8, 6.5.3.2p4, 6.3.2.1p3 | c17-104 (decay), c17-160 if #885 has landed |
| N5 | a round trip back to the designated type is bounded again | `((int *)(void *)&s.a[1])[5]` | 6.3.2.3p1, p7; 6.5.6p8 | c17-14 (for that pointer) |
| N6 | a byte read through a pointer into an `int x` reached as a structure member, unsequenced with a store to `x` | `(x = 1) + p->c`, with `p` loaded and pointing to `x` | 6.5.2.3p4, 6.5p2 | c17-100 |
| N7 | modifying a `const` member through a designation that keeps it | `*(int *)&u.x = 1`, `memcpy((void *)&u.x, &v, sizeof u.x)` for `union { const int x; int y; }` | 6.7.3p6 | c17-6, c17-7, c17-15 (designated cases) |
| N8 | a non-volatile access to a volatile object whose designation was kept | `int *p = (int *)&u.v; *p` | 6.7.3p7 (N1570's p6) | C17-PROFILE 4.3's "designation lost" case |
| N9 | the decay of an ambiguous pointer commits it, so the lower block is no longer reachable | `*p - 1` after `*p` decays to `b`'s array | 6.5.3.2p4, 6.5.6p8 | c17-108 |
| N10 | a representation byte access unsequenced with a bit-field access whose bits that byte holds, one of them a write (Q9) | `(s.f = 1) + *(unsigned char *)&s` | 6.5p2, with the reading of `(x = 1) + *(unsigned char *)&x` | #217's interim rule |

For each row, the PR that adds it lists the fixture showing today's
defined step and its flip, and gives the mutant that restores the old
premise.

### 4.2 Newly defined, where today is undefined (less defined than C17)

| # | Case | C17 | Today |
|---|---|---|---|
| D1 | a byte member, or a byte element of a member array, reached through a pointer, unsequenced with an overlapping wider member | 6.5p2, 6.2.5p20 | *A byte member reached through a pointer*, kept out by `slice.union-addr` |
| D2 | the syntactic forms `lvRepr` flags conservatively: `*(k ? &g.c : q)`, `*(&g.c + (1 - 1))`, and the conversion back to an enclosing union `((union u *)&g.i)->c` | 6.5.15p4, 6.5.6p8, 6.7.2.1p16 | *The classification is syntactic and conservative*, `Slice.checkBackCast` |
| D3 | distinct members of a union with the same size and offset, both designated and declared | 6.2.5p20, 6.5p2 | *Union members of the same size at the same offset*, `slice.union-unseq` |
| D4 | the decay of an empty flexible array member through a pointer | 6.7.2.1p18 | c17-153 (#783), #300 |
| D5 | a member through a cast in declared storage, where the declared type has a scalar of the accessed type there | 6.5.2.3p4 | ledger 182:a's C1 already makes it defined; kept |

### 4.3 What stays as it is

- **More-defined entries kept**, now scoped to the pointers that are not
  designated:
  - c17-14's character view of the whole block, and its subtraction and
    relational parts (Q4);
  - c17-104's decay of a widened pointer at an offset where no array
    starts;
  - c17-98 for trailing arrays under `flexArrays = 0` (Q3);
  - c17-4 (conversion from `void *` is not aligned-checked). 6.3.2.3p7
    applies whatever the history, and an `.addr` pointer has no `Sub` to
    consult, so the designation does not help. The audit's "`void *`
    round trip loses its type" is fixed for bounds (N5) and designation
    (section 5), not for alignment;
  - the "every leaf" qualifier fallbacks where no declared designation
    exists (section 5).
- **Less defined than today?** Only the rows of 4.1, each a C17
  undefined behaviour. Everything else is equally or more defined: a
  widened or whole pointer is bounded by the block, as today. A member
  selection through a cast is bounded by the widened bound, as today
  (Q5). A byte access is a representation access exactly where it is
  today or less often (section 5.1).

## 5. Unsequenced accesses and the attribute checks, by designation

### 5.1 `Touch`

`Touch.repr : Bool` (from `lvRepr`) is replaced by what the access
designates, computed at the access from the pointer's `Sub` and the
block:

```lean
inductive TObj where
  | decl (path : List SubobjectStep)  -- the declared scalar at `path` of `Block.ty` (block-unit indices)
  | named                             -- a designated scalar of the access type, declared path unknown
  | repr                              -- the representation of whatever object the bytes belong to
```

For an access of `n` bytes at `off` through `.blk b off s`:
- `s.des = some d`, and `d` designates at `off` a scalar of the access's
  size (an element when `elems`, or the object at `path`): `decl path₀`
  if `Des.Decl blk d path₀`; otherwise `named`, except in a declared
  block whose type has no scalar of the accessed type at `off`, which is
  `repr`. That last test is ledger 182:a's declared-type test, now
  applied only where the designation is not declared, and its `SubAt`
  lemmas carry over (Q5);
- `s.des = some d`, and the access is a byte of a larger designated
  object (`*(unsigned char *)&u.i`): `repr`;
- `s.des = none`: `repr` (as `*p` of an unknown `p` today).

`Touch.Same` keeps today's clauses, with `x.repr` read as `x.obj =
.repr`, and gains one exception: two `decl` touches whose paths diverge
at a union's member step are different objects (6.2.5p20; D3). Paths
diverging elsewhere designate disjoint bytes, which the existing clauses
already separate. A representation byte conflicts with a bit-field
touch (#217's bit-level footprints) whose bits it holds, when one writes
(N10). `TouchKind` (whole and part of a complex object) is unchanged:
the path vocabulary gets no complex-part step, so a part designates its
whole complex object (C17-PROFILE section 4.3).

`lvRepr`, `memberBaseCast`, `ptrCast`, `ptrCastBase`, `elemRepr`,
`elemReprBase`, `arrRepr` and `arrReprBase` are deleted. So are ledger
182:a's C1 trigger and the asm item's `repr := lvRepr e`. Their 69
trusted and 106 proof uses go (section 10). `isMemberLv` and `isPartLv`
stay: they are about alignment and complex parts, not designation.

### 5.2 Volatility (PR 3d) and writability (PR 3c)

PR 3d judges an aggregate access by the designated object's qualifiers
where the expression still names it (`namedObj`, `ptrObj`, `addrObj`:
#162's syntactic recovery). With the designation lost, it judges over
the typed `Sub` candidates (`VolAggAt`), and it is undefined only when
every candidate is volatile. PR 3c's `WritableAt` asks every leaf of each
bit written. With `Sub`:

- **Declared designation**: exact. A scalar access's volatility and
  constness are those of the designated scalar's inherited qualifiers,
  that is, its `Sub` witness's `q` in `Block.ty`. An aggregate access's
  are those of the designated aggregate, plus the leaves beneath it for
  a byte copy over it. `VolTouch`, `VolTouchAgg`, `BFTouch` and the
  store's `WritableAt` read the designation instead of `namedObj`. The
  syntactic recovery (`namedObj`, `ptrObj`, `parentObj`,
  `firstMemberObj`, `subscriptObj`, `addrObj` and their helpers, about
  600 trusted lines) is deleted.
- **Any other designation, or none**: 3c's every-leaf `WritableAt` and
  3d's `VolatileAt` and `VolAggAt` candidates stay as they are, as the
  fallback. So `sub` replaces candidate-guessing wherever the designation
  is declared: named objects and everything reached from them by member
  selection, subscripts, decays, qualification conversions, the p15/p16
  conversions, and whole-pointer copies through memory. It cannot
  replace it for pointers from integers, bytes, the environment or
  untyped storage, nor after a conversion that found no matching
  subobject.
- A representation access (`TObj.repr`) is judged by its bytes
  (`VolatileAt`, `WritableAt` per bit), as #162 and 3c judge bytes today.
- C17-PROFILE section 8's remaining whole-object cases stay open and
  named: a byte copy over a union whose writable witnesses come from an
  alternative other than the one last stored, and a structure's copy over
  a `const` flexible element.

This is why the work waits for 3d. 3d rewrites the same `VolTouch` users
and allocation premises; doing 52 first would repair them twice.

## 6. Optimiser payoff, and what the IR needs

What the semantics licenses, once the IR's block semantics checks the
bounds:
- **Field-sensitive alias analysis.** An access through `p` touches only
  `bound p.sub`. Two accesses through pointers with disjoint bounds in
  one block, or into different blocks, do not alias. So `s.a[i]` does not
  alias `s.b` (N1, N2): an out-of-bounds index is a `wrong` source run,
  which the pass may assume away.
- **SROA.** A slot whose address reaches only narrowed member pointers
  that are never widened (never converted to a character, `void *` or
  integer type, never passed to the environment) can be split into one
  slot per member. The pass relates `(slot, member)` to the new slots,
  and the bounds guarantee that no access crosses a member.
- **DSE and LICM across member stores** use the same disjointness.
- **`__builtin_object_size(p, type)`.** `Red.objectSize` today gives only
  GCC's unknown answer. With `Sub` it allows a set of answers. For types
  0 and 1: unknown, or any `v ≥ R`. For types 2 and 3: any `v ≤ R`. Here
  `R` is the bytes from `off` to the end of the block (type 0, 2), or to
  the end of the closest designated subobject containing `off` (type 1,
  3; GCC's "closest surrounding subobject"; trailing arrays as Q3).
  Operands with side effects keep only the unknown answer (GCC's rule).
  The PR that does this states how the operand's value is obtained
  without its accesses entering the footprint.
  `__memcpy_chk` and the other checking contracts then trap only where
  C17 is already undefined. This is what `_FORTIFY_SOURCE` needs (PLAN.md,
  *Hardening*; the intake refuses the builtin until then).

What the IR needs (section 7 gives the proofs):
1. The pointer-producing instructions compute `Sub` with the shared
   functions:
   - `ptrAdd`'s `whole : Option Nat` becomes `nar : Narrow` (member or
     decay, with the static data `Sub.member` and `Sub.decay` take);
   - a pointer-conversion instruction `ptrConv x p (cv : ConvSub)`
     replaces the plain copy a conversion lowers to today;
   - slot and symbol addresses get their roots (`SlotDecl.type`, 3b).

   `Func.tables` (3b) supplies the tables.
2. The IR's block semantics checks the bounds when a pass needs them (PR
   S7), not before. An IR that checks less than C is still refined by
   the lowering.
3. A pointer-fact analysis over temporaries (an abstract `Sub` per
   temporary) and the passes that use it are milestone-8 pass PRs
   (docs/design/OPT.md section 3), outside this task.
4. The flat side (`Cfg/Flat.lean`, `Mx`): `nar` and `ptrConv` are moves.

## 7. The lowering, the bridge, and the compiler's proofs

**Lowering (C → `Lc` → `Cfg`).** The IR reproduces every `Sub` C
computes, so `MemEq` stays an equality *(ruling Q6)*. The
obligations:
- for each lowered member, decay, conversion and root, the IR
  annotation equals the one C's rule applies, a lemma of the lowering's
  tables (`Lower.narrowOf_eq`);
- C's new premises are restrictions. Where one fails, C has a `RedUB`
  rule, so C goes `wrong` and the backward simulation's `SilentBad`
  branch applies. The C semantics' progress invariant (`SInvAt`) needs
  the new `RedUB` rules so that C is never stuck there.

**The bridge (`Cfg` blocks → flat).** `sub` is erased in the target:
- `PtrTgt ta m (.blk b off s) t` does not mention `s`, and
  `ByteRel (.frag p j)` goes through `PtrTgt`, so `MemInv` is unchanged
  in substance (pattern edits only);
- **simulation obligation**: for every flat step of a `nar` or `ptrConv`
  instruction (a move, address unchanged), the block step exists or the
  block side is `wrong`. Its result's `Ptr.loc` is the input's plus the
  constant offset, so `PtrTgt` relates it to the same target value. For
  every block rule with a `Sub` premise (bounds), failure is `wrong` on
  the block side (the IR's `Undef` cases), never stuck;
- `Sub` changes no observable value except `__builtin_object_size`'s
  answer (section 6), so the trace relation is untouched. Pointer
  equality, `ptrToInt` and the ABI read only `Ptr.loc`.

`Correctness.lean`'s text is unchanged (section 2.2). `Refines`,
`RefinesAt` and the TRUST premises are not touched.

## 8. The migration

`Ptr.blk` has about 3,400 uses outside the spike today (`\.blk\b`
in `.lean` files):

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

**No default argument.** `| blk (b off) (sub : Sub := .whole)` would let
terms like `.blk b 0` elaborate unchanged. But in a proposition, `p ≠
.blk b o` would then silently mean `p ≠ .blk b o .whole` (checked on the
pinned toolchain: the default is filled in, and the display hides it).
That would weaken every trusted premise of the form `∀ b o, p ≠ .blk b o`
(`PtrEq.known`, `PtrEq.unknownNe`) without an error. So the field has no
default, and every site is touched once, mechanically.

**The subsingleton stage.** PR S1 adds the field while `Sub` has no
fields (`structure Sub` with `Sub.whole := ⟨⟩`), so the change cannot
alter any behaviour:
- terms become `.blk b off .whole`;
- patterns become `.blk b off _`;
- trusted propositions quantify over the sub (`∀ b o s, p ≠ .blk b o
  s`), never pin `.whole` unless the rule builds a pointer.

PR S2a then adds `Sub`'s fields. Only the code that inspects or builds a
`Sub` changes: patterns `_` and the definition of `Sub.whole` stay
valid. The checker flags nothing silently, because `Sub` is a structure,
not a match target.

### 8.1 PR sequence

All of these come after 3d has merged (section 10.1). Each trusted diff
goes to the coordinator as a comment-stripped token diff before pushing.

| PR | Content | Trusted | Untrusted | Size |
|---|---|---|---|---|
| S0 | `C/Ptr.lean`: `Ptr`, `AByte`, `BlockId`, `PlaceCon` copied from the spike and used by C; spike untouched; TRUST.md | ~180 added, ~20 changed | ~50 qualification edits | S |
| S1 | `Loc`; `PlaceCon` over `Loc`; `Sub` as a subsingleton; `Ptr.blk b off sub`; every site, mechanically | ~150 | ~3,300 mechanical | M (mechanical) |
| S2a | `Extent`, `Des`, `Sub.root`, `Sub.member`, `Sub.decay`, `Sub.conv`; roots, narrowing, widening and re-designation; the commits (designator-commit, arraydecay-commit, N9); no check reads `Sub` yet, so nothing becomes more or less defined except N9; IR annotations and the lowering's equality lemmas | ~400 | ~2,000 (lowering, IR, bridge patterns) | L |
| S2b | the bounds: `PtrAdd`, `Resolve`, member, decay, with their `RedUB` rules (N1-N5); flexible and trailing arrays (Q3, `Profile.flexArrays`); the C-SEMANTICS retirements; the fixtures and mutants | ~120 | ~600 (C progress, fixtures) | M |
| S3 | `TObj`, `Touch.Same` by designation, the bit-field conflict (N6, N10, D1-D3); `lvRepr` and its family deleted, 182:a's C1 subsumed | ~80 added, ~200 deleted | ~400 | M |
| S4 | the qualifier checks by designation (N7, N8); the `namedObj` family deleted | ~100 added, ~600 deleted | ~800 | M-L |
| S5 | `__builtin_object_size` answers; the IR instruction | ~60 | ~300 | M |
| S6 | intake: lift `slice.union-addr` and `slice.union-unseq`, widen `checkBackCast`'s list, flexible-array structures (`Slice.compShallowOk`), lift C2's member-chain `slice.pun` where designated | Slice only | tests | M, several PRs |
| S7 | the IR's block semantics checks the bounds (for the first pass that uses them) | — | IR | M |

S2a and S2b are split so that the representation, with all of its proof
repair, lands with no change in definedness. The new undefined behaviour
then lands in one small trusted PR, scoped to its entries, as section 9
of C17-PROFILE asks for a retirement.

## 9. The items this replaces

| Item | Lands in | How |
|---|---|---|
| subobject-ptr-bounds (#192) | S2b | N1, N2: bounds by the array (section 3.3, 3.4); c17-14 and c17-98 partly retired |
| fam-ptr-decay (#157, #300) | S2a/S2b | the decay asks for an element at the offset, not one row's bytes (section 3.2); D4 |
| fam-decay (#173, #300) | S2b | the member's decay asks nothing beyond the pointer's element; `decayExtent`'s `.member` case goes (or #885's rule, if it has landed, is subsumed) |
| char-member-followups (#192) | S3, S6 | the enclosing-union back-cast (section 3.5, D2); members through loaded pointers (N6, c17-100); the repr tests for VolRMW's pointer variants, rewritten against `TObj`; the compound and postfix whole-expression traces, as S3's fixtures |
| designator-commit (#154) | S2a | every designation step (member, bit-field member, decay) commits an ambiguous base as `Red.member` does today (`Mem.commitAdd` by the structure's size, or `commit p true` at a decay) |
| arraydecay-commit (#181) | S2a | `Red.arrayDecay` commits an ambiguous base to the candidate `Resolve` picks (N9; c17-108) |
| #217's bit-field/character interim rule | S3 | N10 |
| #220's flexible-array layout requirement | not changed | the same-layout requirement of `CompMatch` is about cross-unit compatibility, not provenance; `Des.Decl`'s translation needs only the member correspondence |
| ledger 182:a's C1 and C2 | S3, S6 | C1's syntactic trigger goes; its declared-type test remains only for non-declared designations (section 5.1); C2's `slice.pun` lifting is widened to designated chains |

## 10. Dependencies and risks

### 10.1 Dependency on 3d

S0 onward waits for 3d to merge:
- 3d replaces `Block.volatile` in `VolTouch`, `BFTouch`, the asm
  write-back, the `va_list` accesses and the allocation premises, and
  adds `VolAggAt`. S4 rewrites the same users by designation.
- S1 touches every pointer pattern in the memory proofs that 3d is
  repairing.

C17-PROFILE's PR 4 (the `AByte` redesign) waits for S0, the separation
from the spike. S0 and S1 land right after 3d, then S2 runs in parallel with PR 4
(ruling Q8). 3c (#1008) must have merged too: S4 reads `WritableAt`.

### 10.2 Other in-flight work

- **#885** (`decayExtent` gives 0 for non-run-time arrays; c17-160).
  Either order works. S2b's decay rule subsumes it, and N4 retires c17-160
  for designated pointers.
- **Ledger 182:a's C1 and C2** (the void-ptr agent) land first. S3
  replaces C1's trigger and keeps its test (section 5.1).
- **#455** is subsumed by S3 and S6.

### 10.3 Risks

- **Real programs that rely on struct-hack trailing arrays or cross-row
  indexing.** Q3 and Q4 keep them defined by default. N1 and N2 still
  make `a[0][3]` for `int a[2][3]` undefined, as J.2's own example says.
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

  **S2b's corpus gate.** Before S2b merges, the corpus is run through
  the S2a semantics, instrumented to report every execution reaching N1
  to N5, N5 in particular. Every hit is listed in the PR and reported to
  the coordinator. If real code hits them, a Profile switch is added for
  that case (ruling Q2).
- **A wrong re-designation** (section 3.5) would be a P1: it could make a
  defined access undefined through the wrong declared member. The rule
  is restricted to C17's same-address chains, has a fixture per chain
  kind, and has mutants that drop each direction.
- **Cross-unit translation** (`Des.Decl`). Where no translation exists,
  the designation is not declared, and the fallback is today's rule.

## 11. Deferred to the implementing PRs

- The exact spelling of `Sub.ofDes`, `subAt?` and `Des.Decl`, and whether
  `Des.ty` is a `QualType` or a table index (section 2.2).
- How `Red.objectSize` reads its operand's value without accesses (S5).
- The `Narrow` and `ConvSub` payloads of the IR instructions (S2a).
- The full fixture list per row of section 4, and the mutants.
- Variably modified elements: bounds without a designation (section 3.2)
  until VLA admission (#873) revisits it.

## 12. Rulings

Ruled by the coordinator, 2026-12-21:

- Q1. A conversion to another non-character, non-void pointee type
  widens to the whole block and keeps the designation. c17-14 stays,
  named, for punned pointers.
- Q2. Re-designation along the 6.7.2.1p15/p16 chain and on a round trip
  back to the designated type. Each new undefined behaviour is listed
  with its C17 citation (section 4.1). Before Phase 2, the tracker corpus
  is measured for programs that would newly hit it. If real code does, a
  Profile switch is added.
- Q3. `Profile.flexArrays`, with GCC's levels 0 to 3 and default 0.
- Q4. Subtraction and relational comparison stay block-level, as named
  more-defined entries.
- Q5. A member selected through a pointer whose designation has no such
  structure stays defined, bounded by the pointer's bound. 182:a's test
  decides repr.
- Q6. The IR reproduces `Sub`, and `MemEq` stays an equality.
- Q7. `PlaceCon` is over a sub-free `Loc`, so Correctness.lean's text
  stays byte-identical. If that proves impossible, the work stops and
  the question goes to Kim.
- Q8. S0 and S1 come right after 3d, then S2 in parallel with PR 4.
- Q9. C17-PROFILE section 8's byte versus bit-field conflict (6.5p2)
  lands in the Touch PR (S3).
