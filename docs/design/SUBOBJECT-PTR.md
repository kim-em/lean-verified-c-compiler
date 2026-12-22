# Pointers that carry the subobject they designate: design

Status: **design note** for decision 52:b (2026-12-17; staffed 2026-12-21
under ledger 182:a). It adds no Lean code. It fixes the representation of
a pointer's subobject provenance, the rules that narrow and widen it,
every C17 rule whose modelling changes, the order of the migration and
the obligation of each PR. Details are left to each PR (section 11). The
implementation starts only after docs/design/C17-PROFILE.md's PR 3d has
merged and this note is approved (section 10.1). Amended for ledger
188 block G, option a (2026-12-21): bounds narrow only with a positive
array-object witness (section 3, *Positive witnesses*), and come back
only from identity evidence on an exact `void *` round trip within one
full expression (section 3.5, *Identity evidence*, as narrowed at the
round-36 checkpoint); section 12 lists what that supersedes.

Inputs:
- `.decisions/resolved/52-subobject-provenance.md` and the design audit
  of 2026-12-17, section P2 (`.decisions/design-audit-2026-12-17.md`);
- ledger 182:a, the interim declared-type member rule for expat (C1 in
  `Expr.lean`, C2 in `Slice.lean`). This design keeps C1 as the
  fallback classification for touches without declared paths (section
  5.1); C2's intake lift is #1067;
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
Follow-ups filed: #1040 (designation-aware `ZeroDst`, c17-7), #1041
(designating static and thread-local initialisers), #1078 (deleting
3d's syntactic qualifier recovery, a non-goal here, ruling Q-C), #1093
(the bit-field designator's commit, ruling Q-J), #1094
(declared-root precision for whole bases, ruling Q-K) and #1095 (the
owner of a character byte that leaves its designation, ruling Q-L).

Queued items this replaces, not to be done separately (section 9):
subobject-ptr-bounds, fam-ptr-decay, fam-decay, char-member-followups,
designator-commit, arraydecay-commit. Section 9 also covers #217's interim
bit-field/character rule and #220's flexible-array layout requirement.

**Rulings.** On 2026-12-21 the coordinator ruled on the design
questions Q1 to Q9 and on the round-1 questions R1 to R6. After review
rounds 2 to 4 it ruled on further questions, listed by round as R2.x,
R3.x and R4.x, and on later rounds' questions, listed after them. All of the rulings are in section 12, and the sections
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
   execution where its access overlaps another, unsequenced, and the
   fallback classifier makes the pair conflict; a foreign pointer alone
   is not `wrong`. Section 4.2's "Today" column gives which applies to each
   of D1 to D3 and D5. Separately, an empty
   flexible array member's decay through a pointer from foreign code is
   `wrong` when the legacy probe asks a row's bytes that the selected
   block does not have (c17-153); #885, which S2b requires, already
   accepts the fixed-row routes, and the run-time-row ones stay under
   its VLA entry.
2. **Missing undefined behaviour** (more defined than C17). Row bounds,
   member-array bounds, decays of non-existent arrays, members through
   loaded pointers (c17-14, c17-17, c17-98, c17-100, c17-104, c17-108,
   and c17-160, which #885 adds before S2b, section 10.2), and qualifier checks that fall back to "every leaf"
   (C17-PROFILE section 4.3; c17-6, c17-15; this design narrows the
   qualifier part to ordinary accesses, section 5.2).
3. **Blocked optimisations.** Field-sensitive alias analysis, SROA of
   aggregates whose address escapes only into member pointers, and a
   subobject-precise `__builtin_object_size`. The first two are PLAN.md's
   *Optimisations* entry for provenance-based alias analysis and scalar
   replacement; the object size has moved to #1066 and is not part of
   this design.

There is also about 750 lines of trusted syntactic designation recovery:
`lvRepr`, `memberBaseCast`, `ptrCast`, `elemRepr`, `arrRepr` and their
bases (Expr.lean 108-257), and `namedObj`, `ptrObj`, `parentObj`,
`firstMemberObj` and `subscriptObj` behind `VolTouch` (Expr.lean
2700-3330). It exists only because pointers do not record what they
designate. It is conservative wherever a pointer passes through memory,
and it is the main source of the intake refusals above. This design
keeps both families: the `namedObj` family stays as 3d's check, a
conjunct beside the designation's (S4, ruling Q-C), and its deletion is
#1078; the `lvRepr` family stays as the classifier for touches without
declared paths (section 5.1).

## 2. Representation

### 2.1 Where the types live

Three modules, so that no import cycle arises:

- `VerifiedCCSpec/C/Ptr.lean` (trusted, data only): `BlockId`, `Loc`,
  `Bound`, `ArrPol`, `Des`, `Ev`, `PtrSub`, `Ptr`, `Ptr.loc`, `AByte`, `PlaceCon`. It
  imports only the frontend's `QualType` and `SubobjectStep`. `C/Mem.lean`
  imports it and drops `export VerifiedCC.Spike (BlockId Ptr AByte
  PlaceCon)`. The bounds and access checks of the memory relations read only
  `Bound` (sections 3.3, 3.4); in reassembly (`wholePtr`),
  location and fragment index decide eligibility, and agreement of the
  metadata decides what is kept (section 3.6).
- `VerifiedCCSpec/C/PtrSub.lean` (trusted): the constructors shared by C
  and the IR (`PtrSub.root`, `PtrSub.member`, `PtrSub.decay`,
  `PtrSub.conv`, `Des.resolve`, `Des.boundOf`). They import `Layout.lean`
  and `Ptr.lean`, and take everything else as explicit arguments, in
  the context record `PCtx` of section 3: the unit tables, the block
  size, the per-unit `flexArrays` levels, the unit correspondence of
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
layout relation `Sub O n path o t q` (`Layout.lean`). That relation
keeps its role. S2a adds its policy argument and `trailElem`, and under
the empty policy it has exactly its existing witnesses.

```lean
/-- Where a pointer is, without its subobject: what placements, recorded
comparisons, the environment and the flat memory see. Today's `Ptr`. -/
inductive Loc where
  | blk (b : BlockId) (off : Nat)
  | addr (a : BitVec 64)
  | amb (b₁ b₂ : BlockId) (i : Nat)

/-- The bytes `[lo, hi)` of its block that a pointer may range over.
Arithmetic stays within `[lo, hi]` (one past included, C17 6.5.6p8), and
an access within `[lo, hi)`. -/
structure Bound where
  lo : Nat
  hi : Nat

/-- How an lvalue chain designated an object: a root view (an object of
type `ty`, in unit `unit`'s tables, at byte `at` of the block, whose
storage ends at byte `lim`), and the path from it (the frontend's
`SubobjectStep`s, outermost first, in `unit`'s indices). `elems`: the
pointer ranges over the elements of the array at `path` (after a
decay), rather than designating the object at `path`. `chr`: the
pointer took a character view since a constructor last reset it (member
selection and a decay that builds a new designation set `chr := false`,
bounded or widened alike; decay cases (b) and (c) that return the
incoming designation keep it, section 3.2), by a
conversion to a character type (case 1, section 3.5) or a character
reload's reinterpretation (section 3.6); with ruling R1 it is part of the
metadata that a widened pointer's later conversions and reloads must
agree on, and it does not itself stop a restoration: case 1 clears the
evidence, so no later conversion bounds that value again (a later
constructor, or a load of a separately stored bounded pointer, can
give a bounded pointer again). `top`: the bound of the
root view itself (section 3): the object's range for a root of section
3.1, the base's bound for a fresh root; `none` is the whole block.
`part`: the pointer was formed by `__real__` or `__imag__`
(`Red.complexPartLoc`, section 3.2). `fresh`: the root is a view that
member selection, decay or a complex part's formation (`&__imag__ *p`)
made through a base whose designation did not resolve, or resolved but
whose member step could not be translated into the designation's unit
(section 3.2), not an object, so no bound is computed from it:
every bound derived from it is `top` (section 3, *Positive
witnesses*). `flex`: for each array step on `path`, its position and
the selecting declaration's length policy (`.fixed n`, an array of `n`
elements that is not flexible-like, or `.flexLike n?`, flexible-like
with its declared length if any), each decided by the unit that
appended the step
(section 3, *The bound of a resolved object*; ruling on #1254). The
positional constructors below write the other fields: every
positional `Des` term displayed in this document abbreviates the
named-field term and omits `flex`, its last field, which is `[]` for a
root (section 3.7's root array included) and, for a constructor that
appends an array step (a member selection of an array, section 3.2),
the kept records with that step's record appended. -/
structure Des where
  at : Nat
  lim : Nat
  unit : Nat
  ty : QualType
  path : List SubobjectStep
  elems : Bool
  chr : Bool
  top : Option Bound
  part : Bool
  fresh : Bool
  flex : List (Nat × ArrPol)   -- ArrPol := .fixed (n : Nat) | .flexLike (n : Option Nat)

/-- Identity evidence (section 3.5, *Identity evidence*): what a
pointer was just before a conversion to a `void` pointer type widened
it: its pointee type `ty` (in the tables of the unit the full
expression acts in, with its evaluated dimension vector `dims`), its
bound and its designation. It lives only
on a value of `void` pointer type within one full expression: a
conversion from that `void` pointer type back to a type that matches
`ty` restores `bound` and `des` together, with `part := false` in the
restored designation (section 3.5, case 4's first branch); conversions between `void` pointer types, any qualifiers, and
the value moves section 3.5 lists keep it; every other step clears it. -/
structure Ev where
  ty : QualType
  dims : List (Option Nat)
  bound : Bound
  des : Option Des

/-- The subobject part of a pointer's provenance. `bound = none`: the
bound is the whole block. `des = none`: no designation is known.
`ev`: identity evidence, set only on a widened pointer. -/
structure PtrSub where
  bound : Option Bound
  des : Option Des
  ev : Option Ev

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
| `none` | `none` | the whole block, nothing designated | an integer round trip or one through integer-valued character bytes (section 3.6), the environment, `malloc`, a static or thread-local initialiser (R5), an array of zero-size elements (section 3.8) |
| `some r` | `some d` | an enforced range `r` and a designation `d`; when `d` is not fresh, `r` is the range of the array or object `d` gives the bound by (`PtrSub.Coherent` below), and a fresh `d` (case (b) of section 3.2) keeps its base's range | the roots, member selection and decay through a bounded base, a bounded pointer's upward conversion along 6.7.2.1p15, p16, and an exact round trip, by its identity evidence (section 3.5) |
| `none` | `some d` | widened, designation kept | a conversion to a character type or `void *` (R1), or to another type that is not along the designation (Q1), or upward from a widened pointer or through an array's element 0, and every case 2 conversion of a widened pointer (section 3.5); a member selection or decay through a widened base whose designation resolves (the resolved designation is kept: ledger 188 G a); a member selection through a whole base, or a member selection or decay through a widened base whose designation does not resolve, which makes a fresh root (an *unbounded* designation, `top = none`, section 3; ruling Q-K); the decay of a whole base with no designation is case (c)'s and stays in the first row |

The first two combinations have `ev = none`. A widened pointer has
identity evidence only as the value of a conversion of a bounded object
pointer to a `void` pointer type, moved since then only by conversions
between `void` pointer types and by the value moves of section 3.5
within the same full expression; a store, and so every load, clears it.

No rule makes a bound without a designation (`bound = some r` with
`des = none`). The untrusted invariant `PtrSub.Coherent` constrains only
an enforced bound: when `bound = some r`, exactly one of three
disjoint cases holds, for the object `R` the designation `d` gives the
bound by: for a fresh `d`, `d.top = some r`; for a non-fresh `d` in
object mode (a part included, whose `R` is the complex object), `some r
= Des.boundOf d R`, the arithmetic range of a pointer to `R`; for a
non-fresh `d` in elements mode, `some r = Des.extentOf d R` for the array `R` at `path`, its own extent (section
3.2, case (a)); both with the flexible extent of `Des.flexEnd`. A
pointer with `bound = none` may carry any designation: a widened one
(`void *p = &s.x` keeps `s.x`'s designation, whose nominal range is not
enforced), an unbounded fresh root, or a sticky one. A second untrusted
invariant, `PtrSub.EvCoherent`, constrains evidence: when `ev = some
e`, `e.des = some d'` and `⟨some e.bound, e.des, none⟩` is `Coherent` at the
pointer's block and offset (for `.amb`, at its upper interpretation),
and `bound = none`; and no stored fragment carries `ev`. S2a proves
these invariants preserved by every rule that builds or moves a
`PtrSub` (the constructors, the value moves of section 3.5, stores,
which drop `ev`, and restoration), on reachable states, in C and in the IR, so the
restored pointer of section 3.5 is coherent. The semantics is well
defined without either invariant: restoration also asks `e.des = some
_`, so a constructed `ev` without a designation restores nothing.

**Why both a bound and a designation.** C17-PROFILE section 8 already
argues the point. A bound alone does not designate: in `union { const int
c; int i; } u`, both members have one range. The designated object is
also not the bound: `&a[1]` designates `a[1]` but may move within `a`.
When the bounds widen (`void *`), the designation is kept apart, so
a character store `*(unsigned char *)(void *)&u.x = 0` is still judged
by `u.x` (section 5.2). A builtin copy keeps 3c's and 3d's checks.

**The designated object at an offset.** In elements mode (`elems`), the
object designated at `off` is the element `i` of the array at `path`, of
element size `esz > 0`, at offset `o` within the root, when
`off = at + o + i * esz` and `i` is below the array's length (for a
flexible-like array, section 3.8, the elements that fit below its
flexible endpoint `Des.flexEnd`). Its
path is `path ++ [.element i]`. The offset `at + o + n * esz` is the
array's one-past position.

**An empty flexible-like array** *(rulings R4.C and the round-11
checkpoint)*. When no element of a flexible-like array fits, 6.7.2.1p18
says, for an ISO flexible array member, that it behaves as if it had one
element (for a fixed trailing array that the profile treats as
flexible, this design applies the same reading as the profile's
extension), which may not be
accessed, and one past which no pointer may be formed. This design does
not model that element. The decay of such a member (case (a), section
3.2) gives `bound = none`, the whole block as today, and keeps the
designation (the member in elements mode, with no element). That
designation is *sticky*: member selection and decay through a pointer
carrying it give `bound = none` and keep it unchanged (no fresh root and
no member bound is made), and arithmetic and every conversion but cases
1 and 3 keep it (section 3.5); no conversion rebases it. So arithmetic, member selection, decay and
accesses through that pointer and every pointer derived from it are
judged by the block checks alone, as today. For `struct E *e =
u.in.f.a; int *q = &e->x;` in the nested-union arrangement, with storage
for a whole `struct E` in the outer union and room for no element in the
inner one, `q[1]` reads `y`'s bytes as today; S2b pins it.
So, where the block physically has the element's bytes (a structure in
an inner union inside a larger one; an allocation of `sizeof(struct S) +
1` bytes for `struct S { int n; int a[]; }`), accessing them stays
defined, and where the block has the whole element, forming a pointer
one past it stays defined too, as today: more defined
than C17, named as `c17-1037-1` (section 4.3). The precise treatment
(a marker on the pointer, its retention through member selection and
decay, the split between fit probes and accesses, and its corpus scan)
is #1061's.

Where the block does not have the element's bytes, the block checks
make member selection into it and arithmetic past the block's end
undefined, as today. Take `struct S { int n; struct E { int x, y; } a[];
} s`, of size 4 with `a` at offset 4, in its own 4-byte block:
`&s.a[0].y` and `&s.a[0].x + 1` are `wrong`, as today, although C17
permits forming them. That pre-existing less-defined case is named in
docs/C-SEMANTICS.md as [`c17-1037-2`](../C-SEMANTICS.md#c17-1037-2), landed on main with #1137, *Less defined than
C17 (6.7.2.1p18): blocking* #1061. The bridge's `PtrTgt` invariant
(`off ≤ blk.size`) is unchanged.

For an empty flexible member reached indirectly, through a stored, a
foreign or a converted pointer (`*p` for `int (*p)[] = &s.data`, a
foreign `s.rows`), and for its first row `*r` for `int (*r)[2] =
p->rows`, #885 already asks 0 bytes for a fixed row; this design keeps
that (case (a), and the sticky case (a′) with case (c)'s request),
while a run-time row still asks its run-time size (section 3.2): a
later decay of a sticky row asks case (c)'s request, and D6's
decay of an object-mode array designator asks case (a)'s zero bytes only where case (a)
applies and its designation has a `top`. S2b
keeps #885's `flex_row_decay` and `flex_row_decay_from_abi` and these
routes as regression controls. The direct formation of `p->a` and `p->rows` already
asks 0 bytes today (`decayExtent`'s incomplete-member case) and stays a
regression control.

Otherwise the
object designated is the one at `path`, at `at + o`. So the element
follows the offset, an index that comes back in bounds recovers the
element's path, and one past the end designates no object.

**Relation to `Block.ty`, `C.subobject`, `Sub` and `Leaf`.**
- A `Des` is a `Sub` witness of its own root view: `Sub O' n path o t q`,
  with `O'` the root's `ObjType` (the block's `Target`, `unit`'s tables,
  `ty`) and `n = lim - at`. C17-PROFILE's `Sub`, `Leaf`, `famElem` and
  `famElemIn` apply to the view, and S2a adds one rule for the elements
  of a flexible-like trailing array beyond its declared length (section
  3.8). Where a non-fresh designation supplies the bound, the bound and
  the layout witness use one extent for a flexible-like array
  (`Des.boundOf`, section 3). The qualifier checks take the anchor and
  its containment extent from the selection and the qualifier witnesses
  from the definition (section 3.8), which differ for a cross-unit pair
  (A `[]`, B `[1]`) and where section 5.2 drops an `objEnv` block's
  uncertain witnesses. A fresh root can give
  `trailElem` witnesses while keeping its base's range, and a widened
  pointer keeps the same witnesses with the block's range.

  Take a structure with a flexible member that is a member of a union
  with a larger alternative. Today `famElemIn` asks that the element
  fit within the size of the member structure holding it. For
  designated queries, the flexible member ranges to the end of the
  innermost union containing its structure, clipped to the root's
  `lim`. 6.7.2.1p18 leaves "the object being accessed" open there
  *(ruling R2.4)*. For `union Outer { union Inner { struct F { int n;
  int a[]; } f; int cap[2]; } in; int cap[8]; } u`, `u.in.f.a` ranges to
  the end of `u.in`, not of `u`. That is the layout endpoint; it is an
  enforced range only through a bounded, non-fresh base, and S2b's
  planned extent entry names that enforcement and pins the nested union.
  Through a widened base (`void *v = &u; union Outer *r = v;`, then
  `r->in.f.a`) the same layout witnesses hold and the access past the
  extent is K4b's later-lift obligation (section 4.3), with #1227's
  endpoint question left open.

  `famElemIn` itself is not changed. The extra elements come from the
  policy-gated rule of section 3.8 (`Sub.trailElem`, whose `FlexPolicy`
  also lists such a member), so fallback queries, which pass the empty
  policy, keep exactly today's witnesses (section 3.8).

  The function form is `C.subobject` generalised to flexible array
  members (`Layout.subAt?`, with the untrusted lemma `subAt?_sub` tying
  it to `Sub`, as 3b's lemma ties `subobject`).
- **Declared designations.** A designation is *declared* in block `blk`
  (`Des.Decl blk d`) when its root is the block's declared object:
  `blk.ty = .declared O`, `d.at = 0`, `d.lim = blk.size`, `d.ty`
  compatible with `O.type`. Declaredness is a property of the root view
  alone. The path to translate is a separate input:
  `Des.declPath blk d p` translates a path `p` of `d`'s root view from
  `d.unit`'s indices into `O.unit`'s, by the step translation of section
  3.2 (`Linked.stepMap`). Each consumer passes the path it judges, never
  `d.path` as such: the resolved object's path `R.path` for an access
  (section 5.1, cases 1 and 3), the holder's path for a character owner
  (case 2), the resolved anchor's path for S4, and for the bit-field
  designator the composite's resolved path with the field's step
  appended (section 3.2). A path is translated only with a witness in the
  root view: an addressable path needs a `Sub` witness, and a bit-field
  path (a `Sub` path to a composite followed by one `.member c i` step
  to a bit-field) needs a `Leaf.bitField` witness under that composite's
  `Sub`. So for `struct A *p = (struct A *)&u`, `d.path` names `u`, and
  the aggregate read `*p` resolves to `u.a`: the read's declared path is
  the translation of `u.a`, not of `u`, and the union-divergence test
  separates it from a write to `u.b.x` (S3's downward aggregate fixture).
  S2a pins an elements-mode designation formed in one unit over a block
  declared in another, asserting the translated element path itself. A declared designation makes the attribute checks exact
  (section 5). Any other designation (a cast root that fails that test, untyped storage, an
  environment object of `unknown` type) keeps the fallbacks. `Des.Decl`
  is how a designation becomes declared; `Block.ty` is also read, as
  today, by the qualifier fallbacks, by 182:a's declared-type test and by
  the layout attributes (`ConstAt`, `VolatileAt`, `AtomicAt`).
- `PtrSub.whole` starts with the block's bounds and no designation,
  which is what today's `Ptr.blk b off` has. A member selected through
  a whole base keeps the whole block's bound, as today, and gets a
  fresh-root designation for the attribute checks (section 3.2, ruling
  Q-K). A whole fixed-array designator's decay asks #885's 0 bytes
  (case (c), section 3.2), as main does once #885 has merged, which S2b
  requires (Q-M).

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
`Des.ty` and `Ev.ty` both become indices into a per-unit type table
(changing one alone leaves the import); PR S2a decides.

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
past, or outside the root view). Two special cases follow: the access
case and the qualifier case.
- for an access of character type, only `B` itself is a candidate for
  `Des.resolve`; S3's classification then also considers the character
  members a pointer to `B`'s start can designate (6.7.2.1p15, p16;
  section 5.1), so `*(unsigned char *)&u` for `union { unsigned i;
  unsigned char c; } u` is the member `c` there, as is `*(unsigned char
  *)(void *)&u.c`;
- conversions have no special case. Earlier drafts resolved a
  conversion at the one-past position of an array or object to that
  array or object, so that a converted one-past pointer was bounded
  again. That rule did use the incoming designation, so it told a
  designation of `s.a` at its end from one of `s.b` at the same
  address; but a surviving designation is not evidence that the value
  is the one-past pointer of `s.a` itself rather than an equal pointer
  (6.5.9p6 makes one past `s.a` and the start of `s.b` compare equal
  when no padding separates them, with p7 for a scalar member taken as
  an array of one),
  and the designation survives conversions, stores and calls that
  6.3.2.3p1, p7 say nothing about. A one-past pointer now gets its bound
  back only on an exact round trip, by its identity evidence (section
  3.5), so `(int *)(void *)(&s.a +
  1)` for `struct { int a, b, c; } s` is bounded by `s.a` (N5), and
  `(int (*)[2])(void *)(&s.a + 1)` for a member `int a[2]` followed by
  another member is bounded by `s.a` as an array of one. S2b pins the
  second with `struct { int a[2]; int tail[2]; } s`: from the converted
  one-past pointer, `- 1` returns to `&s.a`, and `+ 1` (two past `s.a`)
  is undefined, while the block-only rule accepts the same address, so
  the fixture isolates the restored bound (6.5.6p7, p8; main's
  acceptance of that formation, beyond one past `s.a` taken as an array
  of one, is section 4.3's K1d, under c17-14 as widened by ledger 194); beside it,
  `(int (*)[2])(unsigned int *)(void *)(&s.a + 1)`, through two
  intermediate types, stays widened and `+ 1` is formed;
- for the qualifier checks only (section 5.2), never for bounds or
  `Touch`, and only when no candidate matches exactly, a candidate also
  matches when its type is the signed or unsigned type corresponding to
  a type compatible with `T` (6.5p7). So `*(unsigned int *)(void *)&u.v`
  for `union { volatile int v; int i; } u` is judged by `v`, as
  `ptrObj` judges it today. For `union U { volatile int v; unsigned int
  w; } u`, `*(int *)&u` matches `v` exactly, and `w` is not considered,
  so 3d's refusal by `firstMemberObj` is kept. S4 tests the two forms
  together.

**Positive witnesses** *(ledger 188 G a, item 3)*. A rule narrows a
pointer's bound only from positive evidence that the array object it
ranges over exists: a bounded base (`s.bound = some r`) whose
designation is not fresh. The bound computed is then that of an object
the designation names: its root object, a member or element on its
path, or an object 6.7.2.1p15, p16 identify with one of them, so the
array, or the object counted as an array of one (6.5.6p7), is known to
be there. Equal addresses, a compatible type and a byte span that fits
are evidence about layout, not about which object a pointer points
into, so none of them alone narrows a bound:
- a fresh root (`d.fresh`) is a view the pointer's type imposed:
  `Des.boundOf d R = Des.extentOf d R = d.top` for every `R` of it, so
  every bound computed from it, or from a designation derived from it,
  is the bound its base had: that base's bound when the base was
  bounded, and the whole block when it was not. Whether a conversion
  keeps, widens or restores a bound is section 3.5's (a fresh view's
  `void *` widens to the block, as for any pointer).
  A fresh root with `top = none` is *unbounded* *(ruling Q-K)*: it is
  made from a base with no bound whose designation, if any, did not
  resolve (sections 3.2 and 3.8), and it gives the whole block's bound,
  as today, with only the designation recorded, for `Touch` and the
  qualifier checks;
- a widened base (`s.bound = none`) gives a widened result at member
  selection and decay, whether its designation resolves or not
  (section 3.2): the resolved designation is recorded, for `Touch` and
  the qualifier checks, and the bound stays the block's;
- a conversion bounds a pointer only by a bounded pointer's upward step
  along 6.7.2.1p15, p16, or by restoring identity evidence on an exact
  round trip (section 3.5, case 4).

The checks against a bound that exists (N1 to N4) are not narrowings:
they judge a pointer by a bound a witness gave. Every execution these
rules leave broader than a reading of C17 that would make it undefined
is disposed of in section 4.3: under c17-14's remainder, c17-17 or
c17-104 by the evidence case table's rows (K1c and K1d under c17-14 as
widened by ledger 194, K2v under c17-1084-1, K4a, k4g included, under
c17-98 and c17-14, K1e under c17-35 as extended by ledger 197, K1f under c17-14 as extended by ledger 201), or as an
obligation on an intake lift (K3, K4b, K5); section 4.3's case table is
the complete list.

**The bound of a resolved object.** Otherwise, when `R` is the root
view itself (`R.path = []`, in object mode), `Des.boundOf d R` is
`d.top`. A
declared root's `top` is its object's range. A fresh root's `top` is
the bound its base had, and every bound of a fresh root is its `top`
(above). For example, take `struct S { int x; } a[2]`
reached through a whole pointer `p`, from a static initialiser (R5) or
across the ABI. `struct S *r = (void *)&p->x` is bounded as `p` was,
by the whole block, and `(r + 1)->x` is `a[1].x` (6.7.2.1p15, 6.3.2.3p1,
6.5.6p8). S2b tests both the static-initialiser route and the ABI route.
Both start from a whole base, so S2b also pins, at the level of
`PtrSub.member` and `PtrSub.conv`, a base whose bound is a proper
sub-range of its block and whose designation does not resolve: `&p->x`
keeps exactly that bound (the fresh root's `top`), the direct
conversion `(struct S *)&p->x` keeps it too, and the conversion through
`void *` widens to the block (no identity evidence for `struct S`).
For any other `R` of a designation that is not fresh,
`Des.boundOf d R` is the range of the
innermost array of which `R` is an element (the whole array, 6.5.6p7,
p8), or of `R` itself as an array of one, clipped to the range of every
flexible-like array above it. A flexible-like array (section 3.8)
ranges up to its flexible endpoint `Des.flexEnd d p`, rounded down to
whole elements: the end of the innermost union on its path `p` in the
root view that contains it, if there is one, otherwise `d.lim` (clipped
to `d.lim` in either case). This one path-sensitive endpoint is used for
object resolution, member bounds, decay and the `trailElem` witnesses
alike (section 3.8). An array is flexible-like by the declaration of
the unit making the selection, never by the block's declared type
*(ruling on #1254, option b)*. 6.7.2.1p18 governs a `.` or `->`
selection of a flexible member, and a selection designates the member
as its unit declares it; a definition's own accesses happen in its own
unit, under its own declaration. So the policy is recorded with the
designation, step by step: `Des.flex`, for each array step on `path`,
the selecting declaration's length and whether it is flexible-like, is
decided when a constructor appends a
step (a member selection, a decay, or a resolution's rebase or fresh
root) by the acting unit's declaration of the step's base type at the
acting unit's level (`flexOf u`), and every constructor that keeps or
truncates a path keeps the records of the steps it keeps (a reload, an
argument, a conversion case 2, an upward rebase's prefix). Every
constructor that changes a path does so through one operation,
`Des.setPath u d p'`: it keeps the records of the longest common prefix
of `d.path` and `p'`, drops those of the removed suffix, and records
each array step `p'` introduces beyond that prefix by the acting unit
`u`'s declaration and level. When `u` has no usable translation for
the step (no declaration of the step's base type, or only an
incomplete one such as `struct S;`, which has no member step or length
policy to read: it knows the structure only through the designation
it was passed, as a unit that decays `*(int (*)[1])v` for a `void *v`
from `&s`), the step is recorded by the root
unit's declaration at the root unit's level (`flexOf d.unit`, through
`stepMap`), the declaration the path's indices already name; the
operation is total. S2a pins that route with the two units at
different profiles, both with no declaration and with `struct S;`. Member selection, every decay case, the
upward and reload rebases, case 4's rebase branches and the bit-field
field path all use it. So `*(int (*)[1])(void *)&s` for `struct S { int
a[1]; } s`, whose decay resolves the initial array member (6.7.2.1p15),
records `a`'s step; and a widened array-member designation rebased
upward to its root and then projected to a non-array member keeps no
record for the vanished step. S2a pins the resulting records in C and
on constructed IR, also where the pointer stays widened. The root,
`d.unit` and the translation (`stepMap`) are unchanged by `setPath`
(the path and its records change as above), so
every unit computing a bound for one designation computes the same one.
The record, not the root type's array at that path, gives the step's
length and extent wherever a length is read: member bounds, decay
(case (a)'s incomplete-array endpoint included), resolution,
containment, path validation and the bound-side `Sub.famElem` and
`trailElem` witnesses. So when B, declaring `data[]`, forms `&g` and
passes it to A, A's `p->data` records `.fixed 1` on B's incomplete
array, and `p->data[1]` is N2 at level 3, also after a store and
reload of `p`; S2b pins this B-to-A route beside the A-to-B ones
below.
So for `struct F { long n; char tag; char data[1]; }` declared in unit
A and `struct F { long n; char tag; char data[]; }` in unit B, which
defines `g` (`CompMatch` accepts the pair, 6.2.7p1, 6.7.6.2p6), at
level 3 with byte 10 inside the block: in A, `g.data + 1` is formed and
`g.data[1]` is undefined (N2, 6.5.6p8 at one past `data[1]`), and `g.data
+ 3` is undefined (N1); in B, `g.data[3]` within the flexible extent is
defined. The carried forms follow the selection, not the root: `&g`
passed from A to a prototyped `int rd(struct F *p) { return
((struct F *)(void *)p)->data[3]; }` in B, after B's `g.data[3] = 7`,
reads 7, since `->data` is B's selection, also through a stored and
reloaded `struct F *`; and `&g.data[0]` formed in A and passed to B
keeps A's `[1]` record, so B's `p[1]` through it is N2. S2b pins the
direct and carried forms in both directions, with a reload, asserting
the bounds in C and on constructed IR, and A's refusals again for an
`objEnv` `g` (no unit defines it, `owner = .env`). For `extern struct S {
int n; int a[1]; } g[2]` at level 3 with `g[1].n` initialised to 7,
main forms `g[0].a + 1` and `g[0].a[1]` reads 7 from the next structure
(block-only), and S2b refuses the read (N2, 6.5.6p8). For a padded
sole-member `extern struct T { _Alignas(8) char a[1]; } g`, 8 bytes,
whose only named member is `a` (6.7.2.1p3: it cannot be a flexible
member), main forms `g.a + 2` inside the block and S2b refuses it (N1).
S2b pins both controls with the baseline success and the new refusal,
and the second with its separate intake refusal (section 8.2). At
level 3, with `struct F { long n; char tag; char data[1]; }` declared
for an environment object whose block is 16 bytes, `g.data + 2` is
undefined (N1) under both startup choices of `objEnv`, where main forms
it and reads `g.data[2]`; S2b pins both choices. This is a change of
definedness in the safe direction under decision 72, which now matches
C17 (section 12).

The qualifier witnesses (S4) are a different question: they follow
the object's definition, not a selection (6.7.3p6, p7 speak of an
object defined with a qualified type). For an `objEnv` block, whose
definition is unknown, the *possibly flexible* arrays are those a
compatible definition could make a flexible member: the last member of
a structure with more than one named member (6.7.2.1p3, p18), the
root's structure or a structure reached from the root through union
members only, whatever trailing padding follows it (6.7.2.1p17, p18:
the padded `data` above ends at byte 10 of 16). No array whose
containing structure is reached through an `.element` step or a
structure-member step (on the path before the final step to the array)
qualifies, since
6.7.2.1p3 makes such a structure, or a union containing one, neither an
array element nor a structure member. Section 5.2 uses this set only to
drop qualifier witnesses the definition may not have; it gives no
bound. The drop is per element. For an anchor at an element (the array
named), the elements every compatible definition has keep their
witnesses: for a declared length `n ≥ 1`, the first `n` inside the
object, `n` taken over all the linked units' declarations of the
symbol (the largest stated length at that array), not from the view
`InitBlock.objEnv` picks at startup, since 6.2.7p2 makes every
declaration of the object compatible with its definition, so a `[1]`
declaration constrains the definition even when startup picks `[]`;
and an array type compatible with `T[n]` has length `n` or is
incomplete (6.7.6.2p6), and an incomplete flexible member's replacement
array covers them where `.` or `->` names it (6.7.2.1p18). A
guaranteed element's qualifier witness is read from a declaration
stating `n` (compatible declarations agree on the element type's
qualifiers, 6.7.6.2p6, 6.2.7p1), so both startup choices give it.
Only the other elements are dropped: those past `n`, and every element
when no linked declaration states a length, since a compatible GNU
`[0]` definition may leave them as padding. For an anchor at an enclosing object, all of the array's
witnesses are dropped, since a flexible definition makes those bytes
the structure's padding there (section 5.2, *Flexible tails*).

**The context of a rule.** Every constructor of `C/PtrSub.lean` takes
one explicit context record, `PCtx`, which the C rule and the IR
instruction fill in alike:
- the acting unit `u`, the unit whose tables the operation's types are
  in. Each operation acts in exactly one unit, the unit of the
  expression that performs it:
  - a call's argument conversions act in the caller's unit, by the
    prototype in scope;
  - a return's conversion acts in the callee's unit;
  - a K&R definition's parameter entry acts in the callee's unit. An
    unprototyped call passes the promoted argument unconverted
    (6.5.2.2p6), and a pointer may then differ from the parameter's
    type, a character pointer for a `void *` parameter or between
    character pointer types. The parameter receives the converted value
    (6.9.1p10). The rules of section 3.5 that apply there depend on the
    destination type alone: to a character type (case 1) and to `void`
    (case 3) widen whatever the source pointee was, and any other pair
    6.5.2.2p6 allows is compatible and keeps `s` (case 2). So
    `BindParams` (with `entryVal`) applies case 1 or case 3 to a pointer
    argument when the definition is old-style and the parameter's
    declared type, with any `_Atomic` removed (the assignment target's
    non-atomic type, 6.9.1p10, 6.5.16.1p2), is a pointer to a character
    type or to `void`, and otherwise passes its bound and designation
    unchanged. This entry conversion never records evidence, and no
    argument brings any to it: passing an argument stores it in the
    parameter's object, which clears evidence (section 3.5). S2a pins an
    old-style `_Atomic(char *)` parameter's stored metadata in C and on
    constructed IR (section 8.2). No caller type is needed, but the
    route is: a prototyped definition with the same `char *p` parameter
    receives the argument already converted by the prototype in the
    caller, so its entry converts nothing (6.5.2.2p7, 6.9.1p10). The
    lowering records the route as a flag on the lowered function
    (`oldStyle`, carried by `Lc` and `Cfg` beside its parameter
    declarations), and the IR binder applies the entry conversion only
    when the callee it binds has the flag, for a direct call and a call
    through a pointer alike. S2a pins identical arguments passed to a K&R
    and a prototyped definition, directly (end to end), and compares the
    stored metadata in C and the IR. The intake admits a prototyped
    indirect call (`Slice.checkCallee`, fn-ptr F3a) but refuses an
    unprototyped function type: in the defining unit, the K&R
    definition's decay to a pointer to a function type without a
    prototype is `slice.type`, and its conversion to a prototyped
    pointer type `slice.conv` (probe kr1.c at main 4b4a635ed); those
    unprototyped spellings are pinned in the C semantics and on
    constructed IR, with the intake refusal separately. Another unit
    can reach it through a prototyped pointer: A declares `int f(char
    *);`, initialises `int (*fp)(char *) = f;` and calls `fp(s.a)`, and B
    defines `int f(p) char *p; { return p[0]; }` (6.5.2.2p7, p9,
    6.7.6.3p15; the link check compares A's prototype with the
    definition's incoming parameter types). S2a pins that two-unit route
    end to end as a binding fixture, asserting the incoming argument's
    bound and the widened stored parameter, beside the same prototype and
    caller against a prototyped definition (bound kept) as the control.
    The separate direct calls that pass an already-converted `void *`,
    which is widened before entry, are the already-widened control only. The
    direct route's selection of `oldStyle` is pinned, end to end, by a
    direct call to a static K&R definition `f(p) char *p;` with a bounded,
    exact-type `char *`, the decay of a nontrailing `char buf[4]` member,
    asserting the metadata just before and after binding (widened only
    after), beside the same call to a prototyped definition. A
    prototyped call from another unit into an external K&R definition
    `f(p) char *p;` is pinned the same way, end to end, beside the
    existing `tests/fixtures/knr-proto`: the bounded exact-type `char *` is widened
    by the callee's entry conversion, in C and in the IR binder. The entry
    conversion's own effect is pinned with the exception itself: a
    bounded character pointer, the decayed `s.buf` of a `char buf[4]`
    member, passed unconverted to a K&R `void *p` parameter, whose entry
    applies case 3 and widens it. The intake refuses that mismatched
    call (`unprotoCallOk`), so it is pinned in C and on a constructed IR
    binder input carrying the same pointer (6.5.2.2p6, 6.9.1p10). The
    indirect route's selection of `oldStyle` is the two-unit fixture
    above, end to end. Of this fixture's variants, the defining unit's
    spellings, which call through an unprototyped function pointer type,
    are refused (`slice.type`, `slice.conv`); the discriminator is the
    call's pointer type, not the unit, so the same pointer type spelled in
    a separate caller is refused too. They are run in the C semantics and on constructed
    IR, asserting the metadata stored in the callee. A pointer entering through the ABI is whole
    already. So `f(&s.c)` for `int f();` and a K&R `int f(p) void *p; {
    … }` stores a widened pointer with `s.c`'s designation. An
    exact-type pointer to a character type passed to a K&R parameter of
    that type is widened too, since the entry cannot tell it from the
    exception: a kept more-defined case (section 4.3, *Q-I, after round
    12*). S2a pins the stored parameter's bytes in C and the IR, for
    `void *` and for a character pointer parameter;
  - a conversion inside a linked callee acts in that callee's unit;
- the unit tables of `u` and of `d.unit`, and the compatibility between
  `u`'s types and `d.unit`'s. Identity evidence needs no unit of its
  own: it lives within one full expression (section 3.5), which acts in
  one unit, so its recording and its use are both in `u`;
- `Linked.stepMap` between them (section 3.2) and the rooted
  compatibility relation it is defined from;
- the block's size;
- the block's declared view as a lookup from a root view `(at, lim, ty,
  unit)` to the declared type's flexible members, translated into that
  root's unit as paths of the root view. It is a function of the root
  view, not of an incoming designation, so a constructor that forms a
  root, a fresh root from a whole base included, looks the policy up for
  the root it forms, and `Des.Decl` of that root decides whether the
  declared type applies. It feeds S4's qualifier witnesses, and S3's
  translation of path indices into the block's unit only: S3's
  eligibility and owner tests read the selection-side lookup (section
  5.1); flexible-like arrays and their bounds follow the
  selecting unit's declaration (above). At level 3, with `struct F {
  long n; char tag; char data[]; }` chosen for the block and a
  compatible `struct F { long n; char tag; char data[1]; }` in the
  accessing unit, `g.data` through the named global gets `data[1]`'s
  bound, while the field's qualifier witnesses (S4), through the named
  global and through a whole ABI pointer to the block's start (whose
  fresh root's bound stays the block's, section 3.2), use the declared
  view. S2a pins both routes. Both sides compute this view from the current block's
  `Block.ty`, with one shared function over the program's
  correspondence tables. C does so beside `Linked` (section 2.1), and
  the IR in the memory-aware instructions that already read the block.
  So the view follows the startup choice of `InitBlock.objEnv`, which
  can select either of two compatible declarations of a foreign object
  (`char data[]` or `char data[1]`). A table fixed at lowering time could
  not follow that choice. S2a tests both startup choices, with the two
  declarations at different table indices in their units, asserting in
  each run the chosen block unit and the translated declared path, so a
  table fixed at lowering time fails one of them. So a definition in unit A, a designation rooted
  through a declaration in unit B, and an operation acting in unit C
  need only the C↔B map in the constructor. S2a pins this three-unit
  case in C and in the IR. The program gives the IR every unit's tables,
  a unit that defines only data and has no `Func.tables` included, so
  the lookup has the declared unit's tables whichever unit acts. S2a
  pins a declared object defined in such a unit;
- the per-unit profile lookup, `flexOf u = (Linked.profile u).flexArrays`
  for every unit `u`, not one level: a constructor reads the acting
  unit's level for the steps it appends (`Des.flex`, section 3), after
  choosing the root. The steps a kept root's designation already has
  keep their records, and a fresh root formed in the acting unit
  (member selection or decay through a designation that does not
  resolve) has only the acting unit's. So with the incoming root in a level-3
  unit, a bounded unresolved base selecting a trailing `int a[1]` with
  room for a second element in the base's bound gets a fresh root whose
  layout witnesses (`Sub.trailElem`, for `Touch` and the qualifier
  checks) include the second element when the acting unit is at level 0
  and not at level 3; its bound is the base's under both levels, since a
  fresh root narrows nothing (section 3, *Positive witnesses*). S2a pins
  this fresh-root branch in the mixed-profile fixture, asserting the
  witnesses and the equal bounds;
- for a variably modified type, the evaluated dimension vector: every
  run-time length of the type, outermost first, as `Option Nat`. This is
  the vector itself, not the byte extent `vlaExact` computes from it, so
  `int[2][3]` and `int[3][2]` stay distinct (6.7.6.2p6).
  - A length the acting unit has evaluated is `some n`, read from the
    activation's saved bounds as `vlaExact` reads them.
  - A length it has not evaluated is `none` and matches any length. This
    is the case for a `[*]` or `[]` length, and for a prototype-scope
    bound, which is treated as `*` (6.7.6.2p4). So the argument
    conversion of `f(3, a)` for `void f(int n, int (*p)[n])` and
    `int a[2][3]`, acting in the caller, has `none` there.
  - The callee evaluates its parameter's bounds on entry (6.9.1p10), and
    its later decays and conversions use those saved values.

  S2a tests a prototype call separately from a cast with a locally
  evaluated dimension.

A designation of a VLA keeps its snapshot type, with every dimension a
constant (section 3.1). Resolution compares a variably modified `T`
with it dimension by dimension. The fresh roots made by decay and member
selection take their type from the context in the same way. The IR's
`ConvSub` and `Narrow` payloads, and for `ConvSub` also the conversion class and the source pointee type (section 7), carry the same unit index, target type
and dimension operands, unevaluated ones included (section 6).

### 3.1 Roots

| Lvalue | Pointer |
|---|---|
| a variable, local or global (`Red.localVar`, `Red.globalVar`) | `.blk b 0 (PtrSub.root …)`: `des = ⟨0, blk.size, u, t, [], false, false, some [0, blk.size), false, false⟩` (`t` the variable's type in the accessing unit `u`), `bound = [0, blk.size)` |
| a variable of variably modified type: a variable length array (`Red.localVar` of a `vlaTy` block), or a fixed-size object whose type contains an evaluated dimension (`int (*p)[n]`) | the same, with `t` the snapshot type: every dimension as the constant the activation saved when the declaration was evaluated (6.7.6.2p2, p5; 6.9.1p10 for parameters). For a `vlaTy` block, that is the type `vlaTy` gives `Block.ty`. For a fixed slot, it is the variable's type with its saved bounds substituted. So `&p` after `n` changes still designates `int (*)[old n]`. The designation outlives the activation that saved the lengths. The IR's `root` takes the saved-bound operands as dimension operands. S2a pins `&p` with `n` changed after the declaration, for an automatic slot and for a block-scope `static int (*p)[n]` (its backing global and `vmStatic` present) and its `_Thread_local` spelling, in C and on constructed IR |
| a compound literal (`Red.litDone`) | the same, with the literal's type |
| a string literal (`Red.stringLit`) | the same, with its array type |
| a function designator | `PtrSub.whole`: a function block is not an object |
| `__builtin_alloca` (`Step.alloca`), `malloc` and the other allocations | `PtrSub.whole`: untyped storage, with no declaration to snapshot (S2a pins `alloca` beside a VLA root) |
| a static or thread-local initialiser's address constant (`initItemBytes`, the TLS template), and the typed evaluation of the same initialiser (`InitExprsOK` through `staticCtx`; the gate maps `StartupOK` and `InitExprsOK` to the typed scalar initialisers directly, independently of any function entry, with a data-only unit holding `int a[2][3]; int *q = &a[2][0];` as a gate fixture) | `PtrSub.whole` *(ruling R5)*. The typed evaluation runs the shared `Red` rules, so `staticCtx` sets a flag, `Ctx.static`, under which every root of this table gives `PtrSub.whole`. Then every constructor sees whole bases, no N1-N5 premise can fail at startup, and the startup verdicts are today's (the legacy, block-only checks). S2b pins them: `int *q = &a[2][0];` for `int a[2][3]` (#885's `static_row_one_past_decays`) beside its same-relocation contrast `&a[2]`, `(s.a + 3) - 2`, `&s.arr[2].m` with a full trailing structure, and `(int *)(void *)&s.a[1] + 2` with trailing storage. The gate (section 10.3) maps the typed initialiser nodes to the startup boundary (`InitExprsOK`). The relocation, likewise: the relocation records only a block and an offset, and `&s.a[1]` and `&s.b[0]` may coincide. More defined than C17 (named in S2b; #1041) |

A global defined in another unit gets a root in the accessing unit's
indices. `Des.declPath` translates its paths. An environment object whose block has
`ty = unknown` gets a root that is not declared.

### 3.2 Narrowing: member selection and array decay

**Unit correspondence.** A step appended to a designation is first
translated from the accessing unit's indices into `d.unit`'s. The
translation is a function, `Linked.stepMap (u, c) (u', c') i`, not the
existential `Linked.CompatBy`. It takes both composites: the source
composite `c` in unit `u` and the destination composite `c'` in unit
`u'`. The destination is not searched for: it is the type at the
resolved path `R.path` in `d.unit`'s tables (so several compatible
entries in a table never make it ambiguous). `Des.declPath` uses the same
function in the other direction, from `d.unit` to the block's declared
unit, with the composites read off the two paths. The member is
the one of the same name (6.2.7p1 requires the same member names), or
for an unnamed member the partner given by a complete correspondence
witness. `stepMap` uses the first complete matching, in a fixed
enumeration order, that satisfies `memberMatch` for every member at once.
That checks names, types, offsets and bit-field layout, recursively, so
inner members correspond too. A greedy member-by-member scan is not
used, since it can pair `unsigned : 1` with `unsigned : 2` when a
complete matching exists. The reverse direction uses the inverse of the
same matching. So `union U { struct { int x; }; struct { double y; }; }`,
with the anonymous structures in opposite order in two units, pairs
`x`'s structure with `x`'s. This is one of the matchings
`MembersCorrespond` accepts. An
`.element` step translates to itself; array types are compatible by
element type and length (6.7.6.2p6). A forward declaration is translated
at its completion's entry. S2a defines `stepMap` with the lemmas that it
gives a correspondence `CompatBy` and `MembersCorrespond` accept, that
the two directions are inverse for designatable steps (named members,
unnamed structure and union members, elements; an unnamed bit-field is
never designated), and that it is the identity within one unit, and pins a union whose members, named, anonymous aggregates and
unnamed bit-fields of different widths, are reordered across units. Where no translation exists,
the rule makes a fresh root in the accessing unit, as below. The IR
receives `stepMap`'s table with the unit tables (section 6).

**Member selection** (`Red.member` and its IR form; the bit-field
designator is below). For `e.m` or `p->m`, the designator is `.loc (.blk b off s)`
of type `struct c` (or union), member `i` at offset `mo`, in the
accessing unit `u`'s tables. The structure must fit within the pointer's
bound: `[off, off + size c) ⊆ bound s`, where `bound s` is `s.bound`'s
range, or the block's when it is `none`. Today's check, that the structure fits within the block, stays as a
separate premise. Section 4 lists the new undefined behaviour. The
result is `.blk b (off + mo) s'`:
- if `s.des = some d` is sticky, an elements-mode designation of an
  empty flexible-like array (section 2.2; the object-mode `&s.data` is
  not, and takes the cases below): `s' = ⟨none, s.des, none⟩`, the sticky case;
- otherwise, if `s.des = some d`, `Des.resolve d off (struct c) = some R`
  and `c, i` translate into `d.unit` as `c', i'`:
  `des' = {Des.setPath u d (R.path ++ [.member c' i']) with elems :=
  false, chr := false, part := false}` (section 3: the records of the
  common prefix kept, any new array step's recorded). The root, and so its `lim` and `top`,
  is kept;
- otherwise (no designation, a designation that does not resolve, or a
  member step that does not translate) a fresh root: `des' = ⟨off, lim', u, struct c, [.member c i], false,
  false, s.bound, false, true⟩`, with `lim'` the end of `bound s`. Its `top`
  is the base's own bound, not the structure's size: the fresh root does
  not know whether the structure is an element of a larger array, or
  whether a structure is there at all, so every bound derived from it is
  what the base had (section 3, *Positive witnesses*), and a direct
  conversion back to the structure's type from a member at the same
  address (an initial member, or a member of a union) keeps it, by case
  4's upward step (section 3.5); from a member at another offset, such
  as `(struct S *)&p->y` for a noninitial `y`, it widens.
  For a whole base, or a widened one whose designation did not
  resolve (`s.bound = none`), the fresh root is unbounded (section 3): the bound stays the whole block's, as today,
  through this selection and every projection, decay and conversion
  derived from it, and the designation is recorded for `Touch` and the
  qualifier checks *(ruling Q-K, superseding Q-F)*. No declared root is
  searched for. So a whole pointer from the ABI, from `malloc`, or
  rebuilt from an integer or from bytes, keeps main's reach: for the
  hypothetical `struct E` of the nested-union example, `q[1]` after `int
  *q = &e->x` reads `y`, and so does `q[1]` after `int *q = &e->i.x`
  when `E` begins with `struct I { int x; } i` followed by `int y`. S2b
  pins today's block-level result for each of these routes (the ABI,
  `malloc`, an integer round trip, a byte rebuild, and the chained
  `&e->i.x`), so that the follow-up that adds declared-root precision
  shows as a diff of these fixtures; and a bounded base (a cast root),
  whose fresh root keeps the base's bound, not the member's;
- `bound' = Des.boundOf des' (the member)` when the base is bounded
  (`s.bound = some _`), which for a fresh `des'` is its `top`, the
  base's bound; and `none` when the base is widened (`s.bound = none`),
  whether its designation resolved or not *(ledger 188 G a; section 3,
  Positive witnesses)*: a widened pointer has lost the evidence that it
  points into the object its designation names, so the designation is
  recorded for `Touch` and the qualifier checks and the bound stays the
  block's. Through a bounded, non-fresh base, a flexible array member,
  and a trailing array that `flexArrays` treats as flexible, ranges up
  to the root's flexible endpoint (`Des.flexEnd`, section 3.8), never
  just to the end of the structure; through a widened base the bound
  stays `none` as above, and `Des.flexEnd` gives only the layout
  witnesses (`trailElem`), not an enforced range. So `read_next(r->in.f.a)`
  for K4a's nested union reached as `void *v = &u; union Outer *r = v;`
  reads `u.outer[2]` past the inner union, while the bounded control
  through `u` itself stops at `u.in`'s end; S2b pins both. For `r = (struct S *)&p->n`, with `p` into
  `malloc`ed storage, `r->a` reaches the allocated tail: `p` is whole,
  so the designation is unbounded and the bound is the block's.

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


If the offset is nonzero, `ambUp` gives `.blk b₂ mo`. The result is the
member's `PtrSub` for the upper interpretation, as above.

A base that normalisation resolved is a block pointer with the `PtrSub`
`Mem.norm` gave it, and is treated as one. S2a pins three cases:
- the offset-0 member;
- the bit-field designator on an ambiguous base, with the field in the
  first and in a later storage unit;
- a stored alias of each.

The bit-field designator becomes a reduction of its own, `Red.bfMember`.
It does not advance the pointer. Its designator keeps the composite
base: the structure's address `off`, and the structure's `PtrSub`,
bound and designation (on an ambiguous base, the raw `.amb` with the
structure's `PtrSub` for its upper interpretation). The field's identity
travels in the designator beside the base, as `bf` does today, not in
the `PtrSub`: a bit-field is an object (6.7.2.1p9, p10), but it has no
address (6.5.3.2p1), and the model represents it as a `Leaf.bitField`
with no addressable `Sub` witness, so no pointer designates it. That
identity is the field's path, computed as member selection computes a
member's designation. The composite is resolved first
(`Des.resolve d off (struct c)`), the field's step is translated into
`d.unit`, and the step is appended to the resolved path. With no
resolution, the step goes where member selection's would, on a fresh
root built exactly as member selection builds one: the root view `(at, lim, unit, ty) = (off, lim',
u, struct c)`, with `lim'` the end of `bound s`, and the path `[.member
c i]`. The designator keeps that root view beside the field path, so
`Des.Decl` applies to the root as to any designation, and
`Des.declPath` translates the field path, validated by the field's
`Leaf.bitField` witness (section 2.2). A whole pointer `p`
from the ABI to the start of a declared `struct S` gives the root `at =
0`, `lim = ` the block's size and `ty = struct S`, so `p->f` has a
declared field path; into untyped storage, or at an offset where the
block declares no such structure, the path is not declared. S2a pins the
same field through a declared base, through a whole base pointing at a
declared block, and through an untyped block. So `((struct S *)&u)->f` for
`union U { struct S { unsigned f:1; } s; unsigned i; } u`, whose base
designates `u` after a downward conversion, has the field path `u.s.f`.
This holds equally for an elements-mode base and across units. S3's
owner test and S4's qualifier witness both use this path. `BFAt` and
`bfTouch` apply `bf.unitOffset` to the composite base as today. `Touch` and the field's qualifier witness read
the field's path from there. Its
failure is exactly today's: `RedUB.bitFieldAt`, which already refuses a
null, dead or short base of a non-volatile bit-field when the base has
been evaluated (a volatile one is refused at its access, as today), before the
right operand of `p->f = g()` runs, applies at the new redex with the
same premises and at the same point, and `BFAt`'s check at the load or
store stays too. So S2a changes no trace. `Red.bfMember` never commits
an ambiguous base: as on main, the ambiguity stays unresolved at the
designator, and c17-112 stays named *(ruling Q-J)*. The commit, and
the dead-fragment representation reads it would first need repaired
(c17-143, c17-144), are #1093's.

The fit checks themselves change in S2b with every other `Mem.Resolve`
and `Mem.PtrAdd` call. `BFAt`'s resolution of the whole composite,
`RedUB.bitFieldAt`'s refusal and `Red.bfMember`'s check and `Red.complexPartLoc`'s probe of the complex
object are *fit probes*: they read no byte and form no pointer past the
object. From S2b each asks that the composite `[off, off + size)` lie
within the designator's bound (for `Red.bfMember`, as `RedUB.bitFieldAt`
and `BFRedex` do today, only for a non-volatile field, with
`RedUB.bitFieldAt` as its failure rule; a volatile field's designator
reduces unchecked, as today; the volatile bit-field access that would
follow has no rule in the model (`Red.bfLoad`, the stores, `BFRedex` and
`RedUB.volBitField` need a non-volatile lvalue) and stays outside it, so
the volatile case is a designator-only timing control, and `BFAt` is
exercised at an access through a supported non-volatile field), and keeps today's block checks (alive,
an object, within the block, alignment as today). S2a pins the failure
timing of the bit-field designator, which becomes a redex of its own:
for `p->f = g()` with a null or short base and a `g` that emits an event
and calls `_Exit`, the designator-first order is refused before the
event, and the right-operand-first order emits the event and exits.
`RedUB.bitFieldAt` also applies to the reduced designator, with the
same premises, so a base that is live at the designator and freed by
the right operand can still be refused right after the free, as on
main, before a later observable call; S2a pins that interleaving too. So a non-volatile bit-field designator (the volatile one is the timing control above) through `&s.a[N]` for a member array of N
structures becomes undefined in S2b, like any member selection one past
(N3; 6.5.2.3p3, p4, 6.5.6p8). So does `&__real__ *p` through a one-past
pointer to a complex array element. The rule for that is GNU's
complex-part extension, read with 6.5.6p8, and it is listed in N3
separately. Both routes are in S2b's obligations and corpus list.

**Array decay** (`Red.arrayDecay`). For the lvalue `.loc p` of array type
`T[n]` (or `T[]`, or variably modified), `p` is first normalised
(`Mem.norm`). Then, for `.blk b off s`, the first of these cases that applies gives the result:
- (a′) `s.des = some d` is sticky, an elements-mode designation of an
  empty flexible-like array (section 2.2; the object-mode value of
  `&s.data` takes case (a)): the result is `⟨none, s.des, none⟩`, the sticky case, and the request
  is case (c)'s;
- (a) `s.des = some d` and `Des.resolve d off (T[n])` (or `T[]`) gives
  the array object `R`: `des' = {Des.setPath u d R.path with elems :=
  true, chr := false, part := false}` (section 3), with `ev := none`.
  `R.path` includes the `.element i` step when `R` is an element of an
  enclosing elements-mode array, so a row of `u.rows` keeps its declared
  path. The bound is decided once, for an exact and an outer-length
  match alike (below), by the first of these that applies (the sticky
  case (a′) and the zero-size exception of section 3.8 come before case
  (a) altogether):
  1. a widened base (`s.bound = none`): `bound' = none` *(ledger 188 G
     a)*, whatever `R` is, a GNU zero-length array included;
  2. an empty flexible array member: `bound' = none` with the
     designation kept, sticky (section 2.2, *An empty flexible-like
     array*), from a fresh `d` too, so no sticky designation has an
     enforced bound; S2b pins a bounded fresh view of `struct F { int n;
     int a[]; }` ending at `a`'s start, asserting the absent bound and
     an arithmetic step the base's range would refuse but the block
     admits;
  3. a fresh `d`: `bound' = d.top`, the base's bound (section 3);
  4. otherwise `bound' = Des.extentOf d R`, the witnessed array's own
     extent: `R`'s own range as an array, `n` elements,
  or for an incomplete or flexible-like array the elements that fit
  below `Des.flexEnd d R.path`. This is not `Des.boundOf d R`, which for
  an array element gives the enclosing array's range (the arithmetic
  range of a pointer designating the element): the decay of the row
  `a[0]` of `int a[2][3]` is bounded by `[0, 12)`, so `a[0][3]` (N2) and
  `a[0] + 4` (N1) are undefined. S2b pins the computed ranges, not only
  the two verdicts. `PtrSub.Coherent` asks `Des.extentOf` in elements
  mode (the array at `path`) and `Des.boundOf` in object mode. For an
  unbounded `d`, so `p->a` for an ABI pointer `p` to `struct S {
  int a[2]; int tail; }` decays with the block's bound, and `p->a[2]`
  reads `tail` as today; S2b pins that route. The resolved path, the
  request and the bound are separate results: the path and the request
  are as for any resolved array.
  Under item 4, a zero-length array of positive-size elements (GNU `int
  a[0]` that the profile level does not treat as flexible) has the empty
  range `[lo, lo]`: `a + 0` is formed, nothing is accessed, `a + 1` is
  undefined; through a widened base, item 1 gives the block's bound, so
  for `struct { int z[0]; int tail[2]; } s` at level 3, `*q` for `q`
  the round trip of `&s.z` through `unsigned char *` decays widened and
  `+ 1` is formed (S2b pins both). An empty flexible array member
  resolves (it is an object, at its offset), and item 2 applies to it,
  before the fresh case. For a variably modified `T`, `R`
  matches only if its dimensions, as the designation's snapshot records
  them, equal the evaluated dimension vector of the accessing type,
  dimension by dimension (section 3, *The context of a rule*). An
  unspecified `[*]` or `[]` length matches any. For example, a
  captured pointer to `int[2][3]` reaching `int (*p)[2][n]` with `n = 4`
  does not resolve, and falls to case (b) or (c), which ask the run-time
  size as today. The IR's decay carries the same evaluated length operand.
  When no array of `T[n]` resolves but `d` designates an existing array
  `R` at `off` that differs from the view only in its outermost length
  (every inner dimension equal as above, the element types compatible),
  case (a) applies with `R`, whatever the route and whatever the two
  outer lengths are: constants, `[]`, `[*]` or evaluated run-time
  lengths. The bound is the one items 1 to 4 give, `R`'s own extent for
  a bounded, non-fresh base (none for an empty flexible member, item
  2), whatever length the view spells, and the
  probe asks the table's case (a) count below (0 when `d.top.isSome`,
  whatever the pointer's enforced range). Once a designation has
  resolved, the outer-length match is by the two types alone, so it
  gives one answer for each route (the bound still follows the incoming
  metadata, and the probe `d.top`):
  - through an incomplete intermediary, `int (*p)[] = &a` then
    `(int (*)[3])p`, each conversion is between compatible types
    (6.7.6.2p6) and keeps `s` (case 2);
  - an explicit cast between unequal constant lengths,
    `(int (*)[3])&a`, is between incompatible types (6.7.6.2p6) and
    takes conversion case 4, which finds no `int[3]`, widens and keeps
    the designation, the model's choice (6.3.2.3p7 gives the conversion's
    alignment condition and the round trip's equality);
  - a captured pointer to `int[3]` reaching `int (*p)[n]` with `n == 4`,
    a mismatch C17 leaves undefined (6.7.6.2p6), takes the same case
    (a).

  So for `int a[2] = {7, 8}; int (*p)[] = &a;`, `(*(int (*)[3])p)[0]`
  returns 7, as do `int (*q)[3]; (*(q = p))[0]` and `(*(int
  (*)[3])&a)[0]`. The bound on entry to the decay decides `[2]`
  *(ledger 188 G a)*: through the incomplete intermediary, `p` and the
  value of `q = p` keep `&a`'s bound (case 2), and `[2]` through them,
  `(*(int (*)[3])p)[2]` and `(*(q = p))[2]`, is undefined (N2). A later
  load of `q` is a reload at `int[3]` of a designation of `int[2]`
  (section 3.6, compared with evaluated lengths, as case 2 compares
  them), a reinterpretation: it widens with the designation kept, so
  `(*q)[2]` after the store is judged by the block, as the widened
  routes are;
  the explicit cast between unequal lengths and the captured run-time
  view are case 4 conversions that widen (`int[3]` is not compatible
  with `int[2]`, and a non-`void` conversion records no evidence), so
  `[2]` through them is judged by the block as today: undefined when
  `a` is alone in its block, under either rule, and a read of the
  following storage in the `t` comparison below, under c17-14 (section
  4.3's case table). S2b pins
  the four routes, the resolved case and a block holding only `a` for
  the block-end access verdict (the decay itself starts at offset 0;
  the resolved zero-byte probe at a block's end is D6's empty-member
  fixture, section 4.2, asserting the offset and the requested byte
  count separately), beside the
  inner-dimension mismatch that falls to (b) or (c). The N2 comparison
  uses `struct { int a[2]; int tail[2]; } t` with `t.tail` initialised
  instead, so that the run-time route's old probe at `n == 4` (16 bytes)
  fits the block: for each route, the old probe succeeds (asserted), the
  one-past `(*(q = p)) + 2` is formed, the old read of `[2]` returns
  `tail[0]`, and for the two bounded routes, read through the cast and
  the assignment's value, the new read fails at the subobject bound,
  isolating 6.5.6p8 from the probe and the block check, while for the
  two widened routes, and for `(*q)[2]` after a separate reload, it
  still returns `tail[0]`. Case (b) is for a designation with no such
  array;
- (b) otherwise, if `s.bound = some r`: the pointer must lie in `r`
  (`r.lo ≤ off < r.hi`), and the array must fit
  (`off + ext ≤ r.hi`, where `ext` is the array's own extent: `n * size
  T` for a fixed `T[n]`, the run-time size from the evaluated dimension
  vector for a variably modified one; for an incomplete `T[]`, whose row
  `T` has size `e > 0`, fixed or run-time, there is no extent to fit,
  and the span holds `k = ⌊(r.hi - off) / e⌋` whole elements, possibly
  none). That fit premise (N4) is separate
  from the location probe, whose byte count is the table's below and
  can be 0. The result is a fresh root over one span, `[off,
  hi)` with `hi = off + ext` for a complete type and `hi = r.hi` for an
  incomplete one, and the IR computes it from the type and the dimension
  operands alone, never from the probe; S2b pins a bounded, unresolved
  `int[4]` view, and an `int [][2]` view at the start of a 4-byte bound
  (no whole row): `des' = ⟨off, hi, u, T[k], [],
  true, false, some r, false, true⟩`, `k` the elements of the span, and
  `bound' = r`. The view is not evidence that an array of `T[k]` is
  there, so it narrows nothing (section 3, *Positive witnesses*): the
  span is recorded in the designation, for `Touch` and the qualifier
  checks, and the bound stays the base's.
  When the requested extent cannot be computed from the type and the
  evaluated dimension vector (a `none` length that `ext`, or for an
  incomplete view the row size `e`, depends on: the outer length of a
  complete `int[n]` view, or a row's run-time length), there is no
  `ext` or `e`. Case (b) then waives only the extent fit: the position
  premise `r.lo ≤ off < r.hi` is still checked (N4, 6.5.6p8, 6.3.2.1p3),
  and the result is `s` with `ev := none` (the incoming bound, and a
  designation that does not resolve), so the decay narrows nothing it
  cannot compute; the probe is still `decayExtent`'s. S2b pins a complete
  `int[2][n]`, a complete `int[n]` and an incomplete `int[][n]`
  constructed view with no saved `n`, in C and the IR, with the legacy
  probe succeeding, and an unresolved `int[n]` view with no saved `n` at
  offset 0 (defined) and at offset 4 (one past, refused by N4) of a
  bound `[0, 4)` in a 16-byte block. A missing length the extent does
  not depend on changes nothing: `int (*a[2])[n]` with `n` missing still
  fits by its two pointer widths and gets the fresh view, with the
  missing length kept as unknown (`none`) in its snapshot, which S2b
  pins with room for one pointer (refused) and for two;
- (c) otherwise (`s.bound = none`: a whole or widened pointer): #885's
  rule, and a pointer at the end of its block is allowed. The result has
  `bound' = none` and, if `s.des = some d`, `des'` a fresh root as in (b)
  with the span `[off, block end)` and `top = none`, otherwise
  `des' = none`. The extent test is (b)'s: when the extent cannot be
  computed, the result is `s` with `ev := none`; when it can (`int (*a[2])[n]`
  with `n` missing), the fresh root is built, with the missing length
  `none` in its snapshot. S2b pins case (c) for that shape from a
  widened, unresolved designation over a block with room for both
  pointers, asserting the result's metadata.

Both constructors set `chr := false` and `part := false` in every designation they build,
the variants for an ambiguous base's upper interpretation included. So
for `struct S { int x; int a[2]; } s`, reached as `q = (struct S *)
(unsigned char *)&s`, the selection of `x` designates `s.x` but bounds
nothing: `q` is widened, and the round trip through a character pointer
records no identity evidence (R1), so `&q->x` and `q->a` keep the
block's bound *(ledger 188 G a; Q-K's unbounded fresh root does not
apply, since the designation resolves)*. `(int *)(void *)&q->x + 2` is
then formed, as today: more defined than the reading of 6.3.2.3p7 under
which `q` is `&s` itself: a formation beyond a scalar member's one-past
position, section 4.3's K1d, under c17-14 as widened by ledger 194. The bounded control is the same selections through `&s`:
`&s.x` is bounded by `[0, 4)` and `s.a` by `[4, 12)`. S2a pins the
metadata of a newly selected scalar and a newly decayed row through
each base, and S2b pins the verdicts beside Q-K's block-level
fixtures, with an initialised `int tail` appended to `struct S` and
`a[0]` initialised too, so that the block-only rule reads initialised
bytes at both `(&q->x)[1]` and `q->a[2]`: through `q` both read as
today, and through `&s`, `(&s.x)[1]` and `s.a[2]` are undefined (N2).

In every case the decay keeps today's `Mem.Resolve` call for the
location: a null, `.addr` or dead pointer, a function block, and a
misaligned one (an `int (*)[2]` from a misaligned `void *`) stay
undefined, through the decay's `RedUB` rule. That location probe is
checked against the block only, as today, never against the pointer's
bound: the bound does not enter the probe. It enters the decay's
result through case (b)'s structural fit and, in case (a), by deciding
whether the result inherits the enforced bound or computes one.
So the `int [][2]` view over a 4-byte bound passes the probe and keeps
the base's bound. S2b requires #885 to have merged *(ruling Q-M)*, so
every request below is the post-#885 one. Only the byte count the probe
asks changes, and it is stated here once (the final rule, from S2c;
section 10.2 gives the stage before S2c):

| Case | Bytes asked |
|---|---|
| (a) | 0 when `d.top.isSome` (a field of the designation, not the enforced range: a widened pointer whose designation has a `top` asks 0, which D6 relies on); when `top = none` (an unbounded fresh root, Q-K), case (c)'s request, which takes precedence over every case (a) route, the outer-length one included (so `*(int (*)[n][3])(void *)&p->a` with `n == 3`, through a whole ABI pointer to a block holding only `struct S { int a[2][3]; }`, asks 36 bytes of 24 and is refused, as in main; S2b pins it), so a synthetic designation from a whole base (`int (*)[][n]` of `&p->rows` for a reconstructed `struct F *p` over a four-byte `int backing[1]`) asks what main asks and is refused at the block end. S2b pins it beside D6 and the no-designation control |
| (b) | `total`: `decayExtent`'s request after #885, classified by `runtimeArray`: 0 for a type with no run-time dimension (the decay of `a` in `int (*a[2])[n]` asks 0, its element being a pointer, while case (b)'s structural fit still needs its two pointer widths; S2b's fixture asserts the probe and the fit separately); the run-time size of a variably modified array from the saved bounds; for an incomplete array of run-time rows (`*p` for `int (*p)[][n]`) one row's run-time size; for an incomplete array of fixed rows, #885's rule (0 bytes). So case (b) asks exactly what main asks after #885. The dimension vector is used to resolve (case (a)) and for case (b)'s structural extent, never for the probe's byte count, which comes from `decayExtent`. S2b pins both shapes, and the direct-member and indirect designators separately |
| (c) | #885's, as main asks it, discriminated by `runtimeArray` as in (b): for a run-time array, `decayExtent`'s run-time size (for an incomplete array of run-time rows, `int [][n]`, one row's run-time size); 0 for any other type, a variably modified one with a fixed extent included (an array of two pointers to `int[n]`, 6.7.6p3). S2b pins case (c) as well as case (b) for that array-of-pointers shape |
| an unresolved ambiguous base | 0, fixed or variably modified, judged by `ZeroPick` (below; ruling R4.A) |
| an element type of size 0 (GNU `int a[2][0]`) | main's `decayExtent` request after #885, unchanged, except that an unresolved ambiguous base takes the row above (0 bytes) first; the request is validated against the block only, not against the pointer's bound (a designated array of zero-size elements can have an empty bound, while a run-time array's probe asks at least one byte), and the result is `PtrSub.whole`, or the sticky designation kept with
`bound = none` when case (a′) applies (section 3.8). S2b pins a bounded input, `*p` for `p` a round trip of `&s.a` through `void *` to `int (*)[n][0]` with `n == 2`, `struct { int a[2][0]; int tail; } s`, whose block holds the probe byte |

Separately from validating the location, a variably modified `T`'s
designation records the snapshot type, its lengths taken from the saved
bounds as `vlaExact` gives them today.

**An unresolved ambiguous base** *(ruling R4.A)*. After normalisation,
an ambiguous pointer's decay asks 0 bytes, whether the array is fixed
or variably modified. It is judged as `ZeroPick` judges a zero-byte
argument. The pointer is valid both as the end of the lower block and
as the start of the upper one, when its candidates pass:
- both candidates are tested; when both are valid (`ZeroArg`'s `ambLo`
  and `ambHi`), as the reachable decays' invariant gives (below),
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
commit adds no row to section 4.1. Under the current invariants these
two branches are not even reachable from a decay. `IntToPtr.two`
starts with two object candidates, `Mem.norm` leaves an ambiguity
unresolved only while both are live, and `ZeroArg` then tests the same
conditions at their common, equally aligned address. S2c states this
reachability fact, tests the general relation on constructed memory,
and uses the end-to-end fixtures for `ZeroPick.both` and for the
already-normalised case.

**The decay's result** is specified apart from the pointer used for
validation. Validation uses the normalised pointer. The result is
always the original value `p`, as `Red.arrayDecay` returns it today:
- when `p` is a block pointer, the result is `.blk b off s'`, with `s'`
  the decay's `PtrSub`;
- when `p` is ambiguous, the result is the raw `.amb` with the same
  identifier, whether its ambiguity is unresolved, recorded as upper, or
  resolved to the lower block. Its `sub` is the decay's `PtrSub`
  computed for the upper interpretation (*An ambiguous base*, above).
  That computation is metadata construction only, separate from
  validation, and it is total, as all metadata construction is (below). Where the upper interpretation would
  fail its structural fit, case (b)'s premise `off + ext ≤ r.hi` (or
  `off < r.hi`), its metadata is `PtrSub.whole`. The location probe of
  the table above never affects the upper metadata, so C and the IR,
  which erases the probe, build equal raw `.amb` values. S2c pins an
  upper interpretation whose structural fit succeeds and whose location
  probe fails. When the ambiguity
  resolves to the lower block, `Mem.norm` gives `PtrSub.whole` there,
  as for any lower resolution. So a recorded-lower pointer that passes a
  fixed-size case (c) decay at the lower block's end returns the raw
  `.amb` with its identifier, whatever its upper metadata. S2c's
  recorded-lower fixture gives the upper interpretation a bound that
  fails case (b).

The result is not the normalised form, so:
- every copy of that value, fragments included, keeps the same choice
  identifier;
- reassembling a pointer from fragments of the decay's result and of an
  alias agrees on `Ptr.loc` and sees the recorded choice through
  `Mem.norm`. An `IntToPtr.two` value starts whole and case (c) leaves
  it whole, so the mixed-fragment control of S2c constructs the upper
  metadata explicitly at the `PtrSub.decay` constructor (a bounded upper
  interpretation), asserts that the two values' `PtrSub`s differ before
  mixing their fragments, and checks the recorded choice and the
  `PtrSub.whole` result; the ordinary ABI ambiguity stays the end-to-end
  identifier and no-commit control;
- no fresh ambiguity is minted.

A pointer whose ambiguity normalisation already resolved (a recorded
choice, or a dead candidate) commits nothing. A dead candidate is not a
choice, and the rule records none for it.

S2c's fixtures cover both spellings of the foreign empty row, `int (*)[2]`
and `int (*)[n]` with `n == 2`. In each, the decay records no choice, the
upper block is freed, and `p != 0` and an ABI read of `p` stay defined.
They also cover a recorded-upper and a resolved-lower ambiguity. For
each, the decay's result is mixed with a saved `.amb` alias by fragments,
and the reassembled pointer's ambiguity identifier is checked. The
fragments carry the same `Loc.amb` identifier but different `sub`s, so
the reassembled pointer must be `PtrSub.whole` on upper resolution. A
control with uniform `sub`s keeps the metadata.
A misaligned `void *` converted to a row pointer fails at the decay,
both as a block pointer and as a reachable ambiguous address, and
records no choice.

**Metadata construction is total.** Every constructor gives a result on
every input that the legacy checks accept, independently of whether the
final rules accept it. Where the final rules' case conditions fail,
for instance at a decay of `s.a[2]` for `struct { int a[2][3]; int
tail[3]; } s` (no row in case (a), and case (b) at its bound's end), the
metadata is `PtrSub.whole`. In S2a, which enforces nothing, the legacy
check decides and the step succeeds as today. From S2b, the final
validation refuses it. S2a pins the legacy success, and S2b pins its
flip. The same holds for a member formation that the legacy block check
accepts and S2b rejects.

**`&` and `*`** change nothing (`Red.addrOf`, `Red.deref`). `&*p` is `p`
(6.5.3.2p3), and `*p` of an array pointer is a designator whose decay is
judged above. So `*p` for `int (*p)[] = &s.data` decays by case (a),
even when the member is empty (#300, #783; #885 already accepts it).

**Complex parts** (`Red.complexPartLoc`). `__real__ z` and `__imag__ z`
keep the designator's bound, and keep today's checks (the whole complex
object's fit and alignment exception, and the commit by the complex
size). S2a pins that commit with a saved alias: a real half formed on an
unresolved ambiguous base adds 0 to the address but commits the base to
the upper block by the complex size, so a later `*(q - 1)` through the
saved ambiguous `q` is a use of the upper block before its start and
undefined, where a lowering that commits by the displacement would
accept it. The fixture also asserts that the result's upper
interpretation carries the complex-part designation (`part := true`),
in C and on constructed IR alike. A complex object has the representation of an array of two
elements of its real type (6.2.5p13), so the bound, which is a byte
range, is the same for the complex object and for its two parts. The
designation is first resolved to the complex object, as member
selection resolves a structure: `Des.resolve d off (_Complex T)`, so an
object-mode view of an enclosing object (a union reached by a downward
conversion, `&__imag__ *(double _Complex *)&u` for `union U { double
_Complex z; unsigned char bytes[16]; } u`) gives `u.z`'s path, which the
part's designation records, and both `Touch` (section 5.1) and the
qualifier anchor (section 5.2) use that path: `(u.z = 1.0) + *p` for a
saved `double *p` formed so conflicts as a same-owner pair (N12). S3 and
S4 pin the real and the imaginary half of this route. Without a
resolution, the part takes a fresh root over the complex object, as
member selection does. The designation
is then materialised to the complex object: if `d` is in elements
mode over an array of complex elements, `des' = {Des.setPath u d B.path
with elems := false}` (section 3, so a step resolution introduces is
recorded), so `&__imag__ a[0]` for `double _Complex a[2]`
designates `a[0]`, and the result has `part := true` *(round-11
checkpoint)*. Arithmetic and qualifier-only conversions keep `part`; every
other rule that builds a designation sets it to `false` (member
selection, decay, roots, and every other conversion). So a cast, such
as `(double *)&z` at the start of `z`, never forms a part. What the
access is of (the part or the whole) is derived at the access, from
`part` and containment in that object (section 5.1), so it survives
storing `&__imag__ u.z` and loading it back.

### 3.3 Arithmetic

`Mem.PtrAdd` on `.blk b off s` with byte offset `k`: both `off` and
`off + k` must lie within `[lo, hi]` of `bound s`, one past the end
included (6.5.6p8). The block checks (alive, an object, within the
block) stay as a separate premise. `s` is kept, except that `ev` is
cleared (section 3.5, *Identity evidence*), and the designated element
follows the offset (`ambZero`'s equation below clears `sub`'s `ev` the same way).
A value
an operation returns besides the computed pointer, such as the old value
of an atomic fetch-and-add or exchange, keeps its own metadata. S2a
makes this transition, so S2b changes no metadata.

An ambiguous pointer `.amb b₁ b₂ i sub`:
- `ambZero` keeps `sub` with `ev := none`, its single equation;
- `ambUp` is `PtrAdd` on the upper interpretation `.blk b₂ 0 sub`;
- `ambDown` is `PtrAdd` on `.blk b₁ (size b₁) PtrSub.whole`.

### 3.4 Accesses

`Mem.Resolve` of `n ≥ 1` bytes at `off`: `[off, off + n) ⊆ bound s`, as
well as within the block. So a nonempty access through a pointer still carrying its array's bound is
never made at one past that array (6.5.6p8); a widened pointer can reach
the same bytes under the retained block-level cases. The other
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
evaluated dimension vector. On an ambiguous
pointer, the rules apply to its upper interpretation (section 3.2). For
a conversion from `S *` to `T *` on `.blk b off s`, the first of these
rules that applies gives the result. An `.addr` operand carries no
`PtrSub` and converts as today, in C and the IR alike: a null pointer
converts to null (6.3.2.3p1, p4), and a nonzero address is decided by
today's alignment policy. S2a pins `int *p = 0; void *q = p; int *r =
q;` in C and the IR, and a nonzero misaligned `.addr` control. In the equations, `⟨b, d, e⟩` stands
for the `PtrSub` with bound `b`, designation `d` and evidence `e`. A sticky
designation (an empty flexible-like array, section 2.2) comes first:
case 1 and case 3 apply to it as written, and cases 2 and 4 give
`⟨none, s.des, none⟩`. `Des.resolve` is not run on it (it designates no
element, so it has no `B` to resolve from), and it is never rebased: a
`container_of` back to the structure through it stays block-level with
the sticky designation, as today's block-only rule judges it. So `(struct E *)(void *)e` for the nested-union example's
`e` keeps the block's bound, and `q + 1` stays formable when the outer
block holds a whole `E`. S2b pins this round trip beside the direct
decay, asserting the sticky designation and the absent bound right after
the conversion and after projecting the member. Every one of the
four numbered cases but case 2 also sets `part := false` in the
designation it gives, both rebase paths of case 4 and its last branch
returning `s.des` included (the function-to-function rule after case 4, *Function pointers come first*, is
separate and keeps the flags it has): only `__real__` and `__imag__` make a
part pointer, and only arithmetic and qualifier-only conversions keep
one, so `(double *)(void *)&__imag__ z` is classified as on main. S3
pins that round trip beside the direct casts. A named function's
pointer has `PtrSub.whole` (`f` and `&f`); an indirect designator
`*fp` keeps the metadata `fp` has, and `&*fp` is `fp` (6.5.3.2p3), which
the GNU object-to-function conversion below can make designated; and a conversion between
function pointer types keeps the metadata it has (6.3.2.3p8; calling
through an incompatible type stays undefined by its own rule). The
GNU/POSIX conversion between object and function pointers is case 4
below, by its existing conversion route, and can keep a designation,
except that the destination tests come first, as on every route: a
conversion from a function pointer to a character pointer is case 1
(`chr := true`) and to `void *` case 3. So for `int *p = &s.x; void
(*f)(void) = (void (*)(void))p; int *q = (int *)(unsigned char *)f;`,
`q` stays widened (R1), and `q[1]` reads a following initialised `int`
member as today; S2a pins `chr` and the bound after each cast (S2a
pins `&s.x` stored at a function-pointer type, reloaded through
`fnWhole` and converted back, asserting the intermediate function
pointer's widened metadata with no identity evidence, and the `s.x`
designation kept with the bound not restored, beside a named function
pointer as the whole control):

1. **To a character type** (any qualifiers; 6.3.2.3p7): `⟨none, s.des
   with chr := true, part := false, none⟩`, with no identity evidence. The bounds widen to the whole block and the
   designation is kept *(ruling R1)*. This comes first, so a qualifier
   conversion to `const unsigned char *` widens too. It is
   docs/C-SEMANTICS.md's existing reading that a character view reaches
   the whole object (c17-5).
2. **Qualifiers only, or a compatible pointee type, other than `void`**
   (6.3.2.3p2;
   `castPtr`, `addsQuals`, and a conversion that drops qualifiers): `s` is
   kept, `part` included, with `ev := none` (a case 2 source is not a
   `void` pointer, so it has no evidence; section 3.5, *Identity
   evidence*). So `(int *)&u.v` still designates the volatile
   `u.v`. For a variably modified pointee, the case is chosen by the
   evaluated dimension vectors (section 3), not by `tyCompat`, which
   matches a variable length with any fixed length: case 2 applies only
   when the source's and the destination's evaluated pointee shapes are
   equal, dimension by dimension (an unevaluated one matching any), and
   otherwise case 4, which resolves the designation as usual. So
   `(int (*)[n])a` for `int a[2][3]` keeps the bound when `n == 3` and
   widens when `n == 2`, and a later `(int (*)[m])p` with `m == 3` from
   that `int (*p)[n]` compares length 2 with 3 and takes case 4, which
   keeps it widened: a conversion to a non-`void` type records no
   evidence. The source's saved dimension operands are an
   input of `PtrSub.conv`, in C and in `ConvSub`, beside the
   destination's. S2a pins both single casts and the two-cast sequence,
   asserting the metadata after each.
3. **To `void`** (6.3.2.3p1): `⟨none, s.des with part := false, ev'⟩`,
   with `chr` unchanged. `ev'` is the identity evidence below: recorded
   from a bounded object pointer whose pointee is not a character type
   and agrees with its designation,
   `s.ev` from a `void` pointer (a conversion between `void` pointer
   types, 6.3.2.3p2), and `none` otherwise, a function pointer source
   included.
   This is why `memcpy(d, a, sizeof a)` works (section 3.7).
4. **To another type.** The first of these that applies gives the
   result. The first branch reads only `s.ev`, before any lookup: it
   applies whether or not `d` designates an object at `off` (a one-past
   pointer designates none, section 3). The rebase branches after it
   use `R = Des.resolve d off T`, for `s.des = some d`, and `B`, the
   object `d` designates at `off`, and apply only when both exist:
   - **an exact round trip**: the source is a `void` pointer type, the
     destination an object pointer type, `s.ev = some e` with `e.des =
     some _`, and `T` matches `e.ty` by the relation of *Identity
     evidence* below: compatible, qualifiers aside, with every length
     `T` states equal to `e.ty`'s, stated or evaluated (so evidence
     recorded at `int (*)[]` restores at `int (*)[]` and not at `int
     (*)[4]`, which 6.7.6.2p6 makes compatible with it but which says
     nothing about the object's length). The result is `⟨some
     e.bound, e.des with part := false, none⟩`: the bound and the
     designation the pointer had just before the conversion that widened
     it, restored together, so `PtrSub.Coherent` holds as it did then
     (N5, 6.3.2.3p1, p7), with `part` cleared as every conversion but
     case 2 leaves it (ruling at the round-11 checkpoint). Since the
     source is a `void` pointer, case 2 never precedes it;
   - **upward along 6.7.2.1p15, p16, from a bounded pointer**:
     `s.bound = some _`, and `R` is an ancestor of `B` reached by steps
     from a member to the structure of which it is the initial member,
     or to a union of which it is a member, only, where `B` is the object
     the pointer designates at `off` (in elements mode, the element
     there, so the first step from an element to its array is not one of
     these). The designation is
     *rebased* to `R`. If `R` is an element of an array, `des'`
     designates that array in elements mode (`path` the array's, `elems
     := true`); otherwise `des'` designates `R` (`path := R.path`, `elems
     := false`). `bound' = Des.boundOf des' R` *(ruling R2.1)*, computed
     over the rebased designation, not the incoming one, so that
     `PtrSub.Coherent` holds in `des'`'s mode: when `R` is the root view,
     `des'` is in object mode and the bound is `top`, which for a fresh
     root is the bound the pointer already had. 6.7.2.1p15 and p16 make
     the converted pointer point to `R`, and the path, which the
     designation's own formation built, gives the array `R` is an
     element of, so the bound has a positive witness (section 3). It
     contains `B`'s object, but it can be narrower than the bound the
     pointer had: than a flexible-like extent of `B`. For `union U {
     struct S { int a[1]; } s; int larger[8]; } u` under the default
     `flexArrays = 0`, `&u.s.a` ranges through the union's storage
     (section 3.8), while `(struct S *)&u.s.a` is bounded by
     `sizeof(struct S)`; member selection of `a` through it recovers the
     extent. S2b pins both. The result has `ev := none`;
   - **upward otherwise**: `R` is an ancestor of `B`, but the pointer is
     widened (`s.bound = none`, `d.chr` set or not), or a step on the
     way is from an object to an array of which it is element 0. The
     designation is rebased as in the previous case, for `Touch` and the
     qualifier checks, and the bound stays `none` *(ledger 188 G a)*: a
     widened pointer has lost the evidence that the conversions before
     it gave back the object `B`, and no C17 rule makes a pointer to an
     element 0, converted, point to its array (6.3.2.3p7 gives only the
     round trip). The result has `ev := none`. So `(union U *)(const
     unsigned char *)&u.c` for `union U { const unsigned char c;
     unsigned i; } u` designates `u`, and an aggregate load through it is
     judged as a load of the whole union (section 5.2), as without the
     character step. S4's whole-union load fixture has this variant and
     asserts the rebased path. A volatile `c` would make the union
     `VolIn`, which 3d's `Red.loadAgg` refuses before S4's decision; S4
     pins that variant's anchor through the qualifier query and the
     existing aggregate-load refusal separately. For case (b)'s fresh
     `int[2]` view at offset 0 of an incoming bound `[0, 16)` (extent
     `[0, 8)`), `(int (*)[2])` of its first `int *` is a step to an
     array of which the `int` is element 0: the designation is rebased
     to the view and the result is widened, with no evidence, so
     converting back to `int *` keeps the block's bound (case 4's last
     branch). S2b pins both conversions;
   - otherwise (`B` itself, a downward match, no match, or no
     designation): `⟨none, s.des.map ({· with part := false}), none⟩`,
     the bounds widen and the designation is unchanged but for `part`
     *(rulings Q1, Q2)*. So `(double *)(unsigned long *)&__imag__ z`
     has no part classification after the first cast; S3 pins it beside
     the `void *` round trip.

   `ev'`, case 3's evidence, is given by one ordered equation: first,
   `s.ev` when the source is a `void` pointer type (a conversion between
   `void` pointer types keeps it); otherwise `⟨S, dims, r, s.des⟩`, the
   evidence case 3 records, when the
   pointer is a bounded object pointer (`s.bound = some r`) whose
   pointee type `S` is not a character type and agrees with its
   designation (*Identity evidence* below: compatible, qualifiers aside,
   with the type of the object at `d`'s path, its element's under
   `elems`, the part's for `part`, lengths compared as case 2 compares
   them, a length open in the designation compared by its witnessed extent), and the conversion's source type is known, with `S`'s
   evaluated dimension vector, and `none` otherwise: every
   typed conversion node to a `void` pointer type that meets case 3
   records it, an explicit cast and every implicit one the frontend
   inserts (an assignment's, an argument's by its prototype, a return's,
   an initialiser's, a conditional arm's, 6.5.15p6, and a builtin
   argument's). No other case records evidence. So in `((int *)(k ?
   &s.x : (void *)&s.x))[1]` the first arm's implicit conversion records
   evidence as the second arm's cast does, and both arms give back `s.x`'s
   bound; S2b pins it for both values of `k`.

   **Function pointers come first.** A conversion between function
   pointer types (6.3.2.3p8) keeps the bound, designation and flags it
   has, with `ev := none`. A GNU conversion between an object and a
   function pointer type neither records nor restores evidence and
   clears any: it takes case 1 for a character destination and case 3
   for `void *` with `ev' = none`, and otherwise case 4's last branch.
   6.3.2.3p8 gives a round trip between function pointer types only; C17
   gives none for an object pointer through a function pointer
   intermediate.

**Identity evidence** *(ledger 188 G a, item 4, as narrowed at the
round-36 checkpoint; it replaces the earlier rule that a conversion
back to the designated type restores the bound)*. The C17 guarantee is
that a pointer converted to `void *`, or to another object pointer
type for which it is correctly aligned, and back again compares equal
to the original (6.3.2.3p1, p7; the conversion rules carry the model's
alignment policy).
Equality alone does not say which array a pointer points into: `&s.a[0]
+ 2` and `&s.b[0]` compare equal when `s.b` follows `s.a` (6.5.9p6), and
range over different arrays. So a bound comes back only where the model
knows that the value is the original pointer, converted out and back
with nothing else done to it, and the model knows that only in one
place: within the full expression that made the `void` pointer, on a value
obtained there without a reload (an assignment's stored copy has none,
while its value keeps it). `ev` carries that knowledge:
- *recorded* only by case 3: a conversion of a bounded object pointer
  whose pointee is not a character type to a `void` pointer type, from
  a known source type that agrees with the designation: compatible,
  qualifiers aside, with the type of the object at `d`'s path (its
  element's under `elems`, the part's for `part`), lengths compared as
  case 2 compares them, except at a position whose length is open in
  the designation: a step record `.flexLike none` (a declared `[]`), or
  the root's own array with no record whose root type is incomplete
  (`extern int a[]`, its extent the block's). There a length the source
  states is compared with the witnessed extent's element count
  (6.7.2.1p18's replacement array; the block's size for the root), not
  matched as open. This is the one recording predicate: a record
  `.flexLike (some n)` (a fixed `[n]` treated as flexible-like) is
  compared with `n`, as case 2 and the policy lookup read it, so at
  level 0 `(void *)&f.a` for `struct F { long n; int a[1]; } f`
  records for `int (*)[1]` whatever `a`'s modeled extent, and for
  `extern int a[];` defined `int a[3]`, `(void *)(int (*)[3])&a`
  records and `(void *)(int (*)[2])&a` does not; S2b pins both. For `union U { struct F { long n; int
  a[]; } f; int raw[4]; } u`, whose `u.f.a` extent holds two `int`s,
  `(void *)p` for `int (*p)[1] = &u.f.a` records nothing and for `int
  (*p)[2] = &u.f.a` records, S2b asserting `ev` right after each
  conversion; so a restoration gives back the source's
  enforced range, an inherited range of a fresh view included, at a type
  that agrees with the designation; it proves nothing more about the
  objects in that range. A compatible type stating a length its object
  does not have records nothing: for `struct { int a[2]; int tail[6];
  } s` and `int (*p)[] = &s.a`, `(int (*)[3])(void *)(q = p) + 1`
  (`int (*q)[3]`) stays widened and takes the 12-byte step, and so does
  `(int (**)[3])(void *)(q2 = p2) + 2` for `int (**p2)[] = &t.slot`,
  `int (**q2)[3]`, a pointer-object pointee whose step is 16 bytes on
  x86-64, where `slot` is an `int (*)[2]` followed by at least 16 bytes
  of storage;
  S2b pins both beside the agreeing `(int (*)[2])(void *)&s.a + 2`
  (restored, N1). The bounded value `(q = p) + 1` itself is case 2's
  and stays as the stop round had it (section 3.2's incomplete
  intermediary). R1 is unchanged: a conversion to a character type
  records nothing and clears any evidence, so a round trip through a
  character pointer stays widened (R1; section 4.3 names the later
  operations). A conversion to any other
  non-`void` type records nothing;
- *kept* only by a conversion between `void` pointer types (case 3 from
  a `void` pointer, any qualifiers) and by the value moves that stay
  within one full expression, whose results are not read back from
  storage: parentheses, `&*`
  (6.5.3.2p3: the result is as if both were omitted, so `(int *)&*(void
  *)&s.x` keeps it, as section 3.2's unchanged value says), the value of
  an assignment expression (the copy it stores has none), a comma's
  right operand, a conditional's second and third operands (6.5.15),
  and a selection that elaboration erases (`_Generic`, 6.5.1.1p3: the
  frontend substitutes the selected expression, so `((int *)_Generic(0,
  int: (void *)&s.x))[1]` is the ordinary round trip, pinned with
  initialised storage after `x`). A builtin whose result is specified
  to be the value of one of its pointer operands (`memcpy`, `memmove`,
  `memset`, `strcpy`, `strcat` and so on, 7.24) is a kept value move of
  that operand within the full expression. Of these the semantics
  models only `__builtin_memcpy` (`Red.memcpy`, `Red.memcpyZero`); the
  others are environment calls, whose results are ABI values and so
  `PtrSub.whole` (section 3.6), and no other such builtin is in the
  slice, so S2a's constructed-IR pin is `copy`'s alone;
- *used* by a conversion from the `void` pointer type to an object
  pointer type: case 4's first branch, when `T` matches `e.ty`, restores
  `⟨some e.bound, e.des with part := false, none⟩`; every other such
  conversion clears it (case 1 for a character type, case 4's other
  branches otherwise). *`T` matches `e.ty`* when `T` is compatible with
  `e.ty`, qualifiers aside, and every array length `T` states equals
  `e.ty`'s at that position (stated or evaluated, from `e.dims`): a
  length `T` leaves open (`[]`, `[*]`, unevaluated) matches any, and a
  length `e.ty` leaves open matches only an open one;
- *cleared* by everything else. In particular every store clears it: a
  stored pointer's fragments never carry evidence, so no load, typed
  reload, `fnWhole` decode, `Red.memcpy` copy, reassembly, atomic
  operation's old value or `va_arg` slot yields any. Argument passing
  stores the argument in the parameter's object, the K&R entry
  conversion included, and a return's value leaves the full expression,
  so neither carries evidence into the callee or back to the caller; a
  call's result has none, and so do other builtin results, and so does
  a GNU statement expression's result: `Step.stmtExprVal` forwards the
  value of its final expression statement, a full expression of its own
  (6.8p4), and clears its evidence, so `((int *)({ (void *)&s.x;
  }))[1]` stays widened (C only: the intake refuses value-producing
  statement expressions, `slice.expr`, while a statement-position one
  with no objects or value is admitted and yields no pointer; S2a pins
  it).
  Arithmetic clears it (a GNU `+ 0` on a `void *` included, and
  `ambZero`; section 3.3), as do member selection and decay, a
  conversion to or from a function pointer type, an integer or byte
  round trip, and the environment.

So the round trips that restore a bound are exactly `S *`, for an `S`
that agrees with the pointer's designation, to a `void`
pointer type (any qualifiers, through any number of `void` pointer
types) and back to a type matching `S`, within one full expression and
using the expression's own value, not one read back from storage. For a part pointer (`&__imag__ z`), the
bound restored is whatever bound the part pointer carried when it was
converted (the incoming array's range for `&__imag__ a[1]` in an array
of complex objects): 6.2.5p13 gives the part's representation and
alignment, and its arithmetic range is the GNU part rule's, in this
model (N5). Everything else keeps the widened view and is block-defined
where some reading of C17 bounds it: a round trip through one non-`void`
type whose conversion widened the pointer (`(S *)(U *)p` for an
incompatible `U`; `int *` to `const int *` and back is case 2 twice and
keeps the bound), one through two intermediate types, one whose
`void *` is stored first (`void *v = p; (S *)v`), passed, or returned,
and a conversion back after arithmetic. Section 4.3's case table names
each against the row whose full trigger it meets. Restoration has the
precedence of case 4: the function-pointer rule and the destination
tests of cases 1 and 3 come first, and a length that `T` states where
`e.ty` leaves it open fails the match. S2b pins, with `struct { int
a[4]; int b[4]; } s` so that the restored bound is narrower than the
block, and `s.b[2]` initialised so that every accepted load below
returns a value the fixture asserts: `((int *)(void *)&s.a[1])[5]` refused (restored), also through
`const void *`, and through two `void` pointer types in both qualifier
directions, `(int *)(const void *)(void *)&s.a[1]` and `(int *)(void
*)(const void *)&s.a[1]`, asserting the evidence on the intermediate
value and the restored bound; evidence recorded from `int (*p)[n]`
with `n == 3` cast through `void *` back to `int (*)[m]` restores for an
evaluated `m == 3` and not for `m == 2`, asserted right after the
conversion in C and on constructed IR (the comparison reads `Ev.dims`),
and from `int (*p)[n][m]` with `n == 2, m == 3` back to `int (*)[j][k]`
restores for `j == 2, k == 3` and not for `j == 3, k == 2` (equal sizes,
unequal shapes), asserted the same way; `((int *)(unsigned int *)&s.a[1])[5]` accepted (no
evidence at a non-`void` type); `void *v = &s.a[1]; ((int *)v)[5]`
accepted (stored); `int f(void *p) { return ((int *)p)[5]; }` called as
`f(&s.a[1])`, and `((int *)g())[5]` for `void *g(void) { return
&s.a[1]; }`, accepted (argument and return); `(int *)(k ? (void
*)&s.a[1] : (void *)&s.b[0])` restoring each arm's own bound; `(int
*)(v = (void *)&s.a[1])` restored, while `(int *)v` in the next
statement is not, with a volatile `v` (asserting the result, the stored
fragments and the volatile store event's projected value) and an
atomic `v` (the assignment's new-value result restoring, against an
atomic exchange's old-value result, which is a load and does not); `((int *)(0, (void *)&s.a[1]))[5]` restored through
the comma (6.5.17p2); in C, `((int *)(*slot() = (void *)&s.a[1]))[5]`
restored under the schedule that evaluates the right operand before
the call producing the left, while the stored copy has none (6.5.16p3); and a whole-pointer store of an evidence-bearing
value whose fragments have `ev = none`, in C and the IR. Also pinned:
the elements-mode one-past row pointer `int (*q)[3] = (void *)(s.a +
2)` for `struct { int a[2][3]; int tail[3]; } s` (`q - 2` defined, `q +
1` not); evidence recorded at `int (*)[]` restoring at `int (*)[]` and
not at `int (*)[4]`, checked right after the cast; `(int *)(void
*)&s.a[0][0]` for `struct { int a[2][3]; int tail; } s` restoring the
first row's bound, so `+ 4` is undefined (6.5.6p8), beside `(int *)(int
(*)[3])&s.a[0][0]`, which stays widened; a GNU `+ 0` on an
evidence-bearing `void *` clearing it, in C by the GNU expression (its
intake refusal pinned by a `VoidPtrTests` guard S2a adds for the exact
evaluated `(void *)&s.x + 0`, which main refuses with `slice.expr`) and on
constructed IR by `ptrAdd .plain` and by `ptrAddDyn` fed an
evidence-bearing operand directly; and, with its source spelling refused by the intake (`slice.complex`)
and so pinned in C and on the constructed IR sequence of section 8.2, a
part pointer `&__imag__ s.z`, with enough aligned
storage after `z`, cast through `void *` and back, whose `+ 2` stays
inside the block but past the restored bound. N5 rests on reading the
value a round trip gives back as the original pointer itself, not only
as an equal one. That is the reading under which `((int *)(void
*)&s.a[1])[5]` indexes `s.a`, and the conversion clauses state the
guarantee as an equality only. So N5 is listed with that reading
(section 4.1), and is measured by S2b's corpus gate like every other
row. Where the evidence is missing, the model adopts neither that
reading nor its converse ("never restore"): it keeps the block's bound,
so its verdict is the defined one, which is more defined than C17 under
the original-pointer reading, and each such case is named in section
4.3's case table.

Member selection and decay set `chr := false` in the designation they
build, and clear `ev`. So a conversion bounds a pointer only on an exact
round trip, by its evidence, or on a bounded pointer's upward step along
6.7.2.1p15, p16. A downward conversion, to an initial member, widens and
keeps the designation, and the accesses and member selections through it
resolve downward at the access, widened. Consequences:
- `struct S { int first, second; }` and `struct { struct S a[2]; int
  tail[4]; } t`: `struct S *r = (struct S *)(void *)&t.a[1]` is an exact
  round trip, so `r` is bounded by `t.a` again: `r - 1` is defined, `r +
  1` (one past) is formed, and `r + 2` is not (N5). `(struct S *)(int
  *)&t.a[1]` widens with the designation of `t.a`'s elements kept and no
  evidence, so its `+ 2` is formed within the block (section 4.3).
- `(union U *)&g.i` rebases to `g`, bounded, and `->c` selects `g.c`
  (6.7.2.1p16). `(union U *)(void
  *)&g.i` rebases the designation to `g` and stays widened, so `->c`
  designates `g.c` with the block's bound.
- For `union U { int x, y; } a[2]`, `(union U *)&a[0].x` rebases to `a`'s
  elements, so `((union U *)&a[0].x + 1)->y` designates the declared
  `a[1].y`.
- `v = *(union U *)&u.c` loads `u`, rebased: it is judged as a typed
  aggregate load of the whole union (section 5.2), not as a read of the
  member `c` alone. (A store through it would be a constraint violation
  when `c` is `const`: the union is then not a modifiable lvalue,
  6.3.2.1p1, 6.5.16p2.) A `memcpy` from the same pointer is judged by
  3c's and 3d's checks, which case 1 does not refine.
- `*(int *)&u` for `union U { volatile int v; unsigned char b[4]; } u`
  widens with `u`'s designation; the access resolves downward to `v`, and
  the qualifier check starts there (section 5.2).
- `(int *)(void *)&a[1]` for `int a[4]` is an exact round trip and is
  bounded by `a` (N5), while `(int *)(unsigned char *)&a[1]` (R1),
  `(int *)(unsigned int *)&a[1]` (a non-`void` intermediate) and `(int
  *)(unsigned int *)(void *)&a[1]` (two intermediate types) stay
  widened, as does `(int *)v` for a `void *v = &a[1]` (stored).
- expat's `((const struct normal_encoding *)enc)->type[i]`, with `enc`
  pointing to the initial member of a `struct normal_encoding`, rebases
  upward and designates its `type` array, declared when the object is.
  It is bounded only when `enc` is bounded, a pointer the unit formed
  and passed on without a widening conversion; through a whole `enc`
  (from the environment, for example) the selection keeps the block's
  bound, as today.
- `(struct S *)&u` for `union U { struct S a, b; } u` resolves to nothing
  (two candidates) and widens; `->x` makes a fresh root (section 3.2).

The alignment check of `ptrToPtr` is unchanged. Its `fromVoidPtr`
exemption (c17-4) stays; section 4.3 says why.

`Conv.intToPtr` and `Mem.IntToPtr` give `PtrSub.whole` (a `.blk` result)
or `.amb`. `Conv.ptrToInt` reads only `Ptr.loc`.

### 3.6 Bytes, memory and the environment

- A pointer stored whole keeps its bound and designation: its fragments
  carry the `Ptr`, with `ev := none` (a store clears identity evidence,
  section 3.5). `__builtin_memcpy` (`Red.memcpy`) copies the fragments,
  so its copy keeps them too. A member reached through a loaded pointer is
  therefore designated (c17-100).
- **`va_arg` at a character or `void` pointer type.** `VaArgOK` admits
  the interchange of character pointers and `void *` (7.16.1.1p2), and
  `Red.vaArgReg` and `Red.vaArgOvf` return the decoded pointer. A slot
  of the units' areas records the promoted argument type (`vaSlots`).
  When that type is compatible with `T`, `va_arg` performs no
  conversion and the metadata is kept (`PtrSub.conv` is not run; were it
  run, case 1 would win): an `unsigned char *` from a non-trailing `unsigned char
  a[2]` member retrieved as `unsigned char *` stays bounded: `p + 2` is formable, one past (6.5.6p8),
  and `p[2]` cannot read the next member (N2). Only the exception converts,
  by the destination type: case 1 for a character pointer `T`, case 3
  for `void *`. A slot of a foreign area (`VaEnvArea`) has no type
  record, and its fragments can still be designated (a unit can store
  or copy a designated pointer into environment-owned storage), so its
  result is the decoded pointer converted by case 1 or case 3 when `T`
  is a character or `void` pointer type, and kept otherwise. These
  conversions, and the exception's, know only the destination, so they
  never record evidence, and a slot's fragments carry none (section
  3.5), so no `va_arg` result has any; a function pointer `T` decodes by
  `fnWhole` when the fragments reassemble as a whole pointer. S2a pins the two outcomes, a bounded fragment and a
  reinterpreted one, in the register and the overflow areas. S2a pins
  the exact-type control and both directions of the exception in the
  register and the overflow areas, and a foreign-area slot filled by a
  unit's store and by a unit's copy. The `va_list` cursors are decoded
  too, before the argument: `VaListGet`'s `reg_save_area` and
  `overflow_arg_area`, through `VaPtrField`, are decodes at their field
  type `void *` and take `PtrSub.reload` at `void *` (its
  reinterpretation rule below: widened, the designation kept, as no
  ancestor has type `void`, and no evidence), so a cursor holding a bounded character
  pointer's fragments keeps today's verdict. The overflow route's
  pointer, which it builds from the block and offset it extracts for
  the load and for the write-back, is `PtrSub.whole`, as today. S2a pins
  the cursor fragments separately from the returned argument's: a
  register cursor holding the fragments of a bounded pointer to the
  first eight bytes of an area with an initialised slot at offset 8 and
  `gp_offset == 8`, and the overflow cursor's write-back, asserting
  the metadata `VaPtrField` returns for both fields; S2b adds the
  register route's verdict with the narrower raw fragments. These fixtures are C-only: the
  lowering refuses `va_arg` today (`SliceRefs`), and no PR of this design
  lowers it. The PR that does carries the obligation that the IR's
  `va_arg` decides as C does, which needs the slot's recorded promoted
  type, or the fact that it is a `VaEnvArea` slot, in the IR
  (7.16.1.1p2).
- **Reassembly** (`wholePtr`, `Decode.ptrWhole`). The fragments of a
  pointer are compared by `Ptr.loc` and fragment index, not by the whole
  `Ptr`. If all fragments also agree on `PtrSub`, the result has it; if
  their locations agree but their `PtrSub`s differ (a pointer assembled
  from the bytes of `&u.a` and `&u.b`, 6.2.6.1p4, 7.24.2.1p2), the result
  has `PtrSub.whole`, as wide as today. This applies equally to `.amb`
  fragments, whose location includes the choice identifier `i`. Two
  ambiguity values with equal candidates and addresses but different
  identifiers have different locations, so `wholePtr` fails on fragments
  mixed from them, and the existing decoders apply unchanged: the
  integer-byte route (`Decode.ptrInts`) where integer bytes are
  available, `Decode.ptrIndet` where a committed candidate is dead, and
  for function pointers `fnWhole` and `fnInts` alike. S2a pins this as
  the negative case of its reassembly fixtures.
  S2a tests this boundary apart from the store rule, on constructed
  uniform fragments carrying an evidence-bearing pointer: the object
  and function pointer decodes keep the bound and designation their
  dispatch allows and return no evidence.
  Every pointer this shared decode and reassembly boundary yields
  (`wholePtr`, `Decode.ptrWhole`, `Decode.ptrInts`, `fnWhole`,
  `fnInts`; `Decode.ptrIndet` yields `.mixed`, no pointer) has `ev := none`, set at the boundary itself, so
  no decoder or caller can carry evidence out of a byte read.
- **The reload type.** The type a pointer was stored at is not recorded,
  and its representation may be read at another pointer type: a
  `memcpy` of a `struct H *` into a `struct S *` object, or a union of
  the two pointer types, where `struct S` begins with `struct H h`
  (6.2.5p28, 6.2.6.1p4, 6.7.2.1p15, 7.24.2.1p2, 6.5.2.3p3). So a typed
  decode of an object pointer `T *` that reassembles a whole pointer `p`
  returns `PtrSub.reload ctx T p`, over the decoded `Ptr` (its location
  and `PtrSub` `s`; for `.amb`, the upper interpretation's) with the
  context `ctx` of section 3 (the acting unit's tables, `stepMap`, and
  `T`'s evaluated dimension vector):
  - `s` unchanged when `s.des = none`, or when the designated view
    already has the type, bounded or widened alike, tested first (one
    *same-type* predicate for both): `B`,
    the object `d` designates at the pointer's offset (in elements mode,
    the element there; for a part pointer, the part), is compatible
    with `T`, qualifiers aside; or the offset is the one-past position
    of the designation: in object mode, one past `d`'s object, with `T`
    compatible with that object's type (an `int (*)[2]` one past `s.a`
    for `int a[2]`); in elements mode, one past the array at `d.path`,
    with `T` compatible with its element type (an `int *` at `s.a + 2`);
    for a part pointer, the part's end, with `T` compatible with the
    part type (`&__imag__ z + 1`), for bounded and widened inputs alike.
    This is a reload's own endpoint test; conversions have none
    (section 3). Both alternatives, the object and the endpoint, compare
    with case 2's dimension comparison (evaluated lengths from `T`'s
    dimension vector), so constructed reloads of the same bounded `int
    (*)[3]` fragments at `int (*)[n]` keep the bound for `n == 3` and
    not for `n == 2`; S2a asserts both before any decay. A same-type
    reload, of a one-past pointer too, keeps the bound: `&s.c + 1` for
    `struct S { unsigned char c, next; } s` stored in an `unsigned char
    *` and reloaded still cannot read `next` (N2), and `p - 1` stays
    defined. A stored part pointer keeps `part` (N12), at its one-past
    endpoint too: for a part pointer, `T` compatible with the part type
    at the part's end (`&__imag__ z + 1`) keeps `s`. S3 pins `double
    *end = &__imag__ z + 1`, saved, reloaded and stepped back by `end -
    1`, for the N12 conflict. S4 pins the N8 part anchor with `double
    *end = (double *)(&__imag__ u.z + 1)` for a `volatile double _Complex
    z` member of a union with an overlapping plain alternative (the
    qualifier-only cast keeps `part`; the initialiser alone would drop
    the qualifier, 6.7.9p11, 6.5.16.1p1): `end - 1` recovers `part`, 3d
    accepts the saved-pointer access, and S4 refuses it;
    A widened pointer that meets the same-type predicate keeps its `s`,
    `part` included at the part's endpoint: S3 pins, beside the bounded
    `end` above, a widened part pointer `double *end = &__imag__
    *(double _Complex *)(void *)&u + 1` for a union `u` with a `double
    _Complex z` and an overlapping byte array, saved, reloaded and
    stepped back, keeping `part` for the N12 conflict of `(u.z = 1.0) +
    *(end - 1)`. A reload never restores a bound, and a stored fragment
    has no evidence (section 3.5);
  - otherwise, a reinterpretation at another type, bounded or widened:
    `⟨none, des', none⟩` with `part := false`, `chr := true` when `T` is
    a character type (unchanged otherwise), and `des'` the designation
    case 4 would give for `T` *without its bound*: rebased to an
    ancestor `R` of `B` that `Des.resolve d off T` finds along the
    same-address chain (the enclosing `struct S`), and otherwise
    unchanged *(ledger 188 G a)*. It is case 4's function, with the
    bound and the evidence dropped, not a rule of its own. Reading the
    representation at another type is not a conversion (6.2.5p28,
    6.2.6.1p4), so neither a 6.3.2.3 round trip nor a 6.7.2.1p15, p16
    step bounds the result; the designation follows the view, so that
    `Touch` and the qualifier checks judge the object the reloaded type
    designates. For `struct S { volatile struct H h; int tail; }` as the
    active member `s` of a union with an overlapping plain character
    array, `volatile struct H *h = &u.s.h` copied into a `struct S *p`
    designates `u.s`, and `*(unsigned char *)p` is a byte of the
    unqualified `s`, left to 3d by Q-E, not of the volatile `h`. S4 pins
    it from a bounded and from a widened `h`. Member selection through
    the result resolves along the designation, widened (section 3.2).
    A saved pointer whose designation's type differs from its own (a
    downward cast `(struct A *)&u`, a character pointer `(unsigned char
    *)&u`) finds no ancestor and keeps its designation, as its
    conversion did. S3 pins an already-widened part pointer reloaded at
    its own type (`part` kept) and at another type and back (`part`
    cleared).

  It runs at every typed decode of a pointer value from memory, before
  the value is used: an ordinary and a volatile load (`Red.load`,
  `VolStep`); the old value of a pointer read-modify-write, ordinary,
  volatile and VLA (`Red.ptrCompound`, `VolRMW`), before the arithmetic,
  so `(p += 0)->y` agrees with `p = p + 0` (6.5.16.2p3); an aggregate
  rvalue's member decode (`memberVal`); an atomic value read
  (`AtomicStep`), whose reloaded value feeds the comparison of a
  compare-exchange, the arithmetic of `AtomicRMWNew` and the returned
  value and label, while the raw write-backs (`casOkWB`, `casFail`'s
  `CasWriteBack`) copy the original fragments unchanged; and an asm
  operand read (`AsmArgs`). `Red.vaArgReg` and `Red.vaArgOvf` keep their
  own rule above, and the qualifier checks are unchanged. S2a pins a
  pointer atomic RMW (`cell += 0` on `_Atomic(struct S *) cell`, seeded
  with the fragments of an initial-member `struct H *` designating
  `s.h`, so the reload widens and rebases the designation to `s`; the
  value used and the value written are each asserted to have the
  absent bound, the designation of `s` and no evidence) in C (S2b adds the
  verdict: an `_Atomic(int *)` at a nontrailing `int a[2]` followed by
  storage, `cell += 3` refused by `Mem.PtrAdd`, 6.5.6p8, beside the
  fetch operation by the same byte displacement, `3 * sizeof(int)` on
  the GCC-header route, which keeps its address arithmetic,
  7.17.7.5p3),
  the returned old pointer of a constructed IR `armw.xchg` (the IR has
  no pointer arithmetic RMW; its parity passes to the PR that lowers
  it), and both write-back routes. In the IR, `load` and
  `vload` of a pointer carry the C pointee type and its dimension
  operands in an S2a payload (the IR's pointer type has no pointee), and
  apply the same function; so do the constructed atomic load and RMW
  instructions. The dispatch is one shared function of the decoded kind
  and the payload type, the same for C's decodes and the IR's `load`,
  `vload`, `aload` and `armw`: a function-pointer decode (`fnWhole`)
  keeps the reassembled `Ptr` and its bound and designation unchanged
  (6.3.2.3p8 governs its later use), and an object or `void *` decode takes
  `PtrSub.reload`. S2a pins, on constructed IR and in C, the raw
  fragments of a bounded `int *` read at a function-pointer type and
  stored in another function-pointer cell, whose stored fragments keep
  the bound. Compare-exchange, `memberVal` and asm have no IR
  lowering today (the lowering refuses `.asm`, and `Instr` has no asm
  instruction), so their fixtures are C-only and their IR obligations,
  this one and section 7's eventful asm parity, pass to the PR that
  lowers each route, as for `va_arg`.

  So `p->y` after `__builtin_memcpy(&p, &h, sizeof p)` for `struct H *h
  = &s.h` designates `s.y` (the reload rebases the designation to `s`)
  and is defined, with the block's bound, as is `struct S out = *p`.
  S2a pins, in C and the IR, the `memcpy` and the union routes to the
  enclosing structure (the union's two loads read equal bytes at one
  address and must give different metadata), the compound-assignment
  route, the one-past character reload, a same-type `memcpy` that keeps
  the member's bound, and a `void *` converted from a bounded pointer,
  stored, reloaded and converted back, which stays widened.
- A byte-wise copy through character reads exposes the fragments and
  reads integers (`Decode.int`, `ExposeFrags`). Reloading them as a
  pointer goes through `IntToPtr` (`Decode.ptrInts`), so the result has
  `PtrSub.whole`. This is the byte round trip, through integer-valued
  character bytes; an intrinsic copy of the fragments is not one.
- **The environment.** A foreign `memcpy`, and every other environment
  write (`EnvOps.write`), writes integer bytes, as today. `OfAbi.ptr` and
  pointer bytes the environment writes decode as `PtrSub.whole`. Foreign
  startup storage (`EnvBytes`), which holds whole pointer fragments
  written by neither route, requires their `PtrSub` to be
  `PtrSub.whole`: S2a adds that conjunct, so a foreign `p = &a[1]` in the
  initial memory is a whole pointer and `p[-1]` stays defined (6.5.6p8).
  S2a pins it, asserting that the decoded startup value's `PtrSub` is
  `PtrSub.whole`, since `p[-1]` alone succeeds under the array's bound
  too. `EnvOps` and `AsmOps` update the actual memory byte-wise,
  so an unrelated foreign write leaves untouched designated fragments
  intact, while the contracts' inputs are the erased views below. `ToAbi`
  reads only `Ptr.loc`. Nothing the environment, an asm contract or a
  library contract is given can show a designation:
  - `Mem.envView`, the memory view the environment's contracts and
    `AsmContract.pre` receive as an input, maps every stored fragment's
    pointer to `PtrSub.whole`; the operations themselves run on the
    execution memory;
  - `AsmContract.pre` also receives the operands as `List (Option Val)`
    (`Env.lean`); these are projected the same way (`Val.erase`: a pointer
    value, and every fragment inside an aggregate or mixed byte value, to
    `PtrSub.whole`), while the execution state keeps the actual values;
  - `AsmContract.allowed` receives the ABI operands, the history and
    the event, with no memory argument (`Env.lean`);
  - the external contracts receive `AbiVal`s or `ArgView`s, with
    `Mem.sharedView`. That is a separate projection, not built from
    `envView`: its byte predicate reads integer values under the sharing
    and placement rules.

  Each projection reads only `Ptr.loc`, integers or erased values, and
  S2a checks that none reads a `PtrSub`.

  S2a proves each contract's precondition, its success and its failure,
  invariant under changing only the `PtrSub`s of fragments and values,
  and relates old contracts to new ones: a new contract is the old one
  read through the erasure, and the erasure commutes with the old
  `envView`, operand and history projections (an old state and its new
  counterpart give the contract equal inputs), as C17-PROFILE section
  5.2 states for PR 4. So S2a's unchanged-definedness claim holds. S2a
  pins acceptance and refusal for one contract, comparing a stored
  pointer's location with an operand's, on related old and new states.
- When `Mem.norm` resolves an ambiguity, it gives the `.amb` value's
  `sub` for the upper block and `PtrSub.whole` for the lower one
  (section 3.2). `Mem.commit` is unchanged. `Conv.intToPtr` and
  `Mem.IntToPtr` make `.amb` values with `PtrSub.whole`.

### 3.7 `memcpy(d, a, sizeof a)`

`a` (`int a[4]`) decays to `⟨[0, 16), ⟨0, 16, u, int[4], [], true, false,
some [0, 16), false, false⟩, none⟩`. The frontend converts the call's destination to
`void *` and its source to `const void *` (`Elab/Body.lean`) when they
are not already of those types. Each operand is converted on its own.
The decayed `a` is an `int *` designating `a` in elements mode, so its
conversion gives `⟨none, des, some e⟩`, with `e` recording the pointee
type `int`, the bound `[0, 16)` and that designation (section 3.5). The
destination records evidence only under case 3's conditions: bounded,
of a non-character pointee type that agrees with its designation, with
its own bound and type. A `d` from `malloc` is whole and records none,
and so does the decay of a nontrailing `unsigned char a[2]`. The copy reads
the pointee bytes and does not use the evidence. Its result is the
value of the destination operand (7.24.2.1p3; `Red.memcpy` and
`Red.memcpyZero`, and the lowering's reuse of the `copy` operand), a
kept value move of section 3.5, so it keeps the operand's evidence. So
`(int *)__builtin_memcpy(&s.a[1], &src, sizeof src) + 2` for `struct {
int a[2]; int tail[4]; } s` restores `s.a`'s bound and is undefined;
S2a pins the result's metadata for a zero and a nonzero length, in C
(the intake refuses a used result, `memcpy_value_discarded` in
IntakeTests, pinned separately) and on a constructed IR sequence that
uses the operand after `copy`, which itself has no result, asserting
equal metadata on both sides. The intrinsic intake also requires a conversion node on each
operand. An operand already of the parameter type, such as a saved `const void
*` source, is not converted again: it keeps the metadata it has, which
is widened when it came from a conversion to `void *`. S2b pins that
route in C and on a constructed `copy` with the same pointer values;
the intake refuses it (`checkMemcpyPtr`, `slice.expr`), pinned
separately (section 8.2).
For `__builtin_memcpy(d, a, sizeof a)`, `Red.memcpy` resolves 16 bytes within the whole block, which is defined
when the library's other preconditions hold (live, disjoint, the
destination writable). The same holds for `__builtin_memcpy(&s.a, src,
sizeof s - offsetof(S, a))`, which also executes `Red.memcpy`. The
semantics has no intrinsic rule for `memset` or `memmove`: those calls,
an external `memcpy`, and `qsort`'s byte swaps go through the
environment's contract (section 3.6), whose byte policy is the same
whole-object view, as today: the contract sees the erased pointers and
whole-block locations, so the interface permits a copy of the full
range for `memcpy(d, a, sizeof a)` (`Contract.any` does not require
one; the external fixtures supply the copy contract or check a linked
library execution). The qualifiers of both are judged as today,
by 3c's and 3d's checks (section 5.2).

S2b adds end-to-end fixtures, each also checking the converted pointers'
`PtrSub`:
- `__builtin_memcpy(d, a, sizeof a)`, elaborated by the frontend and
  lowered, checking every copied element: once for a root array and
  once for a member array;
- the same calls to the external `memcpy`, through its contract, for
  the root array and for the member array (`memcpy(d, s.a, sizeof
  s.a)`), each checking the whole copied range after the ABI projection,
  and each failing if the call took the intrinsic route;
- `__builtin_memcpy(&s.a, src, sizeof s)` with `a` at offset 0,
  smaller than `s` and not trailing (`struct { int a[2]; int b; } s`),
  the fixture asserting `&s.a`'s bound `[0, 8)` before the conversion.
  Its copy span exceeds that bound, so a conversion that kept the bound
  would fail it. This tests the model's
  retained whole-block copy allowance for a widened pointer, which is
  broader than the ordinary `memcpy(d, a, sizeof a)` case: the copy
  rules (7.24.1p1, 7.24.2.1p2) access the arguments as character arrays,
  and the model takes those arrays to be the whole block, as today. That
  is today's copy rule, kept unchanged; c17-5 names the ordinary
  character-pointer arithmetic, not this copy.

### 3.8 One past the end, flexible array members, zero-length arrays

Throughout this section, the bound given for a member or an array is
the one a bounded base with a designation that is not fresh gives.
Through a widened base that keeps the designation and its root, the
same layout witnesses (`famElem`, `Sub.trailElem`) hold; a fresh root
gives the witnesses of its own root view under the acting unit's
policy (the mixed-profile fixture's levels 0 and 3 differ), and the bound is the base's (section
3, *Positive witnesses*), so bytes past an array's extent can lie inside
the enforced range there; the decay of an empty flexible member and the
zero-size-element exception (an array of zero-size elements, below) are
the exceptions, with no bound through any base (section 3.2, case (a),
item 2, and the zero-size precedence).

- **One past**: for a pointer with a bound, `off = hi` is a valid result
  of arithmetic and of `&a[n]` (6.5.3.2p3). It compares equal to the
  start of an object that immediately follows the array in the address
  space (6.5.9p6). Through that bound it cannot be dereferenced (3.4),
  selected through (3.2), or decayed by case (b) (3.2). A whole or
  widened pointer is judged by the block, and case (c) decays a fixed
  array at the block's end (section 3.2).
- **Flexible array members** (6.7.2.1p18): the member's bound runs from
  its offset to its flexible endpoint (`Des.flexEnd`: the innermost
  enclosing union's end, or the root's `lim`), in whole elements. For a structure in
  untyped storage (`malloc`), the root is the fresh one made at the first
  member selection, unbounded since `p` is whole, so `p->a[k]` is
  bounded by the allocation as today, also after a conversion back from
  `&p->n`.
  An empty member's decay is defined (case (a)) and gives the whole
  block's bound with the designation kept, so what follows is judged by
  the block checks, as today (section 2.2). For a member of array type
  (`int rows[][2]`), its first row decays too, by case (a′) with case
  (c)'s request (0 bytes for a fixed row, the run-time size for a
  run-time one).
- **Trailing arrays and `Profile.flexArrays`** *(ruling Q3)*. The levels
  are GCC's `-fstrict-flex-arrays`: level 0 treats every trailing array
  member as flexible, level 1 those declared `[]`, `[0]` or `[1]`, level 2
  `[]` or `[0]`, level 3 only `[]`. The default is 0. The levels are
  GCC's, but this design's trailing-path rule below asks the array
  itself to be a structure member, while GCC 11.5's `-fsanitize=bounds`
  also exempts an array that is a direct member of a union (it emits no
  check for `p->a[i]` on `union U { int a[1]; int cap[2]; }`, and one
  when that union is a non-final structure member): a no-trap result
  for a direct union member says nothing about this design's rows. A member array is
  *trailing* when it is the last member of its structure, and every step
  of its path above it in the root view is to the last member of a
  structure or to a member of a union, with no `.element` step: a
  structure that is an array element, or a non-final member, has no
  trailing array, so a trailing array never reaches into a sibling
  element when the root view keeps the `.element` step. A whole pointer
  to `a[0]` from the environment has no such step: member selection makes
  an unbounded fresh root (section 3), so there a trailing array of
  `a[0]` is bounded by the block and reaches the following elements, as
  today (a kept more-defined case, under c17-98 and c17-14's remainder). Through a bounded, non-fresh base, a flexible-like trailing array's bound runs to its flexible endpoint (`Des.flexEnd`)
  like a flexible member's; its declared length is not a bound. S2a adds
  the layout rule for its elements beyond the declared length
  (`Sub.trailElem`, of the element type, inheriting the array's
  qualifiers, like `famElem`), so that the selection-side layout
  witnesses and that
  bound agree; through a widened base (K4a's `r->in.f.a`, section 3.2)
  the witnesses stop at the same endpoint while the enforced range is
  the block's. `Sub` and `Leaf` have no profile argument today, so the
  rule takes an explicit policy: `Sub` and `Leaf` gain an argument `fx :
  FlexPolicy`, the set of array paths of the root view to treat as
  flexible-like, and `trailElem` applies only to a path in `fx`.

  For a designated query, `Sub`, `Leaf` and `subAt?` use a
  path-sensitive layout lookup through `Des.flex`, not a replaced type
  or table entry (the root `QualType` is a composite index, `Sub.member`
  reads the field type from the composite table, and the same `struct
  F` may occur under another path): at each recorded array step on the
  designation's path, the field's array type is read as the record's,
  `.fixed n` by `T[n]`, which is not in `fx` (so `famElem` sees no
  flexible member there and `trailElem` does not apply), and `.flexLike
  n?` by the declared array, `T[]` when it has no length, whose path is
  in `fx`. Offsets are unchanged, since `CompMatch` accepts only pairs
  of equal layout. The legacy queries pass the empty policy and the
  unprojected type, so their witness sets stay today's. So in the B-to-A
  route of section 3 (B's root type `data[]`, A's record `.fixed 1`)
  no witness exists for `data[1]` at byte 10, while in the A-to-B route
  (A's root type `data[1]`, B's record `.flexLike none`) `trailElem`
  gives it. A third unit that knows only the element pointer type, with
  no declaration of the enclosing array, reads the record it was
  passed, so the projection needs no declaration in the acting unit.
  S2a pins the presence and absence of the `data[1]` witness on both
  routes and in such a third unit.

  `trailElem` also covers the union extent of section 2.2: for a path in
  `fx` that is a flexible member of a structure that is a union member,
  it gives the elements past the member structure's size up to the end
  of the innermost union containing the structure, `Des.flexEnd`, as
  `Des.boundOf` does for that member, so a bound that designation
  supplies (a bounded, non-fresh base) and the witnesses agree; through
  a fresh or widened base the witnesses are the same and the range is
  the base's or the block's. S2b's nested-union fixture compares the actual bounds of
  `u.in.f.a` with the witness set: both stop at `u.in`'s end, so
  `u.in.f.a[1]` is neither bounded nor witnessed when `u.in` holds only
  `a[0]`. `famElemIn`
  keeps its own fit condition, unchanged. This form of the union extent
  was accepted after round 4.

  Every designation query passes the policy computed for the
  designation: its recorded `Des.flex` for the steps it has, and the
  acting unit's declaration and level for the steps the query appends
  (section 3; the defining declaration never enters, ruling on #1254).
  These are `Des.boundOf`, `Des.extentOf`, `Des.resolve`, `Des.holder`,
  `Des.flexEnd`, `Des.declPath`, member selection and decay. S4's
  designated check takes two inputs from different sources: the
  anchor and the extent it may reach from the designation's policy
  (6.7.2.1p18, a selection's question), and the qualifier witnesses
  from the definition (6.7.3p6, p7, an object's question): `Block.ty`'s
  view with the defining declaration's flexible members at the defining
  unit's level, and for an `objEnv` block, whose definition is unknown,
  the declared view with the possibly flexible arrays of section 3,
  whose witnesses section 5.2 drops. A byte the selection reaches that
  the definition makes padding has no element witness. So for `union {
  struct F { long n; char tag; const char data[]; } f; unsigned char
  raw[16]; } g` declared in A and defined in B with `const char
  data[1]`, at level 3, A's store through a `const`-dropped `(char
  *)&g.f.data[1]` is within A's extent, and byte 10 is padding of B's
  definition, so it keeps 3c's result over `raw` (defined); in the
  reverse pair (A `[1]`, B `[]`), A's `g.f.data[1]` is N2 by A's
  selection before any qualifier, and a byte-10 write through
  `(unsigned char *)&g.f` is judged by B's definition, whose element
  there is `const` but not named by that anchor (section 5.2's sweep,
  row 3: 3c's). S4 pins both directions with the plain `raw`
  alternative. S3's producers and owner test read the selection-side
  lookup, the declared view only translating indices into the block's
  unit (section 5.1's eligibility rule). So for `union U { struct F { int n;
  struct E { unsigned f : 1; } a[1]; } s; unsigned cap[8]; } u` at level
  0, `p = &u.s.a[1]` is both bounded and witnessed through
  `Sub.trailElem`, and S3 translates both the owner and the field path
  of `(p->f = 1) + *(unsigned char *)p`, which conflicts (N10). S3 pins
  that pair, and for the cross-unit form (A `struct F { long n; int
  tag; struct E data[]; }`, B defining `g` with `data[1]`, the union's other alternative
  `unsigned char raw[32]`, both `F`s of size 16), A's `p = &g.f.data[1]` at byte 16
  has selection-side owner and field paths, so the same pair in A
  conflicts (N10) though B's definition has padding there, beside the
  different-alternative control `(p->f = 1) + g.raw[16]`, defined. Only
  the legacy fallback queries, the 3c and 3d fallbacks
  included, pass the
  empty policy. Since `famElem` and `famElemIn` are not changed, every
  fallback witness set is exactly today's. S2a proves the lemma that,
  under the empty policy, the new `Sub` and `Leaf` coincide with the old
  ones.

  The level of each step is that of the unit that appended it, recorded
  in `Des.flex`, so that every unit computing a bound for one
  designation computes the same one; the defining unit's declaration
  does not make an array flexible-like (section 3, ruling on #1254). S2b pins the levels with a
  table-driven fixture: trailing `[]`, `[0]`, `[1]` and `[2]` under each
  level, checking formation, one past, and a nonempty access separately,
  plus a trailing array inside an array element.

  `flexArrays` is a profile field, and every route that rebuilds a
  unit's profile carries it. S2a adds it to `Profile`, built from the
  driver's `-fstrict-flex-arrays=N` (default 0), and to each record:
  - the AST record: `profileJson` writes it as a number, and
    `profileOf?` accepts a record only if the field is present and is 0
    to 3, rebuilding the profile with it;
  - the unit record in the object's ELF note (`UnitRecord.Record`): a
    new field, with the format version bumped, which
    `CUnit.replayDriverOptions` reads back, so separate-link checking
    rebuilds the unit at its own level rather than from `std` alone;
  - a frozen package's manifest: an optional field, absent meaning 0,
    GCC's default when no flag is given, which frozen compilation reads
    beside the edition. The manifest is the pinned frontend's
    `Pinned.Manifest`, whose parser rejects unknown members, so the
    schema, parser, validation and canonical encoding are a frontend
    change that S2a consumes through the pin. Until it lands, frozen
    packages compile at level 0 and frozen replay refuses a nonzero
    level. The canonical encoding omits the default, so an old manifest
    keeps its digest and its existing pinned record; S2a tests old
    manifests with their existing pinned records, and manifests at levels 0 and 3
    through the actual parser and replay.

  A record of the older format, or with the field missing or out of
  range, is refused, never defaulted (the manifest's documented default
  aside). S2a pins a mixed-profile link (units at levels 0 and 3)
  after replay, both from AST records and from separately compiled
  objects, checking each unit's bound of the same trailing `[1]`, the
  fresh root formed in an acting unit of the other level (section 3), and
  the refusals of a missing field and of level 4.

  The copies must also agree, since two levels can give identical
  assembly and different bounds. Source replay (`AstRecord.checkSource`)
  checks that the AST record's level equals the ELF unit record's, and
  frozen replay (`checkFrozen`) that it equals the manifest's, as both
  check the edition today; the checked image is built from the AST
  record's profile once they agree. S2a adds valid-but-different
  refusals (`0` against `3`) for both routes.
- **Zero-size elements** (GNU `int a[2][0]`, an array of empty
  structures): the offset does not determine the element, so the decay of
  such an array, and member selection into such an element, give
  `PtrSub.whole`, bounded by the block as today. This exception comes
  before every case of member selection and decay but the sticky ones,
  so no element identity is recovered from the offset afterwards. The
  precedence is one for both the probe and the metadata: a sticky
  designation is kept (case (a′)), with the zero-size row's probe,
  validated against the block only; otherwise the result is
  `PtrSub.whole`. So for an empty `struct F { int n; int a[]; } f`,
  `*p` with `int (*p)[2][0] = (void *)f.a` keeps the sticky designation
  with a block-only probe; S2b adds this case to the zero-size fixture. This is distinct from an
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

N1 to N4 apply only to pointers that carry a bound. A whole base, from
the ABI, `malloc`, a static initialiser or an integer or byte rebuild,
and every pointer derived from it by member selection, decay or
conversion through its unbounded fresh root, stays judged by the block
alone, as today. Those routes stay under c17-14's remainder *(ruling
Q-K)*; their precision is #1094's. So does every pointer derived from a
widened one, until an exact round trip gives its bound back, and every
bound computed from a fresh root is its base's (section 3, *Positive
witnesses*; ledger 188 G a; whether a conversion keeps, widens or
restores it is section 3.5's).

| # | Case | Example (isolating) | C17 | Anchors updated (part) | PR |
|---|---|---|---|---|---|
| N1 | forming a pointer past a member array, a row, or a non-array object, beyond one past or before its first element | `s.a + 3` for `struct { int a[2]; int b; } s`, so that `a` is not trailing; `a[0] + 4` for `int a[2][3]`; `&s.a + 2` for `struct { int a, b, c; } s`; the lower edge, `&s.x - 1` for `struct { int w, x; } s`, with the defined control `(s.a + 2) - 1` for the first example's `s`; each evaluated and discarded (a static initialiser's address constant, 6.6p9, keeps `PtrSub.whole` and is not in this row: R5, #1041) | 6.5.6p7, p8, J.2; for a GNU zero-length `int a[0]` that the profile does not treat as flexible (outside C17 by 6.7.6.2p1), `a + 1` is refused by the model's empty range for that extension, read with 6.5.6p8 | by operation: `s.a + 3`, past a member array, c17-14 (formation); `a[0] + 4`, c17-17 (row index) and c17-104 (rows); c17-98; the lower edge `&s.x - 1` and `&s.a + 2`, beyond one past a member taken as an array of one, c17-14's formation clause as widened by ledger 194 (section 4.3, K1c, K1d) | S2b |
| N2 | an access at one past, or beyond, a member array, a row or a non-array member, the pointer's formation being defined | `*(s.a + 2)` for `int a[2]` followed by `int b`; `*(a[0] + 3)` with `a[1][0]` initialised (main reads it; the fixture asserts the old value and that the new failure is the bound's, as for every N1-N5 load example, N5's `s.b[4]` included); `(&s.x)[1]` for `struct { int x; int y; } s` with `y` initialised, where the block-only rule reads `y` and `&s.x + 1` stays formable | 6.5.6p8 (no `*` of one past), J.2 | c17-14, c17-17, c17-98, c17-104 | S2b |
| N3 | member selection, including a non-volatile bit-field designator (`BFAt`'s composite resolution; a volatile field's designator reduces unchecked, section 3.2), through a pointer one past its array, or with the structure overrunning its bound; and, separately, a complex part formed through a one-past pointer to a complex element (`Red.complexPartLoc`'s probe) | `(&arr[3])->m` and `(&arr[3])->f` for `struct S arr[3]` as a member followed by a member at least `sizeof(struct S)` long, so that main's composite probe succeeds for both the ordinary and the bit-field designator (asserted); `&__real__ *(z + 2)` for a member `double _Complex z[2]` followed by a full `double _Complex` | 6.5.2.3p3, p4, 6.5.6p8 for member and bit-field selection one past; for the overrun arm, 6.3.2.1p1 (an lvalue that does not designate an object) with 6.5.3.2p4 and 6.5.2.3p3, p4 for `->`; for the complex part, GNU's `__real__`/`__imag__` extension read with 6.5.6p8 | member and bit-field selection: c17-35 as extended by ledger 197 (section 4.3, K1e; #1263); S2b narrows it by the enforced-fit condition and appends that caveat. The complex part's probe (`Red.complexPartLoc`) is not 197's: the intake refuses parts (`slice.complex`), and the PR that lifts it carries its row with K3's | S2b |
| N4 | decay of an array designator one past its bounded array, or overrunning its bound | `*(&s.a2[2])`, that is `s.a2[2]` decayed, for a member `int a2[2][3]` followed by enough members that the block has the bytes | 6.5.6p8, 6.5.3.2p4, 6.3.2.1p3 | c17-104 (decay), c17-160 for bounded pointers in N4; for a run-time row, S2b's c17-1084-1 update adds the bounded/widened caveat (bounded case (b) refuses `p = a[0] + 2`'s decay for `int a[2][2][n]` at the inner array's end, while K2v's widened route keeps the evaluated `sizeof *p`), with `slice.vla` still refusing it | S2b |
| N5 | an exact round trip gives back the bound the pointer had: a bounded pointer of non-character pointee type that agrees with its designation converted to a `void` pointer type (through any `void` pointer types) and back to a type matching its own, within one full expression, using the expression's own value, not one read back from storage (its identity evidence; section 3.5, case 4's first branch gives the precedence and the length rule) | `((int *)(void *)&s.a[1])[5]` for `struct { int a[2]; int b[8]; } s`; `(struct S *)(void *)&t.a[1] - 2` for `struct S { int i, j; }` and `struct { long pad[4]; struct S a[2]; } t`, whose `pad` keeps the old `- 2` within the block (both stay inside the block, so today's rule accepts them); the controls `((int *)(unsigned int *)&s.a[1])[5]`, a non-`void` intermediate, and `void *v = &s.a[1]; ((int *)v)[5]`, stored, stay defined | 6.3.2.3p1, p7, read as giving back the original pointer, not only an equal one (section 3.5, *Identity evidence*); 6.5.6p8; for a part pointer's round trip, 6.2.5p13 for the part's representation and alignment, with the GNU part rule's arithmetic range | by operation: the access `((int *)(void *)&s.a[1])[5]`, c17-14 (its alias clause, for that pointer); the formation `(struct S *)(void *)&t.a[1] - 2`, before the first element, c17-14's formation clause as widened by ledger 194 (section 4.3, K1c) | S2b |
| N7 | modifying a `const` member through a designation that keeps it, by an ordinary store (scalar, character or typed aggregate; a builtin copy keeps 3c's result, section 5.2) | `*(int *)&u.x = 1` for `union { const int x; int y; }`; `*(struct S *)&u.c = src` for `union { const struct S c; struct S w; }` (the table in section 5.2 gives each case) | 6.7.3p6 | c17-15 (designated cases); c17-6, a copy's case, stays named; c17-7 not retired *(ruling R3)* | S4 |
| N8 | an access through a non-volatile lvalue of the program to a volatile object whose designation was kept (ordinary accesses only: every builtin consumer keeps 3d's result, section 5.2) | `int *p = (int *)&u.v; *p` | 6.7.3p6 | the anchor 3d adds for its candidate rule (C17-PROFILE 4.3's "designation lost" case); if 3d adds none, S4 first adds the case to c17-6's body and summary row | S4 |
| N10 | a known representation byte access unsequenced with a bit-field access whose bits that byte holds, one of them a write *(ruling Q9)* | `(s.f = 1) + *(unsigned char *)&s` | 6.5p2, with the reading of `(x = 1) + *(unsigned char *)&x` | c17-29, c17-34 (its dependent form `((unsigned char *)&s)[s.a++ - 1]`), c17-114; #217's interim rule | S3 |
| N12 | a same-owner part and whole pair that `Des.part` makes match and main's syntactic classifier (`isPartLv`, `lvThrough`) does not: an access through a part pointer, unsequenced with an access of the whole complex object, one of them a write (a write of the whole with a read of the part, and a write of the part with a read of the whole), whatever route the part pointer took: stored and loaded, pointer arithmetic (`*(&__imag__ z + i)` with `i == 0`, where main recognises only a literal `+ 0`), or the selected arm of a conditional whose other arm defeats `isPartLv` | `double *p = &__imag__ z; (z = 1.0) + *p`; `(z = 1.0) + *(&__imag__ z + i)`; `(z = 1.0) + *(k ? &__imag__ z : q)` with `k` true; the real half, and parts of complex array elements | 6.5p2, with the model's reading of 6.2.5p13 (a part is an element of the complex object) | the C-SEMANTICS entry for complex parts under *Unsequenced accesses* (`isPartLv` sees no part through a load); S3 adds the case to it first if it is not named | S3 |

N11 is not used either. It was the bit-field designator's commit of an
ambiguous base, moved to #1093 with its consumers and the dead-fragment
read repair it needs first *(ruling Q-J)*.

N9 is not used. It was the commit of an ambiguous decay that asks
bytes, dropped after review round 4 *(ruling R4.A)*: an ambiguous
decay asks 0 bytes (section 3.2).

N6 is not used either. It was a byte read through a member reached
through a loaded pointer into another object, made `repr`. Under the
principle of section 5.1 (the round-6 pause ruling), such a touch has
no declared path and keeps today's classification, so the row is gone
and c17-100 stays named unchanged.

The fixtures also isolate each premise's edge with constructed
inputs whose block checks pass: for N3, a composite starting inside the
bound and overrunning its end (`lo ≤ off < hi < off + size`), through
member selection, the bit-field fit and the complex-part probe
separately; for N2, an access
starting inside the bound and crossing its end. The volatile failures
assert their event prefixes too: `p += 1` on an `int *volatile p` one
past a bounded member array emits the read and no write (N1, by
`VolRMWReadEvs`); the array is not the last member, and enough storage
follows it for the write to succeed under the old rule, so the fixture
fails if N1 is missing, and S4's N7 store through a saved `volatile unsigned
*` to a `const volatile` member emits no write.

Each PR that adds rows has one table per row, giving the obligation, the
fixture showing today's defined step and its flip, the mutant that
restores the old premise, and the anchor updates, body and summary row
*(ruling R2)*.

### 4.2 Newly defined, where today is undefined

| # | Case | C17 | Today | PR |
|---|---|---|---|---|
| D1 | a byte member, or a byte element of a member array, reached through a pointer with a declared designation, unsequenced with an overlapping wider member | 6.5p2, 6.2.5p20 | *A byte member reached through a pointer*: the syntactic routes are refused by `slice.union-addr`; a pointer from foreign code or a form outside the refusal reaches today's conflict and is fixed by S3 only where both touches carry declared paths (section 5.1) | S3 |
| D2 | the syntactic forms `lvRepr` flags conservatively: `*(k ? &g.c : q)` when both arms designate `g.c`, `*(&g.c + (1 - 1))`, and the conversion back to an enclosing union `((union u *)&g.i)->c`; fixed in an execution only where both touches carry declared paths, so the selected arm must carry one (a foreign `q` to `g.c` keeps today's classification) | 6.5.15p4, 6.5.6p8, 6.7.2.1p16 | *The classification is syntactic and conservative*, `Slice.checkBackCast` | S3 |
| D3 | distinct members of a union with the same size and offset, both with declared designations; and an aggregate access of one alternative against an access of a member of another, of any sizes (a read of a larger `u.a` and a write to `u.b.f`, which today match through the aggregate's bit touches) | 6.2.5p20, 6.5p2 | *Union members of the same size at the same offset*: the syntactic routes are refused by `slice.union-unseq`; other routes reach today's conflict and are fixed by S3 only with declared paths on both touches; S3 adds the aggregate-against-member route of other sizes to that entry's body and summary row | S3 |
| D7 | a character access through a pointer to a structure or union whose byte lies in a character member that pointer can designate, unsequenced with an access of another member: `((u.i = 1) != 0) + *(unsigned char *)&u` and `(u.f = 1) + *(unsigned char *)&u` for `union U { unsigned i; unsigned char c; unsigned f:1; } u`, by any route to the pointer | 6.7.2.1p15, p16 (the converted pointer points to the member), 6.5p2 under D3's reading. 6.3.2.3p7 also gives a byte of the union's representation, under which the pair could conflict, and which reading applies is open, so S3 names D7 as a more-defined entry, safe under either reading, as D5 is (no optimisation may assume the accepted pair unreachable) | `lvRepr` makes the byte a representation access, which conflicts | S3 |
| D5 | a representation byte of one union member, unsequenced with an access of another member, both declared and their paths diverging at the union's member step: `(u.a = 1) + *(unsigned char *)&u.b` for `union { unsigned a, b; } u` | 6.2.5p20, 6.5p2, 6.3.2.3p7, under D3's reading that distinct members are distinct objects. Whether a representation byte of `u.b` is the same scalar object as `u.a` is open, so S3 names the case as a more-defined entry in any case, which is safe under either reading *(ruling R3.2)* | `lvRepr` makes the byte a representation access, which conflicts | S3 |
| D6 | the designated decay of an empty flexible member through a run-time view, incomplete or complete: `*p != 0` for `int (*p)[n] = (void *)&s.r`, `n == 1`, `struct S { long tag; int r[]; } s = {0}`, and for `int (*p)[1][n]` of an empty `rows[][2]` with `n == 2`, as well as the incomplete-rows form that follows. Case (a) matches (the outer length differs or is incomplete) and asks 0 bytes, where #885 asks the run-time size and refuses at the end of `s`; the whole-pointer route is the refused control. The request depends on the designation, not on the bound, so it is 0 whether the pointer arrives bounded or widened. The three spellings differ in state: in `int (*p)[n] = (void *)&s.r` the evidence records `int[]`, and the evaluated `[n]` states a length it leaves open, so the match fails and `p` is stored widened; in `int (*p)[1][n]` of `rows[][2]` the evidence records `int[][2]`, and the stated outer `[1]` cannot match its open `[]`, so `p` is stored widened too; in the incomplete-rows form below, `int[][n]` with the evaluated `n == 2` matches the recorded `int[][2]` and `p` is stored bounded by an exact round trip. The load of `p` in `*p` is a reload at its own type, which meets the same-type predicate in each case (section 3.6) and keeps that state. All three ask the same zero-byte probe. The incomplete-rows form: `*p != 0` for `int (*p)[][n] = (void *)&s.rows`, `n == 2`, `struct S { int n; int rows[][2]; } s` with the block ending at `rows`. The address carries an object-mode designation of `s.rows`, its evaluated row type matches, and case (a) asks 0 bytes, where post-#885 `decayExtent` asks one run-time row and refuses at the block end | 6.7.2.1p18, 6.3.2.1p3: the pointer is formed, and no element is accessed | refused by #885's VLA entry | S2b |

D4 is not used. It was the decay of an empty flexible member through a
pointer; #885, which merges before S2b (Q-M), accepts every fixed-row
route it named. The run-time-row route through a whole or foreign
pointer, with no designation, takes case (c) and stays refused under
#885's VLA entry; S2b keeps it as a regression control beside D6, the
designated run-time-row route, which S2b newly accepts.

### 4.3 What stays as it is

- **More-defined entries kept**, with their scope stated:
  - New entries this design adds take the anchors `c17-1037-4` onward (`c17-1037-3` is the K&R entry below),
    in the order their PRs add them. The rows `c17-1037-1`, the
    hypothetical element's accesses (more defined), and `c17-1037-2`,
    its formations at or past the block's end (`&e->x` at the end,
    refused by the composite fit alone, and `&e->y` or `q + 1` past it;
    less defined, blocking #1061), were written here and landed on main
    separately (#1137, #1218; ledger 188 G a), as did `c17-1062-1`. They
    name main's behaviour; implementing #1061 and #1062 is separate
    work. The implementing PRs check main's text for them.
  - the outer-length decay of section 3.2 under a mismatch C17 leaves
    undefined: for `int a[3] = {7}; int n = 4; int (*p)[n] = &a;`, the
    initialisation requires compatible pointee types, which unequal
    evaluated lengths are not (6.7.6.2p6), and post-#885 the decay of
    `*p` asks 16 bytes of a 12-byte block. The surviving designation
    selects case (a) and its zero-byte probe, while the reload is widened,
    so accesses use the block's range (no enforced array bound on this
    route), and `(*p)[0]` returns 7. The same holds for the
    explicit cast `int (*p)[n] = (int (*)[n])&a;`, which 6.3.2.3p7
    permits; the decay of `*p` then forms an lvalue of type `int[4]`
    where no such object exists (6.3.2.1p1, p3), which C17 does not
    define, and the entry covers it too. S2b names it (with the next
    anchor, `c17-1037-4` onward) and pins this initialisation, the
    matching assignment and the explicit cast, each with its old refusal
    and its new acceptance in a 12-byte block. The saved `p` is read
    back by a reload at `int[4]`, evaluated, of a widened pointer
    designating `int[3]`: a reinterpretation that finds no ancestor and
    keeps the designation (section 3.6), so the decay of `*p` still
    takes case (a) and asks 0 bytes;
  - c17-5: a character pointer derived from an element or a member
    ranges over the whole block *(ruling R1)*. A pointer converted back
    from it to a non-character type stays widened, and its later
    operations are named by the row of their own kind (c17-14 for a
    member, c17-17 for a row), not by c17-5;
  - c17-14's remainder: pointers converted to another, non-character
    type that is not along their designation (punned pointers, ruling
    Q1) are bounded by the block. So are downward conversions along it:
    for `struct S { int first, second; } s`, arithmetic through
    `(int *)&s` uses the whole block, though 6.7.2.1p15 identifies
    `first` and 6.5.6p7, p8 give its scalar bound. S2b's update of c17-14
    names this case in the body and in the summary row. Also kept at the
    block's bound, or at a fresh root's base's bound, where some reading
    of C17 bounds them more narrowly *(ledger 188 G a; section 3,
    Positive witnesses)*: member selection and decay through a widened
    pointer, whose designation is kept (`(&((struct S *)(unsigned char
    *)&s)->x)[1]`); a conversion back without identity evidence (a round
    trip through a character type, R1, through one non-`void` type or
    two intermediate types, through a function pointer type, one whose
    `void *` was stored, passed or returned first, one after
    arithmetic, and a typed reload at another type); an upward conversion of a widened
    pointer, and one through an array's element 0 (`(int (*)[3])&a[0][0]`
    for `int a[2][3]`); and a fresh root's member selection and case (b)
    decay, which narrow nothing below their base's bound. S2b names
    each under the row whose full trigger it meets, sorted by the kind
    of bound as the case table below sorts the evidence routes (c17-14
    for members, c17-17 and c17-104 for rows, c17-1084-1 for K2v, c17-98
    for K4a; K1c to K1f, K3, K4b and K5 as that table says, the table
    being the complete list); and c17-14's and c17-17's subtraction
    and relational comparison between distinct members or rows stay
    block-level for every pointer, designated or not *(ruling Q4)*;
  - **The cases identity evidence leaves block-defined** *(round-36
    checkpoint, ledger 188 E a)*. Under the narrowed rule of section
    3.5 a pointer converted back without evidence keeps the block's
    bound. The routes are a round trip through one non-`void` type
    whose conversion widened the pointer (`(S *)(U *)p` for an
    incompatible `U`, not a case 2 qualifier step), and a `void *` round trip whose value is stored
    (a variable, the stored fragments a `memcpy` copies, which carry
    none, while the builtin's result keeps its destination operand's
    evidence by section 3.5's builtin-result rule, an atomic's old
    value), passed (an argument,
    K&R entry, `va_arg`) or returned before the conversion back. They
    differ from a restored bound only where that bound is narrower than
    the block. By the kind of the bound, each case joins a row only if
    it meets that row's full trigger (the same operation, baseline and
    observable boundary); the check against the row's text is the last
    column but two. A fresh view's inherited bound is K1 or K2 as its
    base's is.

    | # | Bound | Example | Row, and its check | Reachable | Obligation |
    |---|---|---|---|---|---|
    | K1a | a member array | `void *v = &s.a[1]; ((int *)v)[5]` and `(int *)(unsigned int *)&s.a[1] + 3`, for `struct { int a[2]; int b[8]; } s`, with `s.b[4]` initialised and the loaded value asserted | c17-14: the access is its alias clause (`s.a[i]` reaching `s.b`; arithmetic "bounded by the complete object (the block), not by the member"), the discarded formation its formation clause (past the member array's bounds); baseline 6.5.6p8, J.2; boundary the block | today | S2b's c17-14 update names it |
    | K1b | a scalar member | `void *v = &s.x; ((int *)v)[1]` for `struct { int x; int y; } s`, with `s.y` initialised and the loaded value asserted | c17-14: its alias clause, with its lead-in "not by the member" (6.5.6p7 makes `x` an array of one); baseline 6.5.6p8; boundary the block | today | S2b's c17-14 update names it |
    | K1f | a typed read or write through a widened pointer, at or past one past a member array or a member, or before its first element, reaching padding of an enclosing object (the structure, a union's tail, or another element of an enclosing array) rather than another member | `void *v = s.a + 3; return *(int *)v;` for `struct S { int a[3]; long tail; } s` on x86-64 (bytes 12 to 15 are padding), the whole representation first set from a zero-filled byte array by `__builtin_memcpy` (k1f); `q->a[3]` for a widened `struct S *q`; the bounded control `*(s.a + 3)`, refused (N2); the lower edge, `void *v = s.a; return ((int *)v)[-3];` for `struct S { char tag; long x; int a[2]; int tail; }` (bytes 4 to 7 are padding; k1f3), also as a store, for a scalar member through `&s.a`, and as `q->a[-3]`, beside the bounded control `s.a[-3]` (N1); another element's padding, for `struct S s[2]` (the first example's `S`) with the representation set by `__builtin_memcpy`: `void *v = s[0].a; return ((int *)v)[9];` (stored, so widened; the bound asserted absent before the access) reaches bytes 36 to 39, `s[1]`'s padding, and `void *v = s[1].a; return ((int *)v)[-3];` bytes 12 to 15, `s[0]`'s, also as stores and as `q[0].a[9]` through a `q` cast through `unsigned char *`, beside the bounded controls `s[0].a[9]` and `s[1].a[-3]` (N1) and the exact in-expression round trips `((int *)(void *)s[0].a)[9]` and `((int *)(void *)s[1].a)[-3]`, which restore the bound (N1, negative controls); and a union's tail, `p[3]` in a confined helper passed `(int *)(unsigned int *)u.a` for `union U { int a[3]; long l; } u` (bytes 12 to 15), with the whole representation first set by `__builtin_memcpy` and the returned value asserted | c17-14's alias clause as extended by ledger 201 (a): "a load or store past, or before the first element of, a member array or a member taken as an array of one (6.5.6p7), that reaches the enclosing object's padding", with this example, cross-referenced from c17-98; baseline 6.5.6p8 (and 6.3.2.1p1: the padding holds no `int` object); boundary the block. The one-past formation `s.a + 3` is valid (6.5.6p8) and needs no row; the load is ledger 201's. "The enclosing object" is read as any object enclosing the member array, the outermost included, so padding of another element of an enclosing array, which lies in that array object's representation, is the same clause (the coordinator's reading of ledger 201; the row names "the padding of an enclosing object (an array of structures included)" with the `s[2]` example). The lower edge is the same clause read in the other direction, as ledger 194 reads c17-14 for formation: the row names "past, or before the first element of," with the k1f3 example (admitted by lean-cc today); its before-start formation is ledger 194's. The stop round's restoring conversion refused the `void *` route | today (probe k1f.c, admitted by lean-cc at main c7a30c39e) | the extended clause lands on main in ledger 201's docs PR; S2b pins the populated-padding fixture beside the bounded control |
    | K1c | formation before a member array's first element, or before a member | `void *v = &t.a[1]; struct S *q = (struct S *)v - 2;`, for `struct S { int i, j; }` and `struct { struct S pad[2]; struct S a[2]; } t` with `pad` initialised | c17-14, as widened by ledger 194 (a): its formation clause names "the evaluation, without an access, of pointer arithmetic from a member array or from a member (an array of one element, 6.5.6p7) that produces a pointer before its first element or beyond its one-past position, provided the result remains in the same live object block or exactly one past that block", with `t.a - 1` among its examples; baseline 6.5.6p8, J.2; boundary the block. The access `q->i`, reading the `int` `t.pad[1].i`, meets its alias clause. S2b's c17-14 update adds that this holds only for pointers the model keeps at the block's bound, which the design reads as including a fresh view's inherited bound wider than the C17 member range (a fresh `int[2]` view at byte 8 inside an inherited `[4, 16)` of a 24-byte block forms `p - 1` at byte 4, before the view's first element, and refuses `p - 2` at byte 0, which only the inherited bound rejects) | today (main's intake admits both the stored `void *` route and `t.a - 1`) | the widened clause is on main (#1258); S2b's c17-14 update names the route and the fresh-view reading |
    | K1d | formation beyond the one-past position of a member treated as an array of one (6.5.6p7), scalar or aggregate (`void *v = &t.first; (void)((struct E *)v + 2);` too) | `void *v = &u.x; (void)((int *)v + 2);` for `struct { int x, y, z; } u`, with `(int *)v + 1` as the defined control | c17-14, as widened by ledger 194 (a), whose formation clause names a member taken as an array of one, with the `&u.x + 2` example (K1c above); the discarded pointer makes no access. Main already admits the plain `&u.x + 2` | today | as K1c: the clause is on main (#1258), and S2b's c17-14 update names the route |
    | K1e | a member designation by `.` or `->`, evaluated, including as the operand of `&`, whose base designates no object of the base type: one past, before the first element of, or beyond a member array, or a non-array member taken as an array of one (6.5.6p7) (N3's case); the examples are address-only, isolating the designation, and a later access through it is judged by its own premises and rows (K1c's `q->i` shows both) | `&(s.a + 2)->x` for `struct E { int x; }; struct S { struct E a[2]; struct E tail; } s` (n3a); `&(&s.a + 1)->x` for a non-array `struct E a`, also through a stored `void *`; `&(s.a - 1)->x` with storage before the member and `&(s.a + 3)->x` with storage after it; the widened union selection `void *v = &u; union Outer *r = v; struct F *p = (struct F *)(union Inner *)r; return &p->a[1].x;` (k4d) | c17-35 as extended by ledger 197 (a) (#1263): "treating a member designation through a pointer that points at no object of its aggregate type as unreachable", with the examples `((union U *)&x)->c` and `&(s.a + 2)->x`, one past a member array; baseline 6.5.2.3p4 and 6.3.2.1p1 (an evaluated lvalue designating no object; `&` cancels only `*` and `[]`, 6.5.3.2p3); not c17-14, which shares only the block boundary. Main defines it: `Red.member` steps at the member's offset from the base type's layout, provided the whole base structure or union fits from that address in the same live block. The formations themselves are c17-14's: `s.a + 3` by its forward member-array clause, `s.a - 1` as K1c, by the clause as widened by ledger 194; the address-only selection after them is c17-35's | today (main admits n3a, k4d and the three related spellings) | S2b appends the enforced-fit caveat: "Since S2b, the whole base composite must also fit within the bound enforced at that selection, where the selection is checked (a volatile bit-field's designator reduces unchecked); a pointer without a carried bound is checked against the block (widened selections, whole pointers, static initialisers, flexible-like trailing arrays)", which leaves defined the selections whose pointers carry no bound (widened selections, whole pointers, every static initialiser, R5) and, separately, those that pass the enforced bound itself: `&f.a[1].x` for `struct E { unsigned char x; }; struct F { long n; struct E a[1]; } f` at `flexArrays = 0` starts from a bounded root, and the trailing array's witnessed extent includes `f`'s tail padding, so the composite fits the enforced bound. The volatile bit-field designator keeps section 3.2's timing control: for `p->f = stop()` with a volatile `f` and `p` one past a bounded member array, the designator-first order reaches `stop()`'s event |
    | K2 | a row of a multidimensional array, whole or a member | `int a[2][3]; void *v = &a[0][1]; ((int *)v)[3]`, with `a[1][1]` initialised and the loaded value asserted; `(int *)(int (*)[3])&s.a[0][0] + 4` for `struct { int a[2][3]; int tail; } s` | c17-17: "assuming that an index ... stays within one row"; baseline 6.5.6p8 for the row; boundary the block; c17-104 for a decay one past a row | today | S2b's c17-17 and c17-104 updates name it |
    | K2v | a row reached through an evaluated VLA view | `sizeof *p` for `int a[2][2][n]; void *v = a[0] + 2; int (*p)[n] = v;`, whose operand is evaluated (6.5.3.4p2) and whose frontend-modelled decay fits the next row | c17-1084-1's baseline (6.5.3.4p2, 6.3.2.1p3, 6.5.6p8) | no: `slice.vla` | the VLA lift carries the fixture and cites c17-1084-1 |
    | K3 | a complex part (`&__imag__ z`) | `void *v = &__imag__ s.z; (double *)v + 2` with aligned storage after `z` | none: C17 does not define `__imag__`, and main's *Parts* text gives no row with this trigger | no: `slice.complex` refuses `__real__` and `__imag__` (tests/lean/IntakeTests.lean, the `slice.complex` guards) and `slice.type` refuses a complex member (`CType.unmodelled`) | the PR that lifts `slice.complex` for parts carries the row text, and the row goes to Kim before it merges |
    | K4a | a fixed trailing array, flexible-like at the default `flexArrays` level, of a structure that is a union member, bounded to the innermost union's storage (section 3.8) | `static int read_next(int *p) { return p[1]; }` called as `read_next((int *)(unsigned int *)u.in.f.a)` for `union Outer { union Inner { struct F { int n; int a[1]; } f; int inner[2]; } in; int outer[8]; } u` with `u.outer[2]` initialised: the non-`void` intermediate loses the inner union's extent and the read reaches `u.outer[2]` | c17-98: field-sensitive alias analysis across a member array's end (6.5.6p8, `a`'s declared length 1), with c17-14's alias clause; baseline 6.5.6p8; boundary the block | today: the decision-72 confined-argument exemption admits a union member's decay passed directly to a confined parameter (probes k4b.c, k4e.c, k4f.c), though `void *v = u.in.f.a` is refused by `slice.union-addr` (k4a.c). An `objEnv` object is K4a's too, whatever its foreign definition states: `u.in.f.a` selects the member as the compiled unit declares it, `int a[1]`, and 6.7.2.1p18 governs only a selection of a flexible member, so `read_next((int *)(unsigned int *)u.in.f.a)` with `p[3]` for `extern union Outer { union Inner { struct F { long n; int tag; int a[1]; } f; int room[6]; } in; int outer[12]; } u` is 6.5.6p8 past `a[1]` (probe k4g.c, c17-98's witness for the confined-helper spelling, #1254), and stays block-defined after S2b like K4a's first example, since the non-`void` intermediate widens; S2b pins it beside the direct-syntax negative controls, each by the compiled unit's own declaration (section 3): at the default level, where `a[1]` is flexible-like up to the end of `Inner`, `u.in.f.a + 3` is formed (one past that extent) and `u.in.f.a[3]` is refused (N2); at level 3, `u.in.f.a + 1` is formed, `u.in.f.a[1]` is refused (N2) and `u.in.f.a + 3` is refused (N1); and the in-bounds positive control `p[0]`, with `u.in.f.a[0]` initialised in the environment's definition | S2b's c17-98 update names it |
    | K4b | an ISO flexible array member `a[]` of a structure that is a union member, bounded to the innermost union's storage | the same routes with `int a[]`, only where the expression selects a flexible member | none: the baseline is 6.7.2.1p18, not 6.5.6p8; the planned S2b entry for that extent names only the bounded case. A selection through a widened base that designates the member (`void *v = &u; union Outer *r = v;`, then `r->in.f.a`) stays K4b's, for the access past the flexible extent; it is K1e's only where the selection's base designates no object | no: `compShallowOk` refuses ISO flexible array members (tests/intake/reject/flexarray.c, `slice.type`) | L3 (#1067's flexible-array-structures lift) carries the row text, and the row goes to Kim before it merges |
    | K5 | a GNU zero-length array that is not flexible (`[lo, lo]`, section 3.2 item 4) | `void *v = s.z; ((int *)v)[0]` for `struct { int n; int z[0]; int m; } s` | none: outside C17 (6.7.6.2p1) | no: its decay and `&s.z` are refused (`slice.conv`, `slice.type`: `QualType.elem?` and its siblings ask a positive length); S2b adds an IntakeTests guard for both | any PR that admits a zero-length array's decay carries the row text, and the row goes to Kim before it merges |

    Pointer difference and relational comparison are unchanged by
    evidence: they stay block-level for every pointer (Q4). Subtracting
    an integer is `PtrAdd` and can fail N1, after a restoration too.
  - the location-only bounds of whole pointers: a pointer with no
    designation (from the ABI, or an integer or byte round trip, section
    2.2's first combination) keeps the block's bound, and so does every
    pointer derived from it by member selection, decay or conversion,
    through its unbounded fresh root *(ruling Q-K; #1094)*, so a fixed
    row pointer obtained so ranges across rows as today. S2b's updates of
    c17-14, c17-17, c17-98 and c17-104 each state this survival where it
    applies;
  - c17-98 for trailing arrays that `flexArrays` treats as flexible
    *(ruling Q3)*;
  - c17-104's decay of a whole or widened pointer (case (c)): it asks no
    bytes for an array that is not a run-time array (`runtimeArray`;
    an array of pointers to `int[n]` asks none), and allows the
    block's end. This is #885's rule, which lands before S2b (Q-M), and
    c17-160 names it;
  - an unresolved ambiguous base's decay asks 0 bytes for a variably
    modified array too, where today it asks the run-time size *(ruling
    R4.A)*. It is named under c17-160 and c17-104 in S2c, and c17-108
    stays named;
  - `c17-1037-1`, named by this design note (round-11 checkpoint): the
    hypothetical element of an empty flexible-like array is not modelled
    (section 2.2), so accessing its bytes that the block physically has,
    and, where the block has the whole element, forming a pointer one
    past it, stay defined, as today, where
    6.7.2.1p18 makes them undefined. The precise treatment is #1061's;
  - `c17-1037-3`, a new entry, in S2a: a pointer passed to a K&R
    (old-style) definition's parameter of character or `void` pointer
    type, by an unprototyped call or through a compatible prototype, is
    widened at entry, also when its type is exactly the
    parameter's. For `struct { char c[2]; char d[2]; } s`, `int f();`
    and a K&R `int f(p) char *p; { return p[2]; }`, `f(s.c)` reads
    `s.d[0]`, judged by the block, where 6.5.6p8 makes `p[2]`
    undefined *(Q-I)*;
  - c17-4: conversion from `void *` is not alignment-checked. 6.3.2.3p7
    applies whatever the history, and an `.addr` pointer has no
    `PtrSub`, so the designation does not help. The audit's "`void *`
    round trip loses its type" is fixed for bounds on exact round trips (N5) and designation
    (section 5), not for alignment;
  - c17-7: a zero-length copy's destination is judged by its block
    *(ruling R3; #1040)*;
  - a new entry, in S2b: pointers from static and thread-local
    initialisers have the whole block's bound and no designation
    *(ruling R5; #1041)*;
  - a new entry, in S2b: a flexible member of a structure that is a
    union member ranges to the end of the innermost enclosing union's
    storage, clipped to the root view, not of the structure's size, as
    an enforced range through a bounded, non-fresh base, whose witnesses
    agree through `trailElem` while `famElemIn` is unchanged (sections
    2.2 and 3.8; 6.7.2.1p18 leaves "the object being accessed" open
    there); a widened ISO `[]` access is K4b's, on L3;
  - separately, C17-PROFILE section 4.3's padding case, unchanged:
    `famElem` admits the elements that fit in the block, so for `struct {
    long n; char a[]; }` in 9 bytes `a[0]` is an accessible element,
    where 6.7.2.1p18 makes it inaccessible (a replacement array would make
    the structure larger than 9 bytes on the target);
  - the "every leaf" qualifier fallbacks where no declared designation
    exists (section 5.2), and C17-PROFILE section 8's remaining
    whole-object cases.
- **Kept as today, not a change**: ledger 182:a's C1 rule, that a member
  selected through a recognised cast chain is a member access, in
  declared storage when the declared type has a scalar of the accessed
  type there, and in `untyped` or `unknown` storage always, stays as the
  test for designations that are not declared (section 5.1, ruling Q5).
  C17 6.5.2.3p4 asks for the actual object; that rule is 182:a's model
  choice, unchanged here.
- **Less defined than today?** Only the rows of 4.1, each a C17
  undefined behaviour. Everything else is equally or more defined: a
  whole pointer, a widened one whose designation does not resolve, and
  the unbounded roots derived from them are bounded by the block, as
  today (Q5, Q-K); a byte access is a representation access where it is today or
  less often, and an access without declared paths is classified
  exactly as today (section 5.1).

## 5. Unsequenced accesses and the attribute checks, by designation

### 5.1 `Touch`

`Touch` gains what the access is of, `TObj`, computed at the access from
the pointer's `PtrSub`, the access type and the block:

```lean
inductive TObj where
  | decl (path : List SubobjectStep)              -- an object at `path` the selection-side lookup witnesses (block-unit indices,
                                                  -- by translation); the definition need not have an object there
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
   section 3): `decl path₀`, with `path₀ = Des.declPath blk d R.path`,
   if `Des.Decl blk d` holds and `path₀` is *eligible*, otherwise
   `named`. One eligibility rule serves every producer of a declared
   tag (`decl`, `agg`, a character `repr` owner, a bit-field's field
   path, `memberFp` and complex parts): the path is eligible when the
   selection-side layout lookup (section 3.8, through `Des.flex`)
   witnesses it, translated into the block's unit, whether or not the
   definition has an object there. 6.5p2 judges the objects the lvalues
   designate, and 6.7.2.1p18 gives a selection of a flexible member its
   replacement array; only S4's qualifier witnesses are
   definition-side. So for section 3.8's pair (A `data[]`, B defining
   `data[1]`), A's `g.f.data[1]` at byte 10 is `decl` with its
   replacement-array path, and `(g.raw[10] = 1) + g.f.data[1]`, two
   distinct scalar objects in different union alternatives (6.2.5p20,
   6.5.2.3p3), takes the union-divergence exception and does not
   conflict. S3 pins that pair, asserting the tag and the verdict, with
   `unsigned char` elements, beside the aggregate, character-owner and
   bit-field tags of a flexible array of small structures with a
   bit-field in the same setup, and their pairwise verdicts.
   For a character `T`, a byte that lies in a character-typed scalar
   `C` that a character pointer to the start of `O` can designate is
   `C`'s, where `O` is the object `Des.holder d off` gives (so an
   interior byte is found from its containing object, within Q-L's
   limits: elements mode only at element starts, no ancestor search).
   `C` is reached from `O` by steps to an initial member of a structure
   (6.7.2.1p15), to any member of a union (6.7.2.1p16), or to an element
   of a character array so reached (6.5.6p8 from its first element),
   and case 1 applies with `R = C`. So for `union U { unsigned i;
   unsigned char c; } u`, both `*(unsigned char *)&u` and `*(unsigned
   char *)(union U *)&u.c` are `decl u.c`, however the pointer was
   stored, returned or computed. Neither conflicts with `u.i = 1` (paths
   diverging at the union's step), nor with `u.f = 1` for a bit-field
   `f` in place of `i` (N10's owner test sees no `repr`), in either
   direction (D7). If several such `C` cover the byte, the one whose
   type is the access type exactly (qualifiers aside) is chosen when it
   is unique; otherwise no `C` is chosen and the byte falls to case 2,
   main's classification. So for `union { unsigned char a, b; } u`,
   `*(unsigned char *)&u` is `repr (some u)` and conflicts with an
   unsequenced store to `u.a` or `u.b`, in either declaration order. A
   byte in no such `C` falls to case 2. S3 also pins the interior byte
   `((unsigned char *)&u)[1]` of `union { unsigned i; unsigned char c[2];
   } u`, which is `c[1]`. S3 pins the
   pairs, routed directly, through a stored pointer and through a
   return, beside `((u.i = 1) != 0) + ((unsigned char *)&u)[1]`, a byte
   no character member covers, which stays `repr (some u)` and
   conflicts. These are semantics fixtures (section 8.2), since the
   intake refuses the member-address routes.
2. `T` is a character type, `s.des = some d`, case 1 does not apply, and
   `Des.holder d off`, the character-containment query, gives an object
   (in object mode, the object at `path` when `off` lies anywhere in it;
   in elements mode, only the element starting at `off`; `Des.resolve`
   keeps its start-address query): `repr owner`, with
   `owner` that object's declared path, `Des.declPath` of the holder's
   path (or `none` if `d` is not declared). This
   is a byte of the representation of a larger or differently typed
   object (`*(unsigned char *)&u.i`; `*(unsigned char *)&u` for `union {
   unsigned i; unsigned j; } u`, whose owner is `u`; a character
   read of a `_Bool`). No ancestor of `B` is searched *(ruling Q-L)*: a
   byte outside `B`, such as `((const unsigned char *)u.c)[1]` for
   `union U { unsigned i; unsigned char c[1]; } u`, which has left `c`,
   falls to case 4 and keeps main's classification. Its owner is
   #1095's. S3 pins today's verdict for `((u.i = 1) != 0) + ((const
   unsigned char *)u.c)[1]`, beside a representation access formed from
   `&u` itself at the same byte, `((unsigned char *)&u)[1]`, which does
   conflict.
3. A typed aggregate access (an aggregate load or store, `aggTouches` and
   `aggBits`) through a declared designation: the aggregate of the
   access type is first resolved at the access (`Des.resolve d off T`,
   downward matches included, as section 5.2 resolves it), and every
   entry is `agg path` for the resolved object's path. With no unique
   match it falls to case 4. So `sink(*p, u.b.x = 2)` for `struct A *p
   = (struct A *)&u`, `union U { struct A { unsigned x; } a; struct B {
   unsigned char x; } b; } u`, reads `agg u.a` and does not conflict
   (D3), while `sink(*p, u.a.x = 2)` does; S3 pins both, and two
   aggregate accesses of different sizes in different alternatives,
   `sink(u.a, u.b = src)` for `struct B { unsigned x, y; } b`, with a
   same-alternative control; and two parts of different alternatives,
   `(__real__ u.a = 2.0) + __real__ u.b` for `union { double _Complex a,
   b; } u`, with a same-alternative control. Without a declared designation, `repr none`,
   as today.
4. Otherwise `unknown`: no designation (an environment pointer, a byte
   round trip), a non-unique resolution, or an offset outside the root
   view.

Complex parts: when `d.part` is set (the pointer was formed by
`__real__` or `__imag__`, section 3.2), the object on `d`'s path
containing the access is a complex object of real type `T`, and the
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

The path `c` is `Des.declPath` of the complex object's path, in the
block's unit. S3 pins both pairs cross-unit: `&__imag__ u.b` formed in a
unit whose declaration of the union lists its members in another order,
saved, and loaded in the defining unit, conflicting with a write to
`u.b` and not with a write to `u.a`.

This extends `isPartLv`'s syntax to stored pointers (`double *p =
&__imag__ u.z; *p`) and to array elements (`&__imag__ a[0]`), under
the principle below. A touch whose `.part` kind comes from containment
rather than from today's syntax is matched as a part only against a
touch whose declared path identifies the same complex object. Against
any other touch, including one without a declared path, it keeps
today's kind, a plain touch. Take a declared `union U { double _Complex
a, b; } u`, a pointer `q` from foreign code to `u.a`, and a stored
`double *p = &__imag__ u.b`. Then `(*q = 1.0) + *p` stays defined as
today, in both write directions, and so does the same pair in a foreign
union whose block leaves both touches without declared paths. S3 tests
the pair with one declared path and with neither. Where `d.part` is not
set, or no complex object is on `d`'s path, `isPartLv`'s direct-part
recognition stays as the fallback, tagged as today: the classification
is then exactly main's, so nothing becomes less defined. A pointer made
by a cast (`(double *)&z`, or the same at the midpoint after byte
arithmetic) is classified as on main, and S3 pins both. This happens, for instance,
with `(*p = 1.0) + __real__ *p` for a `double _Complex *p` from the
environment. S3 pins three cases:
- the same-owner and the different-owner cases through stored pointers,
  for both halves;
- a direct real part on a whole pointer;
- a direct imaginary part on a whole pointer.

**The principle** *(coordinator ruling at the round-6 pause)*. Every
touch is matched physically as today. `Touch.Same` keeps today's
clauses unchanged: position, width, kind (whole, part, bit-field bits),
and the representation flag. The read and write test stays in
`Conflict` and `WriteClash`, which apply `Touch.Same` to a pair of
which at least one is a write, also unchanged. Every touch records
today's syntactic flag, `lvRepr`'s answer for the access's lvalue
(ledger 182:a's C1 and its declared-type test, Q5, included), and its
declared path if it has one. The flag a pair is matched with is chosen
per **pair**:
- when both touches carry a declared path (`decl`, `agg`, `repr (some
  o)`), both flags come from `TObj`: `repr` and `agg` are representation
  touches, and `decl` is not. That differs from `lvRepr` only in the
  cases D1 to D3 list;
- when either touch lacks one (`named`, `repr none`, `unknown`, or a
  bit-field without a declared designation), both touches use today's
  syntactic flag. A pair with a touch without a declared path therefore
  gets today's decision exactly. So for a foreign `int *p` to `u.i` and
  a stored, designated `unsigned char *q` to `u.c` of the same union,
  `(*p = 1) + *q` conflicts as today: `p` has no declared path, so `*q`
  keeps `lvRepr`'s representation flag. S3 pins this pair beside the
  mixed-path complex controls. A member selected through a cast into
  untyped storage (`(*p = 1) + ((union U *)p)->c`, `p` a loaded pointer)
  is a member access, as C1 makes it today: its cast chain is recognised
  (`memberPath`), and `MemberRepr` clears the representation flag in
  `untyped` and `unknown` storage too. A member reached through a loaded
  pointer into another object (`(x = 1) + p->c`) is still a member
  access, as today.

On top of the physical match, `TObj` adds exactly two things:
- the union-divergence exception;
- the owner tests.

Both apply only when **both** touches carry a declared path, that is, a
path that `Des.declPath` gives, in block-unit indices: the selection
supplies the witness (the eligibility rule above, for every producer:
`decl`, `agg`, a `repr` owner, a bit-field, `memberFp` and a complex
part), and the translation supplies the block-unit indices; the
definition need not have an object there.

The declared path of a touch:
- `p`, for `decl p` and `agg p`;
- `o`, for `repr (some o)`;
- for a bit-field touch, the field's path `f`, only when the field's
  designation (the base's, or the fresh root of section 3.2) is declared.

A touch with no declared path keeps today's matching, whatever its
producer:
- a `named` or `unknown` touch;
- a `repr none` byte;
- a bit-field reached through untyped storage or an unresolved foreign
  cast, which has only a fresh, unit-local view.

1. **The union-divergence exception.** Two touches whose declared paths
   diverge at a union's member step are different objects (6.2.5p20),
   whatever their kinds, and `Touch.Same` does not match them:
   - two `decl` touches: D3;
   - an `agg` entry or bit, and a `decl` or bit-field touch. A typed read
     of `u.a` does not conflict with a write to `u.b.x`, or to a
     bit-field `u.b.f` of another alternative. It still conflicts with
     `u.a.x`;
   - a `repr (some o)` byte and a `decl` touch. `(u.a = 1) + *(unsigned
     char *)&u.b` for `union { unsigned a, b; } u` is defined (D5). A byte
     whose owner is the union itself, or the same member, still
     conflicts.

   Paths diverging elsewhere designate disjoint bytes, which the physical
   clauses already separate.
2. **The owner tests.**
   - A `repr (some o)` byte conflicts with a bit-field touch of field
     path `f`, one of them a write, when the byte holds one of the
     field's bits and `o` is a prefix of `f` (N10, new), `o` and `f`
     both eligible by the selection-side rule above. This covers a
     byte of the field's containing structure or of an enclosing object.
   - If `o` and `f` diverge at a union's member step, the exception above
     separates them. So `(u.s.f = 1) + (*(unsigned char *)&u.j = 0)` for
     `union U { unsigned j; struct { unsigned f:1; } s; } u` stays
     defined.
   - A byte or field without a declared path never meets N10. An
     environment pointer to `u.c`, read unsequenced with a store to
     `u.f`, stays defined.

   S3 pins three bytes: one of the enclosing union, one of the field's
   containing structure, and one of a separate alternative. The
   enclosing union's byte uses a union with no character member at that
   byte (`union { unsigned i; unsigned f:1; } u`), since a character
   member there would make the byte that member's (D7).

`aggSrc` and `AggSrcOverlap`, the inexact-overlap check of 6.5.16.1p3,
compare the existing footprint with only `TObj` projected out. Their
read, settling, call and kind checks are unchanged. So `u.a = u.w.b` is
judged as today, and so is `u.a = pass(u.w.b)`: the argument's read is
settled by the call, the value comes from the call's result, and it is
not taken for the source.

`Conflict`, `WriteClash`, `BFClash` and their `RedUB` rules all go
through `Touch.Same`, so the principle applies to each of them alike.

**The producers, as S3's checklist.** S3 goes through every producer of
touches and records where each can supply a declared path. A
designation can be formed in one unit and used in another, so each
producer, and its failure rule, needs `Linked` (the unit tables and
`stepMap`) and the acting unit to compute `Des.Decl`. S2a already
threads them, since `PtrSub.reload` at these decodes needs the same
context (section 3.6): `VolRMW` and `VolStep` gain the linked program
and the acting activation's unit beside their `Program` and `Target`,
and `AsmArgs` receives the linked correspondence beside the local
tables, with their callers. S2a pins a cross-unit typed reload through a
volatile load, and S3 reuses the context for its classification.
The clash premise and the emitted footprint use the same classification.
S3 pins a volatile read-modify-write and an asm `"+r"` pre-read, each in
unit B through a designation formed in unit A. Where a
producer cannot supply one, its touches are tagged as today. Each
producer has a positive and a negative fixture.

| Producer | Declared path it can supply |
|---|---|
| ordinary loads and stores; the asm items' accesses | by the classification above |
| the eventful volatile routes (`VolStep`, `VolRMW`): a volatile load, store, compound assignment and increment or decrement, with `VolRMW`'s pointer and VLA variants | by the classification above, the same tag for the touch the clash premise reads and the touch the resulting footprint emits; S3 pins both the clash decision and the emitted footprint |
| `Red.bfMember` loads and stores, including the early, held and deferred stores of `Red.bfIncDec` and the compound forms | the field's path, when the field's designation is declared (section 3.2, the base's or a fresh root) |
| `bfInitFoot`, a compound literal's fields, explicit and implicit | the field's path from the literal's root (a literal's block is declared) |
| `aggTouches`, `aggBits`, `aggBitWrites`, a typed aggregate access | `agg p` for a declared aggregate at `p`, at today's byte and bit coordinates (`bfTouchBase`) |
| `memberFp`, the projected member of an aggregate rvalue (`(0, u.a).s`) | `agg (p ++ m')`, with `p` the source's declared path, in the block's declared unit, and `m'` the member selector translated into that unit by the rooted `Linked.stepMap` (section 3.2) from the source composite at `p`. `aggSrc` and `memberFp` gain the source's designation beside today's block and offset, which the overlap test keeps using unchanged; S3 pins the path across a union whose members are reordered between two units. In `sink(u.b.x = 1, (0, u.a).s)` the projection adds no conflict with `u.b.x`, and `AggSrcOverlap` is unchanged (above) |
| `litStore`, a literal's member stores | `decl` of the stored scalar |
| `zeroWrites`, `litZero` | today's touches, whole-complex ones included, each with its element's path from the literal's root, as `decl` or `repr (some c)` as today's flag gives. Re-evaluating `(struct S){.x = 1}` while `y` is read through a saved pointer still conflicts (6.7.9p19, p21) |
| `litZeroAgg` | today's tags, with no declared path, so neither the owner test nor the union-divergence exception reaches its synthesized zero writes *(Q-H, after round 12)*. They change with its missing bit coordinates, in #1062 |
| `litString`, narrow and wide, written byte-wise | `repr (some a)`, `a` the array's path |
| complex parts | the complex object's path (below) |

The early, held and deferred forms of each producer keep its tag.

For compound literals, S3 inverts the polarity of
`lit_bf_full_byte_char_defined`. Today that fixture asserts that a
representation-shaped byte of the field's enclosing object has no
conflict. After S3 the byte conflicts when its declared owner encloses
the field (N10). S3 retains the legacy, unowned case as the control for
an unknown owner, and adds a control with explicit declared paths for an
owner that is a separate alternative. The same
applies to `lit_bf_mixed_bytes`, whose negative expectations cover
bytes the field holds only in part. After S3, the cases with a declared
enclosing owner conflict, while the same offsets with an unknown or a
disjoint owner keep the old result. So a matcher that checks only fully
held bytes fails. S3 also adds a fourth byte of the same containing
object outside the field's bits, which must stay conflict-free, so a
matcher that checks the owner prefix but ignores physical intersection
fails too. S3 also adds a reachable program: an initialised
literal whose saved pointer is used when the literal is evaluated
again, and the reverse direction of N10, a same-owner character write
unsequenced with a bit-field read (`*(unsigned char *)&s = 0` against
`s.f`), through the producer and the matcher.

`lvRepr` and its family (`memberBaseCast`, `ptrCast`, `ptrCastBase`,
`elemRepr`, `elemReprBase`, `arrRepr`, `arrReprBase`), ledger 182:a's
C1 and the asm item's `repr := lvRepr e` are kept. Under the principle
they are the classifier of every pair in which either touch lacks a
declared path, and they are not consulted for a pair in which both
touches have one. So S3 deletes none of the
roughly 750 trusted lines of section 1. Their removal would need
designations for the fallback routes too, and is not part of this
design. Counted by `git grep -w` at this design's base commit
`cd486542526c0b28672ce5c4ae946bbc37c8c9d2`, `lvRepr` alone has 69
matching lines in `VerifiedCCSpec` and 106 in `VerifiedCC` and
`VerifiedCCLogic`, and the whole family has 159 and 112. S3 changes only
the uses that a declared path now overrides. `isMemberLv` stays: it is
about alignment, not designation. `isPartLv` stays for `touchKind`'s
callers outside `Touch` until S3 shows none remain.

### 5.2 Volatility (PR 3d) and writability (PR 3c)

PR 3d judges an aggregate access by the designated object's qualifiers
where the expression still names it (`namedObj`, `ptrObj`, `addrObj`:
#162's syntactic recovery). With the designation lost, it judges over
the typed `Sub` candidates (`VolAggAt`), in two sets taken in order:
first the structures and unions of the access's size at its offset,
unrelated alternatives of compatible layout included, and only when
that set is empty the subobjects containing the access. It is undefined
only when every candidate of the set used is volatile, so an unrelated
non-volatile aggregate of the same size accepts. Case 1's type
resolution is a different question, which object of the accessing type
the designation reaches; the conjunction (ruling Q-C) keeps 3d's
verdict either way. PR 3c's `WritableAt` asks for a writable
witness of each bit written. With `PtrSub`, the check is per accessed
byte (per bit for a bit-field), and keeps every premise 3c and 3d have
besides the witness choice:
- the block kind (a string literal's block is read-only, `StrBlock`,
  6.4.5p7; a function block is no object);
- the initialisation exemption;
- `HasLeaf`, which is a premise of `ConstAt` and `VolatileAt`. A byte with
  no leaf is neither `const` nor volatile. `WritableAt` negates `ConstAt`
  for the written bits, so a byte with no leaf stays writable, as in 3c;
- the read and write masks.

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
  typed `Sub` candidates is the fallback, unchanged. A typed aggregate
  store also checks `R`'s inherited `const`. For `union { const struct S
  c; struct S w; } u`, where `struct S` has no `const` member,
  `*(struct S *)&u.c = src` is undefined (6.7.3p6), although 3c's block
  check finds writable witnesses in `w`. The store also keeps 3c's
  write-mask requirements. A store to `u.w` is the defined control
  (N7);
- a complex part access, through a pointer from `__real__` or
  `__imag__` (section 3.2, which materialises the complex object): the
  containing complex object `z` on `d`'s path, judged by `z`'s inherited
  qualifiers for the part's width. So a stored, qualifier-dropped
  `&__imag__ u.z` for a `volatile double _Complex z` that overlaps
  unqualified storage is anchored at `z`, which is volatile (N8; 6.2.5p13
  for the representation, 6.7.3p6 for the qualifier);
- a character access: `Des.holder d off` after any rebase (section 3.5;
  section 5.1 defines it: any byte of the object-mode object, only an
  element start in elements mode). So `p[1]` for `unsigned char *p =
  (unsigned char *)(void *)&u.v` in `union { volatile unsigned v;
  unsigned plain; } u` is anchored at `u.v` (N8), and S4 pins it beside
  the element fallback below. Otherwise the access has no
  anchor and every byte is judged by case 2 *(ruling Q-L; #1095)*. So
  `p[1]` for `unsigned char *p = (unsigned char *)&u.a[0]` in `union U {
  volatile unsigned a[2]; unsigned b[2]; } u` keeps 3d's result, and S4
  pins that interior byte beside the element start `p[0]`;

Then, in this order:

1. **Bytes inside the anchor.** If `d` is declared, and the anchor
   contains the byte: if it is a scalar, the byte
   is judged exactly by its inherited qualifiers (the `q` of its `Sub`
   witness in `Block.ty`): `const` for a write, `volatile` for the access
   kind. If it is an aggregate and the access is byte-wise (a character
   access), `const` and `volatile` are judged differently (6.7.3p6, p7):
   - `const`, for a write, per written bit by the `Leaf` witnesses under
     that object only (3c's witnesses restricted to that object), so a
     union's other alternatives outside the designated member never
     supply a witness;
   - `volatile` only by the anchor aggregate's own inherited qualifiers:
     if they include `volatile`, the byte is volatile; otherwise case 1
     adds nothing and the access keeps 3d's result *(Q-E)*. A volatile
     leaf under an unqualified aggregate never makes case 1 refuse.

   C and the IR apply the same split.
   When the scalar anchor's own witness is dropped (an `objEnv` element
   of a possibly flexible array that not every compatible definition has,
   section 3, sweep rows 2 and 6), the byte has no
   element qualifiers, and the inherited qualifiers are read from the
   innermost enclosing object on the anchor's path whose witness
   survives (the structure holding the array): its `volatile` applies to
   the access kind, before 3d's fallback, and it supplies no `const`
   (the element's `const` was the dropped witness's). 3d's conjunct
   applies in either case: a surviving enclosing witness can add an N8
   refusal, and its absence adds no case-1 refusal. S4
   asserts that lookup and the verdict under both startup states, beside
   the unqualified control (6.7.3p6, second sentence).
   The bytes of a flexible tail are judged by their own leaves
   (`famElem`, `trailElem`) when the access designates an element: a
   character access anchored at an enclosing structure keeps that
   structure's `Leaf.pad` witnesses at the bits its flexible member's
   elements may occupy, since 6.7.2.1p18's replacement array applies
   where `.` or `->` names the member, and such a write modifies a
   representation byte of the structure (6.3.2.3p7, 6.2.6.1p4), not a
   `const` element. So for a declared `struct F { long n; char tag;
   const char a[]; } s`, `a` at byte 9 of 16, `((unsigned char *)&s)[9]
   = 0` keeps 3c's result, as does the same write anchored at the member
   structure of a flexible member under a union, while `*(unsigned char
   *)&s.a[0] = 0`, anchored at the element, is undefined (N7, 6.7.3p6),
   and so is a write of the byte holding the `const` bit-field `a[0].b`
   through `(unsigned char *)&s.a[0]` for `struct E { const unsigned
   b:1; } a[]`. S4 pins the four. For an `objEnv` block, whose
   definition is unknown, a byte of a possibly flexible array (section 3,
   *The bound of a resolved object*), the declared array's own
   bytes and its extra elements, may be padding of the actual
   definition for an access anchored at an enclosing structure
   (`const char data[]` where the accessing unit declares `data[1]`), so
   case 1 adds no refusal there for such an access; the byte keeps 3c's
   result. So `((unsigned char *)&g.s)[9] = 0` for a foreign `union U {
   struct F { long n; char tag; const char data[1]; } s; unsigned char
   bytes[16]; } g` is defined under both startup views. The element
   anchor is judged per element (section 3): every compatible
   definition has `data[0]` there, the fixed `[1]` as a member and the
   flexible `[]` as its replacement array's first element within the 16
   bytes, so the element-anchored `*(unsigned char *)&g.s.data[0] = 0`
   (byte 9) is refused (N7) under both startup choices, as is a byte
   that is a qualified element under every compatible definition for
   another reason (a `const long n` member, or a `const` array that is
   not possibly flexible). The extra element is the control:
   `*(unsigned char *)&g.s.data[1] = 0` (byte 10), which the fixed `[1]`
   makes padding, keeps 3c's result under both startup choices; S4 runs
   it at level 0, where `data[1]` is an element of the selection, and
   asserts the element anchor exists before the definition-side witness
   is dropped (at level 3 the address is one past the fixed array and
   `Des.holder` gives no element anchor, so the control would not reach
   the rule), and does the same for the `volatile` control. The same
   per-element rule judges a `volatile` element type under an unqualified
   structure: `data[0]` keeps its `volatile` (N8 for a non-volatile
   lvalue), `data[1]` has none. When a unit defines `g` with the fixed
   `[1]`, the structure-anchored write of byte 9 is refused too (row 5).
   S4 pins these as well.

   **Flexible tails, by case** *(sweep, round 33)*. A flexible tail's
   element witnesses (`famElem`, `trailElem`, and for an `objEnv` block
   the possibly flexible arrays' own bytes) count in case 1
   only when the pointer's designation names the array, 6.7.2.1p18's
   condition for the replacement array. An access reaching those bytes
   downward from an enclosing object, by a character access or by typed
   resolution, is judged by that object's witnesses there, padding
   included, for `const` and `volatile` alike. An anchor's bytes are its
   `sizeof` bytes. Shapes: `[]` in every row; `[0]`, `[1]` and `[N]`
   where the level makes them flexible-like, and otherwise their extra
   bytes are past the array's extent: past the bound for a bounded,
   non-fresh base, and through a widened or fresh base judged as row
   9's widened case when they pass the range checks that apply (the
   fresh view's inherited range, or the block) and fail the anchor's
   containment test, and refused by those checks otherwise (section 3,
   *Positive witnesses*). A byte past the array that the anchor still
   contains is case 1's: at level 3, for `struct F { long n; char tag;
   char a[1]; }` as a `volatile` member `f` of a union beside `unsigned
   char raw[16]`, `((unsigned char *)&u.f)[10]` is anchored at `u.f`
   and refused (N8), while `((unsigned char *)u.f.a)[1]`, the same byte
   through a widened view whose designation names the array, is outside
   its anchor and keeps 3d's result; S4 pins the two. Row 9 has a fresh-root control whose layout endpoint,
   inherited bound and block end are at three different offsets: a byte
   between the first two reaches case 2, and one between the last two
   fails the range check. S4 pins every row (struct `F` as above,
   with `const int a[]` for the scalar rows):

   | # | Anchor | Definition | Bytes | Store | Verdict |
   |---|---|---|---|---|---|
   | 1 | the element (array named) | unit, frozen replay | declared or extra elements the definition supplies an element witness for | char, scalar | refused (N7, N8; 6.7.3p6) |
   | 1a | the same | unit, another unit's definition | extra elements of the selection that the definition makes padding (A `const char data[]`, B defining `const char data[1]`, byte 10) | char, scalar | 3c's (and 3d's): no element witness from the definition (section 3.8) |
   | 2 | the element | `objEnv` | the same, outside the possibly flexible arrays or inside them at an element every compatible definition has (`data[0]` where a linked declaration states `data[1]`; a byte that is a qualified element under every compatible definition) | char, scalar | refused under both startup views; the elements not every compatible definition has are row 6's |
   | 3 | enclosing structure, union member, whole object | unit, frozen | padding where elements may lie | char | 3c's (writable padding) |
   | 4 | the same | unit, frozen | the same | wider scalar, `*(int *)((unsigned char *)&s + offsetof(struct F, a)) = 0` | 3c's: resolution from the anchor selects no flexible element. This is an interior-offset control; the discriminator is at the same address: GNU `union U { struct F { const int a[0]; } s; int raw[4]; } u` at level 0, `*(int *)(void *)&u.s = 1` (no element anchor) against `*(int *)u.s.a = 1` (the array named: refused) |
   | 5 | the same | unit, frozen | the declared array's own elements (`[1]`, `[N]`) | char, scalar | refused (N7): a member object |
   | 6 | the same, or the element | `objEnv` | the possibly flexible arrays: for the enclosing anchor all their bytes, for the element anchor the elements not every compatible definition has (past a declared length `n ≥ 1`, every element of a declared `[]`) | char, scalar | the uncertain element witnesses are dropped and the enclosing object's inherited qualifiers kept: no `const` refusal, and a `volatile struct F s` anchor still makes a byte access through a non-volatile lvalue refused (N8), beside an unqualified control; and the element-anchored read through a non-volatile lvalue of the extra element `s.data[1]` in a `volatile struct F s` overlapped by a plain union alternative, under both startup choices, has no element witness and is still refused (N8) by the enclosing `volatile`, beside the same read under an unqualified `s` |
   | 7 | a union member | any | past the member structure's `sizeof`, inside the union | char, scalar | outside the anchor: case 2, 3c over every alternative |
   | 8 | any | untyped (`malloc`, `alloca`) | any | any | not declared: 3c and 3d; `*(char *)&p->a[0] = 1` is defined (6.7.3p6 is about objects defined `const`) |
   | 9 | any | any | past the flexible end | any | past the enforced range (a bounded, non-fresh base's bound, a fresh view's inherited range, or the block for a widened pointer), N2 or the block check before any qualifier; inside the enforced range but outside the anchor (a widened pointer, R1, or a fresh view whose inherited range reaches past the flexible end): case 2, 3c's and 3d's checks (`((unsigned char *)&u.in.f.a[0])[k]` past `u.in` inside the outer union) |
   | 10 | a typed aggregate copy | any | the flexible tail | aggregate | the anchor's `Sub` test over its `sizeof` bytes, the tail ignored: an assignment of `union W { struct F s; unsigned char raw[16]; }` with a `volatile char a[]` tail is judged by `W`'s own qualifiers; with a `const char a[]` tail the assignment is a constraint violation (6.3.2.1p1, 6.5.16p2), pinned as the frontend's refusal, and its byte copy by `memcpy` keeps 3c and 3d |

   A typed aggregate access is judged by the
   anchor's `Sub` test above, not per byte. A one-byte write through
   `(unsigned char *)&u.x` for `union { const int x; int y; } u` is
   therefore undefined (N7), though the touch is `repr`.
2. **Every other byte**, including the bytes a widened ordinary
   character access reaches past the anchor in an adjacent member
   (`((unsigned char *)(void *)&s.a)[k]` beyond `s.a`), and every byte of an
   access without a declared designation: 3c's `WritableAt` and 3d's
   `VolatileAt` and `VolAggAt` stay as they are, the fallback.

**Where case 1 applies** *(R2.2 case 1, narrowed after round 8 and at
the round-11 checkpoint)*. Case 1 applies only to the program's
ordinary lvalue accesses: a load, a store (assignment, `++`, `--`,
compound assignment), a character access, a typed aggregate load or
store, and a bit-field load or store, none of them atomic. An ordinary
operation on an `_Atomic` lvalue (a load, a store, a compound
assignment) shares `AtomicStep` with the atomic builtins, and neither
the elaborated node nor the C rule distinguishes them, so it is outside
case 1 too and keeps 3d's result *(Q-G, after round 12)*; its precision
is #1078's, with the builtins'. Every builtin consumer keeps 3d's
and 3c's result unchanged, with no case 1 test: the builtin copy
(`Red.memcpy`, `RedUB.volCopy`), `va_start`, `va_arg`, `va_copy` and
`va_end`, atomic compare-exchange's `expected` (its read and its
write-back on failure), the overflow builtins' result store
(`ovfTarget`), and the asm items (the `"+r"` pre-read, `Step.asmVolUB`,
and the write at return, `Step.asmRetVolUB`). For these, C17 does not
say through which lvalues the builtin accesses the object (7.24.1p3 and
7.24.2.1p2 for the copy; 7.16.1.3p2 lets `va_end` modify `ap` without
saying how), so 6.7.3p6's premise is not established. The designation
precision for builtin consumers is a follow-up, with #1078. A call to an
external library function goes through the environment, which sees only
erased values (section 3.6): its writes are judged as today, by the
contract's view and the byte rules, and c17-6 stays named for that
route.

Case 1 is bounded in both directions. It is a conjunct *(ruling Q-C,
after round 9)*: 3c's and 3d's checks stay unchanged, 3d's syntactic
recovery (`namedObj`, `addrObj` and their helpers) included, and an
access is refused if they refuse it or if case 1 refuses it. So it is
never more defined than they are, by construction, also where the
designation finds more candidates than 3d's search (an array element
beside a scalar member) or an anchor only `trailElem` provides. It is
never less defined than C17: it applies only to declared designations,
so the object is one *defined* with its type (6.7.3p6 speaks of objects
defined with a qualified type; untyped and `malloc`ed storage keeps the
fallback), and each case it refuses is an ordinary access of the
program, through an actual lvalue, undefined by the clause below. Every
refusal it adds over 3c and 3d is in N7 or N8.

| Refused by case 1 | Example | C17 |
|---|---|---|
| a store (assignment, `++`, `--`, compound assignment, bit-field store) whose written bits lie in a declared scalar whose inherited qualifiers include `const` | `*(int *)&u.x = 1` for `union { const int x; int y; } u` | 6.7.3p6, first sentence: modifying an object defined with a const-qualified type through a non-const lvalue; a member of a `const` object is part of that object (6.5.2.3p3 gives the member the qualification) |
| a character store into a byte of such a scalar | `*(unsigned char *)&u.x = 0` | 6.7.3p6, first sentence (the `unsigned char` lvalue is not const-qualified; 6.5p7 permits the access type, not the modification) |
| a character store to a byte under a declared designated aggregate, judged per written bit: refused when some written bit has a leaf under the aggregate and every leaf under the aggregate holding it is `const` | `*(unsigned char *)&s.in = 0` for a member `const struct { int a, b; } in`; and a byte holding both a writable `unsigned a:1` and a `const unsigned b:1` of one structure, in a union with a writable scalar, written through a saved character pointer to the structure (refused because of `b`; a write to `a` is the defined control) | 6.7.3p6, first sentence: the written bit belongs to a const object within the designated aggregate, so the write modifies it |
| a typed aggregate load or store through a non-volatile lvalue of a declared designated aggregate whose inherited qualifiers include `volatile` | `out = *(struct S *)&u.v` for a member `volatile struct S v` | 6.7.3p6, second sentence; the same decision as 3d's designated case, now also through a stored or converted pointer |
| a typed aggregate store to a declared designated aggregate whose inherited qualifiers include `const` | `*(struct S *)&u.c = src` for `union { const struct S c; struct S w; } u` | 6.7.3p6, first sentence; the cast lvalue is modifiable (6.3.2.1p1, 6.5.16p2), the object is not |
| a load, a store or a character access through a non-volatile lvalue of the program to a byte of a declared scalar whose inherited qualifiers include `volatile` | `int *p = (int *)&u.v; *p` | 6.7.3p6, second sentence: referring to an object defined with a volatile-qualified type through a non-volatile lvalue |
| such an access to a byte under a declared designated aggregate whose own inherited qualifiers include `volatile` (every leaf under it is then volatile) | `*(unsigned char *)&s.regs`, a character read of a member `volatile struct { int a, b; } regs` | 6.7.3p6, second sentence: the lvalue refers to a byte of the volatile aggregate itself. A byte of an unqualified aggregate that overlaps a volatile member (`(unsigned char *)&u.bits` for an unqualified `u.bits` holding `volatile unsigned v:1`) is a representation byte of the unqualified structure (6.3.2.3p7, 6.2.6.1p4), and what is an access to a volatile object is implementation-defined (6.7.3p7) and not defined by the profile, so it keeps 3d's result *(Q-E, after round 12)*; S4 pins that mixed-bit read and write as 3d decides them |

Case 1 refuses nothing else: reads of `const` objects, volatile lvalues
referring to non-volatile objects, every builtin consumer, a zero-length
copy (c17-7, ruling R3), external library calls, the semantics' own
accesses (the `paramRead` that `volEntry` synthesizes for a volatile
parameter at entry, exempt as `EntryRead` today), and the bytes outside
the anchor (case 2) are judged as today. S4 pins that entry to `void
f(volatile int x)`, its binding and its synthesized initialisation keep
today's trace.

`VolTouch`, `VolTouchAgg`, `BFTouch` and the store's `WritableAt` keep
3d's and 3c's checks, `namedObj` included, and add case 1's test on the
designation beside them for the ordinary accesses. S4 pins each added
refusal through a stored pointer, where 3d's recovery does not see the
designated member and overlapping plain storage makes 3d accept, so the
added rule alone refuses it; the direct operand stays as a regression
control. The early compound read is pinned too: `*p += flag` with
`flag` volatile and a saved `int *p` designating the volatile member of
a union with an overlapping plain alternative is refused by
`RedUB.earlyVolObj` before `flag`'s read event (6.5.16.2p3, 6.7.3p6),
beside the late route. S4 also pins, for each builtin consumer, that its decision is
3d's: `__builtin_memcpy(dst, p, 1)` for a saved `const void *p = (const void *)&u.v`,
`union { volatile unsigned v; unsigned plain; } u`, and the same with a
destination cast dropping `volatile`, `__builtin_add_overflow(1, 2, q)`
and a compare-exchange with `expected` a saved `int *q = (int *)&u.v`
(its success, its successful write-back form `casOkWB` and its failure
write-back separately), `va_start`, `va_arg`, `va_copy` and `va_end`
each on a saved pointer to a `volatile va_list` alternative, and an asm
`"+r"` operand and a write-only `"=r"` return store through a saved
pointer are each judged as 3d judges them, one control per check site;
and an ordinary `_Atomic` load beside an atomic builtin load, each
through a saved designation over an overlapping plain alternative, both
keeping 3d's result (Q-G).

External library calls keep today's checks *(ruling R2.2)*. The syntactic recovery (`namedObj`,
`ptrObj`, `parentObj`, `firstMemberObj`, `subscriptObj`, `addrObj` and
their helpers, about 600 trusted lines) is not deleted *(ruling Q-C)*:
it stays as 3d's check, the conjunct above. Its deletion, with the
per-case rules it needs (array edges, anchors only `trailElem` provides,
`RedUB.volCopy`'s dependencies through `VolTouch` and `namedObj`, and
the IR's inputs), is the follow-up #1078, whose acceptance tests are
round 9's four counterexamples. S4 pins the conjunction with those four
programs, each refused as 3d refuses it, and with the leading zero-width
bit-field: for `union { struct { unsigned : 0; volatile int v; } s; int
plain; } u`, `*(int *)&u.s` resolves downward to `v` and is refused by
case 1 (6.7.2.1p12, p15; 6.7.3p6). For this, `Des.resolve`'s initial
member of a structure skips leading unnamed zero-width bit-field entries,
which have no storage (6.7.2.1p12); any other leading bit-field is the
initial member and, having no `Sub` witness, ends the chain. The same
holds through a stored pointer,
where 3d's recovery no longer sees `u.s`. So `PtrSub` adds refusals
wherever the designation is declared: named objects and everything
reached from them by member selection, subscripts, decays, conversions
(which keep or rebase the designation), and whole-pointer copies
through memory. It adds none for an access with no declared designation
at the point of access: a pointer from an integer, bytes, the
environment or a static initialiser, or into untyped storage, until a
later member selection through it makes a declared designation (as for
the bit-field of section 3.2).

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
  one block, or into different blocks, do not alias. So, for a structure
  `struct { int a[2]; int b; } s` (not a union, whose members overlap)
  and a pointer whose retained bound is `s.a`'s, `s.a[i]` does not alias
  `s.b` (N1, N2): an out-of-bounds index is a `wrong` source run, which
  the pass may assume away. A whole-block or widened pointer, or a
  trailing array that the profile treats as flexible, gives no such
  conclusion. Assuming it away is licensed only if the failure counts as
  genuine undefined behaviour under the stronger `Opt.Refines` contract;
  docs/design/OPT.md's classification treats pointer and memory failures
  as model-only today. So the pass PR that uses N1 or N2 first classifies
  those failures as genuine (6.5.6p7, p8, under the profile premises that
  make the array non-flexible) and proves the classification, as OPT.md
  requires.
- **SROA.** A slot may be split into one slot per part only when:
  - no volatile access to the slot is reachable, or the split keeps the
    address of every `Event.vol` it produces, and every pointer value
    such an event carries (`out = &s.b` for `int *volatile out`; OPT
    section 6's event equality);
  - the parts are a disjoint partition of its bytes in every alternative:
    a union, and any aggregate with overlapping alternatives, stays one
    region;
  - every pointer into the slot that is used, other than a root of the
    whole slot feeding a member projection (`&s.a` evaluates a root for
    `s` first), is narrowed to one part and never widened (never
    converted to a character, `void *`, integer or other type, never
    stored where the environment can read it, never passed to the
    environment); a root of the whole slot is used only by such
    projections;
  - no relational comparison, subtraction or equality comparison between
    pointers into different parts is reachable, since each is defined
    within one block (`&s.a < &s.b`, 6.5.8p5; `&s.a[0] + 2 ==
    &s.b[0]` for `int a[2], b[2]`, true when `s.b` follows `s.a`,
    6.5.9p6; and Q4's block-level cases), unless the pass proves the
    split preserves each result;
  - no observation of the representation of a pointer into the slot is
    reachable unless the pass preserves its result: copying a stored
    pointer's bytes into an integer object and computing with it,
    character reads of pointer storage, and decoding pointer fragments as
    an integer (6.2.6.1p4, 7.24.2.1p2). Storing `p = &s.a` and `q = &s.b`
    and subtracting copies of their bytes as `uintptr_t` observes the
    parts' relative placement, though `p` and `q` stay narrowed.
  The pass relates `(slot, part)` to the new slots; the bounds guarantee
  that no access crosses a part.
- **DSE and LICM across member stores** use the same disjointness.
- **SROA, other allocations.** The pass also preserves every placement
  observation involving a split pointer and a pointer outside the slot:
  `&other + 1 == &s.b` is false while `s.b` is interior to `s`, but could
  be true once `s.b` is a slot of its own placed after `other` (6.5.9p6).
  It either excludes such comparisons or proves their results unchanged.
- **`__builtin_object_size` and `__builtin_dynamic_object_size`**
  are not part of this design. `Red.objectSize` keeps today's unknown
  answers, and the checking contracts (`ChkSpec`) are unchanged. A
  subobject-precise type-0 answer, and the exact `_chk` contracts it
  needs, are #1066's design. Its inputs are rulings R2.3, R3.3, R4, R4.B
  and R6 and the round-5 findings. It must first solve the route through
  glibc's inline wrappers, whose destination is the inline function's
  parameter.

What the IR needs (section 7 gives the proofs):
1. The pointer-producing instructions compute `PtrSub` with the shared
   functions:
   - `ptrAdd`'s `whole : Option Nat` becomes `nar : Narrow`: `plain`,
     today's `none`, or member, bit-field designator, decay or complex
     part, with the static data `PtrSub.member` and `PtrSub.decay` take.
     `plain` is ordinary arithmetic (`a + i`, the scaled update of `++p`
     and `p += i`): the address and the commit by displacement are
     today's, `s` is kept with `ev` cleared (section 3.3), and the premise is the shared
     `Mem.PtrAdd` with S2b's bound (6.5.6p8). The lowered initialiser
     offset computations and zero-fill loops use `plain` over whole
     synthetic addresses, whose bound is the block's, so their check is
     today's; the lowering proof covers them. The decay variant has its
     own transition, not `ptrAdd`'s `Mem.PtrAdd` premise: the address is
     unconditionally the operand's, the metadata is the total
     construction of section 3.2, and an ambiguous operand gets
     `ZeroPick`'s choice update, computed from the candidates as C
     computes it (S2c). When C's location probe fails, the IR proceeds,
     the listed decay asymmetry of section 7. S2a pins a null array
     pointer, and S2c a constructed one-valid-candidate operand. The
     bit-field designator variant has its own transition too: it returns
     the original operand unchanged (location and `PtrSub`, a raw `.amb`
     included), checks the composite fit only for a non-volatile field,
     normalises only to validate, and leaves the ambiguity choice
     unchanged, as `Red.bfMember` does. S2a pins a null base with a
     volatile field and a recorded-upper `.amb` base with a non-volatile
     one, on constructed IR;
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
     allocation takes the shape agreed with docs/design/VLA.md section 4.1
     *(ruling Q-D)*. That section as checked in still shows `Stmt.dynAlloc
     s n` and leaves the type snapshot to future work, so the shape here
     is a coordination requirement, and the PR that owns the allocation
     change brings VLA.md section 4.1 into line with it: its `DynDecl` carries the static type template, with
     the variable dimensions as holes; `Inst.dynAlloc s n dims` takes the
     evaluated dimension vector `dims`, instantiates the template with it
     and installs the result in `Block.ty`, the same typed snapshot as
     C's `vlaTy`; `n` stays the canonical byte size, with the checked fact
     `n = vlaExact template dims`. `root` of the slot reads that snapshot,
     so it is C's. Whichever PR lands first owns the allocation change:
     S2a, or VLA.md's PR 2 or 3. If the VLA PR lands first, S2a's IR item
     for dynamic slots is `root` alone. The change also repairs the pre-existing mismatch, C's `vlaTy` against the IR's
     `.untyped` allocation (`IR.allocDyn_vla`), which `MemEq` needs once
     the intake admits the route; S2a makes the two agree. This is an
     intentional IR repair, and one of the two IR decisions S2a changes: the
     existing 3c and 3d checks read `Block.ty` (`NoVolHit`, the
     writability witnesses), so a store to a volatile element or a
     `const` field of a dynamic slot, accepted over `.untyped`, is now
     refused in the IR as C refuses it. C's decisions do not change, and
     the intake's VLA refusal keeps the route out of admitted programs.
     The PR that adds `dims` pins `int a[n][m]` with dimensions `(2, 3)`
     and `(3, 2)`, of equal byte size and different shapes, and extends
     the zero-byte IR fixture to `int a[n][0]` (canonical size 0, a
     one-byte block under `vlaBytes`), checking the typed snapshot, the
     reservation and C/IR memory equality, through C and
     the IR (6.7.6.2p5, p6).

     The other is `ptrConv`'s alignment check. Today the lowering erases a
     pointer conversion, so the IR accepts an explicit misaligned
     `char *` to `int *` conversion that C refuses (`Conv.ptrToPtr`,
     6.3.2.3p7). S2a's `ptrConv` decides it as C does (section 7), so the
     IR now refuses it too. This only removes a `SilentBad` case: C's
     decision does not change, and the IR refuses only where C refuses.

     `root`'s block-side premise, that the address's block exists, is
     guaranteed without a new check:
     - for `.sym`, by the symbol invariant: every linked global has its
       block;
     - for a fixed `.slot`, by the scope invariant: `root` names the
       current instance of the slot, which the CFG allocates at its
       scope's `alloc`, a fresh instance on each re-entry;
     - for a dynamic slot, by its allocation instruction
       (`Inst.dynAlloc s n dims`), which installs the snapshot from the
       allocation-time dimension vector. A later `root` of a dynamic slot
       reads the snapshot the allocation recorded, not the current
       operand.

     S2a pins the incomplete extern root at C level: an array declared
     `extern int a[];` in the accessing unit and completed as `int a[3]`
     in another unit (6.2.7p3, 6.7.6.2p6), decayed in the accessing
     unit, asserting the bound, the path of `a[2]` and no designated
     object at one past. The lowering needs `objSize` for each
     used global and refuses the incomplete declaration today, so the IR
     and flat parts use constructed linked inputs, and a separate test
     keeps the existing lowering refusal; lowering the route is not part
     of this design.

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
a per-instruction simulation, for each route the lowering lowers: today
that excludes the bit-field designator, complex-part lvalues and
compound literals, which the lowering and the intake refuse. For those
three, S2a and S4 prove the C rules and the IR instruction against each
other on constructed IR instructions, and the end-to-end fixtures
belong to the PR that adds the route's lowering. The simulation is for
each lowered root, member selection,
bit-field designator, decay, complex part and conversion, from states
related by `MemEq` with equal operand values, under the agreement of
context that section 3 requires (the same linked unit tables and
`stepMap`, the same `Profile.flexArrays` per unit, and equal dimension
operands; through a bounded, non-fresh base the same trailing `[1]` is
bounded differently under levels 0 and 3, while a fresh root over it
inherits the same bound under both and differs only in its layout
witnesses, `trailElem`),
- C's step and the IR instruction's step give equal results, location and
  `PtrSub`, and equal memory updates (the commit at a decay and at a
  member selection, so `ambChoice` agrees);
- when one of C's premises fails, C's `RedUB` rule applies at that point
  and the IR's step is `Undef` there, except on a known asymmetry listed
  below (the erased decay probe), where the IR may proceed: the instruction has no
  successful `InstrStep`, and the enclosing `Lc.Step.instrUB` or
  `Cfg.Step.opUB` supplies the `wrong` transition that the flat bridge
  needs (C `wrong` too), so the
  backward simulation's `SilentBad` branch applies. Where an old premise
  failed before, the same branch applies as today. The C semantics'
  progress invariant (`SInvAt`) gets the new `RedUB` rules so that C is
  never stuck there;
- a fixture continues after a commit with an alias of the committed
  pointer, and checks that C and the IR agree on its later uses.

**The principle for every decision** *(coordinator ruling at the
round-6 pause)*. For every rule that reads a `PtrSub`, whether a
pointer constructor, a bounds check, an anchor or a qualifier check, the
lowered IR instruction's decision equals C's: the same result, or the
same acceptance or refusal, from states related by `MemEq` with equal
operands. The only alternative is a known asymmetry listed below, where
C refuses and the IR accepts. On such a path the simulation keeps the
`SilentBad` branch: a source run that goes `wrong` there is matched
whatever the IR does.

The IR must never refuse where C accepts. That would be an IR `Undef`
branch C cannot match.

Where the pointer alone does not determine C's decision, the
instruction carries what C's rule reads:
- for an access, the access class (an intrinsic byte copy or a typed
  aggregate assignment, which the IR's one `copy` instruction serves
  today), the access type and the bit-field mask, and for a bit-field
  access also the field's identity. Two fields in different union
  alternatives can share type, offset and mask, so the designator's
  pointer (`Narrow`'s bit-field case computes only the composite's
  `PtrSub`) does not determine it. C keeps the field's path beside the
  composite base (section 3.2). The path depends on the evaluated base's
  designation (`p->f` for `p = k ? (struct S *)&u.a : &u.b` selects
  `u.a.f` or `u.b.f`), so the payload carries the static selector (the
  accessing unit, the composite and the member index), and the IR rule
  computes the path from the evaluated base's `PtrSub` with the same
  function C uses. S4 adds that selector to the payload of each IR memory
  instruction a bit-field access lowers to, and pins one instruction run
  on both alternatives, `const` and not, and two fields with equal type,
  offset and mask. Before S4 no IR rule reads
  it: S3's `Touch` has no IR obligation. The class also says
  whether the access is one of the program's ordinary lvalue accesses or
  a builtin consumer's, since case 1 applies to the first only (section
  5.2), and the lowering emits the same instruction for both: the
  overflow builtins' result store is a `.store` like `*q = 3`, and
  `__builtin_memcpy` is a `.copy` like a structure assignment. So S4 adds
  an origin tag, `ordinary` or `builtin`, to every IR memory instruction
  a builtin consumer lowers to (`.load`, `.store`, `.copy` and the atomic
  instructions), set by the lowering from the C rule it lowers. S4
  audits each excluded consumer's lowering and pins, from equal
  operands, `*q = 3` refused and `__builtin_add_overflow(1, 2, q)`
  accepted for `int *q = (int *)&u.x` in `union { const int x; int y; }
  u`;
- for a complex part (`Narrow`), the alignment-exemption bit that C's
  rule takes from `isMemberLv`. `&__real__ s.z` for a packed member and
  `&__real__ *p` through a saved pointer to it can have equal addresses,
  types and metadata, yet the first is exempt and the second is
  alignment-checked. S2a pins both decisions from equal operands;
- for a conversion (`ConvSub`): the frontend's conversion kind, whether
  the conversion is explicit (`Conv.ptrToPtr`, `Conv.castPtr`) or
  implicit (`Red.convQualImplicit`, arguments, assignments, returns),
  and the source pointee type. The source pointee type and its
  dimension operands are also the identity evidence a conversion to
  a `void` pointer type records (section 3.5); `ev` and `Des.fresh` are
  replicated with the rest of `PtrSub` (ruling Q6), and the IR's
  stores drop `ev` as C's do, so the IR's conversion restores a bound
  exactly when C's does. S2a pins a restoring and a non-restoring round
  trip from equal operands on constructed IR, and an IR store of an
  evidence-bearing value.
  Together these fix the alignment policy,
  so `Conv.ptrToPtr`'s alignment check, its `fromVoidPtr` exemption and
  the qualifier exemptions are decided as in C. Two pairs show the need:
  - a misaligned `void *` and a `char *` with the same location and
    metadata convert differently to `int *`;
  - a misaligned `const int *` obtained through `void *` passes an
    implicit qualifier conversion, which has no alignment premise, but
    fails an explicit qualifier-dropping cast.

  S2a pins both decisions from the same location and metadata.

S2b proves the principle for the bounds and S4 for the attribute
checks, for each affected load, store, copy, and eventful (volatile,
asm) path. In each case the IR rule computes the anchor of section 5.2
with the same functions from the same pointer.

**Known asymmetries**, each kept with its `SilentBad` branch:
- the unsequenced-access checks (`Conflict`, `WriteClash`, `BFClash`).
  They need footprints, which the IR does not have, and the IR keeps no
  `Touch`. S3 changes which source runs go `wrong` by them. Where it
  removes a conflict (D1-D3, D5, D7), a run the bridge matched by
  `SilentBad` now has a successful C counterpart, so S3 audits the
  `SilentBad` uses of these checks in the lowering proofs
  (`Proof/Lower`, such as `CallSearch`) and proves the successful
  simulation for each newly accepted case inside the existing lowering
  domain. Where S3 adds a conflict (N10, N12), the `SilentBad` branch
  still applies. Intake-refused forms keep the separate pins of section
  8.2;
- the intrinsic copy's exact-overlap rule. C refuses
  `__builtin_memcpy(&x, &x, sizeof x)` under 7.24.2.1p2, while the IR's
  `copy` instruction, which also implements `s = s`, allows it. S4 tests
  the intrinsic and the aggregate case together and keeps this
  asymmetry as stated;
- `_Bool` decoding. C's ordinary `_Bool` load fails on a representation
  byte such as `0x02`, while the IR accepts the byte;
- a typed aggregate load or store's alignment. C asks for the
  aggregate's alignment, while the IR's `copy` resolves both operands at
  alignment 1;
- 3d's syntactic recovery, kept as a conjunct *(ruling Q-C)*. C can
  refuse by the operand's syntax where the IR sees only equal values: a
  direct `__builtin_memcpy(dst, (const void *)&u.v, 1)` for `union {
  volatile unsigned v; unsigned plain; } u` is refused through
  `addrObj`, while a saved `const void *p = (const void *)&u.v` copied the same way is
  accepted, and the IR's `copy` cannot tell the two apart. The asymmetry
  is safe: C refuses and the IR accepts, which `SilentBad` matches. It is
  3d's, unchanged; S4's IR obligation covers only case 1's added
  refusals. S4 pins the source and destination forms, asserting that
  the two operands are equal in what the IR's `copy` reads (location,
  bound and designation); they differ in `ev`, which the direct operand
  carries until the call and the saved one lost at its store, and which
  no copy reads;
- array decay's validation. Lowering erases the decay today, while C's
  `decayExtent` asks a byte count chosen from the operand's syntax
  (`derefAddr`), so a direct incomplete-array member and an indirect
  designator of the same type can ask different counts. S2a's `Narrow`
  for a decay computes the metadata and keeps this erasure. S2b's case
  table changes what C asks, and the IR's decay still does not check, so
  the asymmetry is kept through every stage. It covers case (b)'s
  structural fit too, from S2b: the IR decay succeeds (with the total
  metadata) where C's structural fit fails, as for `s.a[2]` decayed for
  `struct { int a[2][3]; int tail[3]; } s`, where the block-only probe
  passes. S2b pins C's refusal, the IR's success and the passing probe
  in one fixture (6.5.6p8, 6.3.2.1p3).

  S2a checks each of these against the existing backward simulation,
  which already matches such a C failure by `SilentBad`, and pins a
  direct incomplete member and an indirect designator at the end of a
  same-sized block. Any further asymmetry S2a finds is added to this
  list in its PR.

S2a's constructor equalities need no later strengthening (section 8.1:
S2a lands the policy machinery the constructors read).

**The obligations, by changed rule** *(consolidation at the round-31
checkpoint; no new scope)*. Every rule S2a-S4 change has its bridge
obligation here; the paragraphs above and sections 3.6, 6 and 8.2 give
the detail. "Equal" is the per-instruction simulation above (equal
result, location and `PtrSub`, equal memory updates, `Undef` where C's
`RedUB` applies); "`SilentBad`" is a listed asymmetry.

| Rule (PR) | IR instruction or route | Obligation |
|---|---|---|
| roots, VLA allocation (S2a) | `root`, `Inst.dynAlloc` | equal; `Block.ty` equal for `MemEq` |
| member, bit-field designator, complex part (S2a; bounds S2b) | `ptrAdd` with `Narrow` | equal; bit-field and complex part on constructed IR |
| decay (S2a; cases S2b; commit S2c) | `Narrow`'s decay | metadata and commit equal; probe and structural fit `SilentBad` |
| plain arithmetic (S2b bound) | `ptrAdd .plain`, `ptrAddDyn` | equal, the commit by displacement included, for the run-time stride too (a constructed `ptrAddDyn` step inside the block that crosses a retained subobject bound is pinned); initialiser offsets and zero-fill loops over whole addresses keep today's check |
| conversions (S2a) | `ptrConv` with `ConvSub` | equal, alignment policy included; `.addr` operands as today |
| typed decode, reload, `fnWhole` (S2a) | `load`, `vload`, `aload`, `armw` with the pointee payload | equal, by the shared dispatch; `va_arg`, CAS, `memberVal`, asm with their lowering PRs (section 8.2) |
| K&R entry conversion (S2a) | the binder, `oldStyle` | equal stored parameter, direct and indirect |
| identity evidence: stores, returns, call results and other builtin results clearing `ev`, `__builtin_memcpy`'s result keeping its destination's (S2a) | stores, `ret` and the call result in C, Lc and Cfg; the lowered `copy`'s reused operand | equal `PtrSub` on both sides; S2a pins the returned metadata of an internal call returning an evidence-bearing `void *`, in C and the IR |
| environment, contract and asm boundary (S2a) | external call, its result and its memory writes | the contract inputs are erased equally (`envView`, `Val.erase`); values the environment delivers are `PtrSub.whole` on both sides |
| static typed initialisers, `Ctx.static` (S2b) | none: typed initialisers are not lowered | none; the relocations are unchanged (R5) |
| access bounds N2, N3 (S2b) | loads, stores, copies, eventful paths | equal decision, and on eventful paths the equal event prefix (`p += 1` through a volatile pointer slot emits the read, then goes `wrong` with no write, on both sides) |
| newly accepted decays (D6, S2c's acceptance change, the outer-length entry of section 4.3) | `Narrow`'s decay, which already succeeds | the decay's `SilentBad` uses in the lowering proofs are audited, and the successful simulation is proved for these runs |
| unsequenced checks (S3) | none (no `Touch`) | `SilentBad` for N10, N12; the audit above for D1-D3, D5, D7 |
| qualifier checks N7, N8 (S4) | loads, stores, copies, atomics, with the selector and origin tag | equal decision for case 1's added refusals; 3d's recovery `SilentBad` |
| intake-refused routes | section 8.2 | its three pins |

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
  `Ptr.loc` (section 3.6), and `__builtin_object_size` keeps today's
  unknown answers (section 6). Behaviour itself changes in both directions:
  a source run newly goes `wrong` (section 4.1), and a run that goes `wrong` today becomes defined
  (D1-D3, D5, section 4.2). S2b's case (c) and the more-defined entries of
  section 4.3 also define runs. S0, S1 and S2a promise unchanged behaviour (S2a's two
  IR verdict changes, section 6, refuse only where C refuses); S2b, S3
  and S4 change it only by their rows, and S2c only by its acceptance
  change (section 8.1).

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

**The subsingleton stage.** PR S1 adds the field, to `.blk` and to
`.amb` alike, while `PtrSub` has no fields (`structure PtrSub` with
`PtrSub.whole := ⟨⟩`), so the change cannot alter any behaviour, and S2a
changes no constructor arity:
- terms become `.blk b off .whole`;
- patterns become `.blk b off _`;
- trusted propositions quantify over the sub (`∀ b o s, p ≠ .blk b o s`),
  and never pin `.whole` unless the rule builds a pointer;
- a constructor pattern that encodes equality by repeating variables
  (`SameObj.ambSame` repeats the ambiguity's indices) gives each operand
  its own metadata parameter, and S2a adds a block-level relational
  control, `&s.a < &s.b` for two scalar members with different
  designations (6.5.8p5), and a constructed comparison of two `.amb`
  values with the same unresolved identifier and different upper
  metadata, which must leave the ambiguity choice unchanged. `pins` keeps its text by taking `Loc` through
  `PlaceCon`.

PR S2a then adds `PtrSub`'s fields. The arity no longer changes, so Lean
reports nothing: an existing equality of pointers silently becomes
stronger, and an existing pattern `_` silently accepts every `PtrSub`.
That is covered by S1's quantified forms and by explicit checks in S2a,
not by the elaborator: every trusted use of `=` and of `DecidableEq` on
`Ptr`, and on the types containing it (`AByte`, `Val`, lists of
fragments and values; not `PlaceCon`, which S1 moves to `Loc`), is
listed and either moved to
`Ptr.loc` (or `Val.erase`) or justified. S2a adds a fixture whose two
pointers have one location and different designations, pinning
`PtrEq`, the recorded placement constraint and `wholePtr`, one with
mixed fragments, and one ordinary whole-pointer reload that keeps its
`PtrSub`. The audit also lists every placement comparison at the sites
that project a `Ptr` to its `Loc`.

### 8.1 PR sequence

All of these come after 3d has merged (section 10.1), and S2b also
after #885 (Q-M, section 10.2). Each trusted diff
goes to the coordinator as a comment-stripped token diff before pushing.
Each PR that adds new undefined behaviour runs the corpus gate of section
10.3 for its rows before it merges.

| PR | Content | Trusted | Untrusted | Size |
|---|---|---|---|---|
| S0 | `C/Ptr.lean`: `Ptr`, `AByte`, `BlockId`, `PlaceCon` copied from the spike and used by C; spike untouched; TRUST.md | ~180 added, ~20 changed | ~50 qualification edits | S |
| S1 | `Loc`; `PlaceCon` over `Loc`; `PtrSub` as a subsingleton; `Ptr.blk b off sub` and `Ptr.amb b₁ b₂ i sub`; every site, mechanically | ~150 | ~3,300 mechanical | M (mechanical) |
| S2a | `Bound`, `Des` with `Des.fresh` and `Des.flex` (`ArrPol`, with the path-sensitive layout lookup the selection-side queries use and the empty-policy preservation lemma), `Ev` and `PtrSub.ev` (recorded by case 3, kept by `void`-to-`void` conversions and the value moves of section 3.5, cleared by stores, call results, other builtin results and every other step), the `.amb` `PtrSub`, `C/PtrSub.lean`'s constructors with `PCtx`; `Profile.flexArrays`, `FlexPolicy`, `Sub`'s and `Leaf`'s policy argument and `Sub.trailElem`, read by no check yet, so the constructors compute their final metadata and S2b need not strengthen S2a's C/IR equality lemmas; `Des.resolve` and `Linked.stepMap`; roots (the IR's `root`; unless VLA.md's PR 2 or 3 lands first, the IR's VLA allocation in VLA.md section 4.1's shape, `Inst.dynAlloc s n dims` installing C's typed `Block.ty`, ruling Q-D), narrowing, conversions, `wholePtr` by location, `envView` and `Val.erase` at every contract and asm boundary; `Red.bfMember`, which keeps the existing checks and adds no commit; no check reads `PtrSub` yet, so C's definedness does not change (the IR's changes only for dynamic slots, which now get C's typed `Block.ty`, and for a misaligned explicit conversion, which `ptrConv` now refuses as C does, section 6); IR annotations and the lowering's per-instruction lemmas; the same-location fixture | ~400 | ~2,000 (lowering, IR, bridge patterns) | L |
| S2b | the bounds: `PtrAdd`, `Resolve`, member, decay cases (a)-(c), with their `RedUB` rules (N1-N5), now reading the policy S2a computes; the static-initialiser and union-extent entries; the acceptance change D6 (section 4.2), with its fixture beside the still-refused whole-pointer control; IR proofs; per-row tables, retirements, fixtures and mutants | ~150 | ~800 (C progress, IR, fixtures) | M |
| S2c | the commit: `Red.arrayDecay`'s `ZeroPick` commit (no row: it makes no execution `wrong`), with the ambiguous-decay entry under c17-160; `Red.bfMember` commits nothing (ruling Q-J, #1093); separately, an acceptance change: an unresolved run-time-row decay with live candidates and too few upper bytes, refused today, now passes its zero-byte probe | ~30 | ~200 | S |
| S3 | `TObj`, `Touch.Same` by designation, the path-carrying producers, the bit-field conflict (N10, N12, D1-D3, D5, D7); the lowering-proof audit of section 7 for the newly accepted cases; `lvRepr` and its family kept as the classifier of touches without declared paths; no IR obligation (section 7) | ~120 added, ~200 deleted | ~500 | M |
| S4 | the qualifier checks by designation (N7, N8), as a conjunct beside 3c's and 3d's unchanged checks (ruling Q-C; the `namedObj` family's deletion is #1078); the IR's per-access obligations for case 1's added refusals only | ~100 added | ~800 | M-L |

**The intake lifts** are not part of this design *(coordinator ruling at
the round-6 pause)*. `PtrSub` leaves the intake unchanged: every
refusal of section 1 stays in place. The routes the intake already
admits keep their semantics' changes as sections 4.1 and 4.2 list them:
pointers from foreign code (#885's remaining run-time-row entry, #1061) and the forms the
refusals do not match (D1 to D3, D5). Lifting the refusals, with the invariant lemma that an
admitted access has a declared designation in every execution and one
refusal per formation where the lemma fails (#1061's formations; an
extern union whose foreign definition leaves its block `unknown`), is
#1067. Section 4.3's case table puts obligations on these
lifts: L3, which admits flexible-array structures, carries K4b's row
text; the PR that lifts `slice.complex` for parts carries K3's; and any
PR that admits a zero-length array's decay carries K5's. Each row goes
to Kim before its PR merges.

S2a is split from S2b and S2c so that the representation, with all of
its proof repair, lands with no change in definedness. The new undefined
behaviour lands in small trusted PRs grouped as ruled *(ruling R2)*: S2b
(N1-N5), S3 (N10, N12), S4 (N7, N8), one table per row; S2c adds no
row.
C17-PROFILE section 9's wording is amended in this PR to allow such
grouping.

### 8.2 Routes the intake refuses

Every route the intake refuses is pinned three ways *(ruling at the
round-26 checkpoint)*: the C verdict in the C semantics; the IR on
constructed input, by its existing instruction sequence (the binder,
the load and store, or the copy), and for a C conflict the IR's
acceptance under section 7's `SilentBad` asymmetry, which needs no IR
`Touch`; and the intake refusal itself, by its named check. A fixture in
this document that names such a route means these three pins. This
consolidates the existing pins and adds no scope.

The routes with no IR lowering today, `va_arg`, compare-exchange,
`memberVal` and asm (section 3.6), have no IR operation whose run could
tell their decisions apart. For them, the IR pin is the shared decision
on constructed inputs where it exists in the IR: the decode dispatch
and `PtrSub.reload` applied to the same fragments and payload type,
and the raw write-back as a store of the original fragments. The
operation-level IR pins (a recorded vararg slot against a foreign one,
a compare-exchange write-back, an aggregate member decode, an asm
pre-read) pass to the PR that lowers each route. The index:

| Route | Where | Intake refusal |
|---|---|---|
| K&R calls through an unprototyped function pointer type, in the defining unit or a separate caller (the discriminator is the call's pointer type; the two-unit prototyped route is admitted and pinned end to end) | section 3, *The context of a rule* | `slice.type`, `slice.conv` elsewhere in the spelling, and `checkUnprotoCall`'s `slice.call` at the call (kr1.c) |
| a bounded character pointer passed unconverted to a K&R `void *` parameter, and an old-style `_Atomic(char *)` parameter | section 3 | `unprotoCallOk` |
| the incomplete `extern int a[]` root completed in another unit | section 6 | the lowering's `objSize` refusal |
| the padded sole-member `_Alignas(8) char a[1]` foreign object | section 2.2 | the composite-member alignment check (`compOk`) |
| the character round trips `(unsigned char *)(union U *)&u.c` against `u.i` and `u.f`, and their saved-ancestor and zero-offset controls | section 5.1 | `slice.union-addr` |
| `va_arg`, compare-exchange, `memberVal` and asm decodes | section 3.6 | no lowering (`.asm`, no `Instr` for the others); operation-level IR pins with the lowering PRs |
| a saved `const void *` passed directly to `__builtin_memcpy` | section 3.7 | `checkMemcpyPtr` (`slice.expr`) |
| the used result of `__builtin_memcpy`, which keeps the destination's evidence | section 3.7 | the discarded-value check (`memcpy_value_discarded`); IR pin on a constructed sequence using the operand after `copy` |
| `&*` on an evidence-bearing `void *`, `((int *)&*(void *)&s.x)[1]` with an initialised `int y` after `x` | section 3.5 | the `void` designator refusal (`VoidPtrTests`); the C verdict (restored, refused) and `ev` after `Red.deref` and `Red.addrOf` at the C boundary; in the IR, where lowering reuses the operand for `&*p`, the reused operand's `ev` asserted at the following `ptrConv` |
| the lock-free atomic `void *` assignment `((int *)(av = (void *)&s.a[1]))[5]` and the exchange `atomic_exchange(&av, (void *)&s.a[1])`, for `_Atomic(void *) av` | section 3.5 | `slice.atomic`; the C verdicts (the assignment's new value restores, the exchange's old value, a load, does not) and constructed IR: `astore` followed by `ptrConv` on the original source operand, since `astore` has no result, and `armw.xchg` with the old slot seeded by a non-null widened pointer into the same array, asserting the old result's and the written fragments' metadata |
| the part pointer's `void *` round trip, `(double *)(void *)&__imag__ s.z + 2` | section 3.5 | `slice.complex`, with an IntakeTests guard for the exact `__imag__` spelling beside the existing `__real__` one; the C verdict, and constructed IR composing the part formation and the two conversions, asserting `+ 2` crosses the restored bound inside the block |
| the `int (*)[]` recording controls, `(int (*)[3])(void *)(q = p) + 1` for `int (*p)[] = &s.a` and its pointer-to-pointer analogue | section 3.5 | `slice.type` (the incomplete-array pointer); the C verdicts (widened), and constructed IR |
| the evaluated VLA casts of the `Ev.dims` fixtures (`int (*)[n]` and `int (*)[n][m]` round trips) | section 3.5 | `slice.vla`; the C verdicts, and constructed IR asserting the restoration right after the cast |
| the exact GNU `void * + 0` on an evidence-bearing value | section 3.5 (the arithmetic rule is section 3.3's) | the documented `slice.expr` guard; the C verdict (`ev` cleared) |
| the value-producing GNU statement expression `((int *)({ (void *)&s.x; }))[1]` | section 3.5 | `slice.expr`; the C verdict (widened) only, as there is no IR operation for it |
| K4a's standalone formations `(void)(u.in.f.a + 1)` and `(void)(u.in.f.a + 3)`, at the default level and at level 3 | section 4.3, K4a | `slice.union-addr` (the decay under `.ptrAdd`); the C and constructed-IR arithmetic verdicts pinned separately |
| the explicit cast-and-add on `__builtin_memcpy`'s result, `(int *)__builtin_memcpy(&s.a[1], &src, sizeof src) + 2` | section 3.7 | an IntakeTests guard for that spelling, beside `memcpy_value_discarded`; the C and constructed-IR verdicts |
| the cross-unit flexible-member fixtures (section 3's A/B bounds routes in both directions and section 3.8's two-source S4 pair), each with ISO `[]` in one unit | sections 3, 3.8 | `compShallowOk` (`slice.type`), and `memberOk` for the qualified-member variants; the C verdicts and constructed IR |
| D1, D2, D3, D5 and D7 | section 4.2 | `slice.union-addr`, `slice.union-unseq` |
| the `objEnv` flexible-tail qualifier fixtures: the element-anchored write `*(unsigned char *)&g.s.data[0] = 0` to byte 9 of a foreign `const char data[1]` (refused, N7, under both startup choices: an array type compatible with `T[1]` has length 1 or is incomplete, 6.7.6.2p6, and an incomplete flexible member's replacement array covers element 0 within the object, 6.7.2.1p18, so every compatible definition has that `const` element), its byte-10 `data[1]` control (3c's), and the `volatile` element-type variants | section 5.2 | the qualified-member check (`memberOk`) |

## 9. The items this replaces

| Item | Lands in | How |
|---|---|---|
| subobject-ptr-bounds (#192) | S2b | N1, N2: bounds by the array (sections 3.3, 3.4); c17-14, c17-17 and c17-98 partly retired |
| fam-ptr-decay (#157, #300) | S2b | the decay resolves the member by designation (case (a)), and a whole pointer asks no bytes for an array that is not a run-time array (`runtimeArray`, case (c)), as #885 already does; the variably modified row routes through a block pointer stay under #885's VLA entry. For a run-time view, a widened `.blk` takes case (a)'s zero-byte probe (D6, section 4.2) only where case (a) applies (a mismatched inner dimension falls to case (c)) and its designation has `d.top.isSome`, while a whole pointer and an unbounded fresh designation keep the legacy request |
| fam-decay (#173, #300) | S2b | the member's decay asks nothing beyond the designation in case (a) when its designation has `d.top.isSome`, which bypasses `decayExtent` (a resolved, unbounded fresh designation with a run-time view takes the legacy request, and a mismatch falls to case (c)), and case (a′) asks case (c)'s request (0 bytes for a fixed row, the run-time size for a run-time row); its syntactic `.member` case stays for case (b) (section 3.2's table), and case (c) uses #885's rule, merged before S2b (Q-M) |
| char-member-followups (#192) | S3, #1067 | the enclosing-union back-cast (section 3.5, D2); members through loaded pointers (c17-100 stays named: without declared paths they are classified as today); the repr tests for VolRMW's pointer variants, rewritten against `TObj`; the compound and postfix whole-expression traces, as S3's fixtures |
| designator-commit (#154) | S2a, #1093 | `Red.bfMember` is added in S2a, with no commit; the commit of an ambiguous base, with its consumers and the dead-fragment read repair it needs first, is #1093's (ruling Q-J; c17-112 stays named) |
| arraydecay-commit (#181) | S2c | `Red.arrayDecay` asks 0 bytes of an unresolved ambiguous base and commits it by `ZeroPick` only when exactly one candidate is valid; with two valid candidates nothing is committed, and c17-108 stays named *(ruling R4.A)*; the zero-byte request for a run-time array updates c17-104 and, if the c17-160 entry is present (added by #885), c17-160 |
| #217's bit-field/character interim rule | S3 | N10 |
| #220's flexible-array layout requirement | not changed | the same-layout requirement of `CompMatch` is about cross-unit compatibility, not provenance; `Des.Decl`'s translation needs only the member correspondence |
| ledger 182:a's C1 and C2 | S3, #1067 | C1 stays as part of the fallback classification, for touches without declared paths (section 5.1); C2's `slice.pun` lifting is widened in #1067 |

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

The interface between S2a and PR 4, in either order: a pointer fragment
(`AByte.frag p j`, or PR 4's form of it) carries the whole `Ptr`,
`PtrSub` included, except identity evidence: a stored fragment's
`PtrSub` has `ev = none`, so an evidence-bearing `void *` stored before
or after the byte redesign gives evidence-free fragments. `wholePtr` reassembles eight fragments of one
location in index order, giving the common `PtrSub` when all agree and
`PtrSub.whole` on mixed metadata, and every other byte mix (integer
bytes, per-bit identities, indeterminate bytes) decodes by PR 4's rules
for integers and pointers, unchanged. Whichever lands second carries the
interface into the other's representation: if PR 4 lands first, S2a
adds `PtrSub` to PR 4's fragment and reassembly; if S2a lands first,
PR 4 keeps the `PtrSub` comparison and its fallback. That PR pins
reassembly after the redesign: a designated pointer stored and reloaded
whole, a mixed-metadata pointer reloaded with `PtrSub.whole`, and an
integer-byte round trip giving `PtrSub.whole`.

### 10.2 Other in-flight work and follow-ups

- **#885** (`decayExtent` gives 0 for non-run-time arrays; c17-160)
  merges before S2b *(ruling Q-M, at the round-20 checkpoint)*: S2b
  starts from main with #885, its case (c) is #885's rule, every probe
  of section 3.2's table is the post-#885 request, and N4 retires
  c17-160 for bounded pointers only. The design specifies no other
  order. If #885 has not landed when S2b is ready to code, S2b waits and
  the coordinator is told. Between S2b and S2c, an unresolved ambiguous
  base asks what main asks after #885 (0 for a fixed array) and, as
  main's `Red.arrayDecay` does, records no commit; S2c then asks 0 for a
  variably modified array too and commits by `ZeroPick` (ruling R4.A).
- **Ledger 182:a's C1 and C2** (the void-ptr agent) land first. S3
  keeps C1 as part of the fallback classification (section 5.1).
- **#455** is subsumed by S3 and #1067.
- **#1066**: the subobject-precise object size and the exact checking
  contracts, split out at the round-6 pause.
- **#1067**: the intake lifts, split out at the round-6 pause.
- **#1040**: the designation-aware `ZeroDst` (c17-7 stays named until
  then; ruling R3).
- **#1041**: designating static and thread-local initialisers (ruling
  R5).
- **#1061**: the hypothetical element of an empty flexible-like array:
  forming addresses inside it past the block's end (ruling R4.C,
  `c17-1037-2`, pre-existing and blocking), and the precise treatment
  this design leaves out at the round-11 checkpoint (the marker, its
  retention rule, the probe and access split, N13 and its corpus scan;
  `c17-1037-1`).
- **#1062**: `litZeroAgg`'s missing bit coordinates, pre-existing.

### 10.3 Risks

- **Real programs that rely on struct-hack trailing arrays, cross-row
  indexing, or cross-row and cross-member comparison.** Three cases:
  - trailing arrays: Q3's default (`flexArrays = 0`) keeps every
    trailing array flexible-like;
  - cross-row and cross-member subtraction and relational comparison:
    Q4 keeps them block-level;
  - cross-row indexing. For `int a[2][3]`, N1 makes `a[0] + 4`
    undefined, and N2 makes the access `a[0][3]` undefined, as J.2's own
    example says (`a[0] + 3` is a valid one-past formation). No ruling
    keeps either defined.

  **The Phase 2 gate estimate (2026-12-21).** The saved collector reports
  cover the tracker's 110 rows: 73 that run and 37 that are only
  compiled. Each row was built with gcc 11.5 at `-O1` with a trapping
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
    it can. It is a proxy with different coverage, not level 3. The
    saved results record nauty-dreadnaut's run as `crashed`
    (/var/tmp/ptrsub-est/strict.json), with no signal or instrumentation
    site recorded, and the lua smoke logs (lua-tables, lua-objects)
    record exit `-4`, a trap. The lua traps show that the stricter
    instrumentation found violations that the default one does not; the
    nauty crash's cause is not recorded. The saved logs do not record
    the trapping source sites. That is consistent with trailing arrays
    indexed past their declared length, which Q3's default keeps
    defined, but the logs alone do not establish the sites; S2b's corpus
    gate records them.
  - Limits, by source form (checked against GCC 11.5's assembly). The
    sanitizer instruments subscripts whose bound GCC knows: a member
    array's or a row's subscript (`p[0][i]` for a pointer `p` to a row of
    three elements, N2's shape) and some VLAs, with a run-time
    comparison, and the address of an element's member, `&p->a[i].m`
    with `a` a non-trailing array of three structures and `i == 3` (an N3
    shape). It does not instrument pure arithmetic, `p[0] + i` (N1's
    shape), arithmetic on a decayed pointer passed elsewhere, the round
    trip restoring a member array's bound (N5, Q2), or a decay one past
    (N4). The 37 tracker rows that are
    compiled but not run (expat, zlib, inih, quake, and most crypto
    libraries) are not covered dynamically.

  **The corpus gate of each retirement PR.** Before S2b, S3 and S4
  merge, the PR measures its rows (N1-N5 for S2b, N5 in particular; N10
  and N12 for S3; N7 and N8 for S4) over the whole tracker
  corpus, the compile-only rows included. `Red` and `Step` are relations
  with no executable interpreter, so the measurement is by proxy, per
  row:
  - *static, every row* *(the principle, ruled at the round-11
    checkpoint)*: the gate covers every evaluation site of every rule
    whose premises the PR changes, and the site list is derived
    mechanically, never maintained by hand. Three generated artefacts,
    each checked in with the PR and regenerated by its script:
    1. *The changed rules.* A Lean script run with `lake env lean`
       (`scripts/PtrSubGate.lean`, beside `scripts/StatementDeps.lean`)
       loads the environment at the merge base and at the head, and marks
       a constant *changed* when its own definition differs (its type
       and value, or for an inductive each constructor's type) or when
       any constant it references is changed, closed over reverse
       dependencies. A constructor is marked by its own type's change or
       by a changed constant among its premises. Premises and the
       conclusion are resolved separately: the relation at the head of
       the conclusion alone does not count as a reference (its other
       arguments do: `Red.litString` builds its footprint with
       `byteWrites` in its conclusion, and a change there marks it), so
       an unchanged
       constructor of a relation with one changed constructor stays
       unmarked, but a premise that runs a relation with a changed
       constructor (`Red.defer` and `Red.compoundHeld` run `Red`) marks
       its constructor, whose sites are its own source sites. A
       constructor deleted at the head is mapped from the merge-base
       environment, where its redex head still exists. The script's
       tests add a changed recursive premise, a deleted constructor and a
       helper used only in a conclusion index. So a change inside `Mem.PtrAdd`, `Mem.Resolve`,
       `Touch.Same` or a conflict predicate marks every constructor that
       applies it, though the constructor's own type is unchanged. The
       script then lists the changed constructors of every inductive
       relation of the C semantics and of the IR's semantics, the
       intermediate ones included (`Red`, `RedUB`, `Step`, `CallStep`,
       `VolStep`, `VolRMW`, `AtomicVolStep`, `AtomicStep`, `BindParams`,
       the initialisation relations, the IR instruction relations).
    2. *The redex kinds.* For each listed constructor the script reads
       its conclusion and records the syntactic node kinds of its redex
       (the `Expr` or `Stmt` constructor at its head, with the operator,
       builtin or conversion kind it matches). Where the conclusion's
       redex is a variable or otherwise generic (`Step.exprConflictUB`,
       `Step.exprUBSome`, `Red.defer` and the held-read rules), the
       table records the fallback *every node*: every full expression
       of the unit for an expression rule, and every statement for a
       statement rule, conflict rules included: a count of accesses is
       not a fallback, since the semantics synthesizes accesses (a
       compound literal's initialising writes, an asm item's pre-read of
       a `"+r"` output) that explicit lvalues do not show. Narrowing a
       conflict rule's sites to full expressions with two or more
       accesses is an exclusion, recorded with a proof that counts the
       synthesized accesses too. A changed constructor whose conclusion
       has no `Expr` or `Stmt` head (a helper relation: `Mem.Resolve`,
       `VaListGet`, `AsmArgs`) is mapped through the constructors that
       apply it, transitively, until a constructor with a source head is
       reached, and gets the union of their node kinds. A transition from
       a state with no source redex (a `.wait` state, such as the asm
       return check of `Step`) is mapped to the statement or expression
       whose step created that state. A redex the semantics
       synthesizes (a `paramRead` lvalue conversion from `volEntry`, a
       compound literal's initialising writes, an asm item's pre-read)
       is mapped to the sites of the rule that produces it: for
       `volEntry`, the entry of every definition with a volatile
       parameter and every call that can reach it. The script's tests
       include an empty-bodied `static void f(volatile int x) {}` called
       internally. A boundary with no creating source
       step, the initial `.wait` at startup and a callback from the
       environment into a function, is mapped to the entry of every
       function the environment can call (an external or address-taken
       definition), and the pointers it delivers are whole (section
       3.6), which the site's review uses. A changed constructor the
       script cannot map by these rules is reported and blocks the gate.
       The script's tests include a helper relation, a `.wait`
       transition, a callback from the initial `.wait` (`Step.callIn`
       through `BindParams`), and an unchanged constructor of a changed
       relation, which must stay unmarked. An IR constructor is mapped back to
       source node kinds through the lowering's per-node table, with the
       same fallback where the table does not narrow it.
    3. *The sites.* An instrumented pass over every elaborated unit, run
       before the intake's filtering (so a unit that an unrelated intake
       check refuses is still scanned; a unit that cannot be elaborated
       is a coverage gap, reported as such, not as zero hits), lists every
       node of a kind in the table, unless a local analysis proves that
       the node cannot reach the changed premise. The analysis is the
       only hand-written part, it may only exclude sites, and each
       exclusion it makes is listed with its reason (a constant index
       within the declared length of a named object in the same
       expression; pointers that are loaded, parameters, call results or
       environment values count as unknown, in any unit).
    The script has its own tests: a change to a predicate's body only
    (a constructor of `Mem.PtrAdd`) must mark `Red.ptrAdd`, a changed
    generic-head rule must give the every-node fallback, a changed
    helper must map to its callers' nodes, and an unmappable constructor
    must block.
    The per-row table is generated from the three artefacts, and the
    allocation is conservative: each row of section 4 names the
    constructors whose changed premises make it, and every discovered
    constructor that no row names is allocated to every row of the PR.
    The PR checks mechanically that the union of the rows' site lists
    and the recorded exclusions covers every discovered constructor and
    every site; a site that none covers has the explicit disposition
    *unassigned*, which is reported and blocks the merge until it is
    assigned or excluded. So N1's arithmetic reaches `Red.ptrCompound`,
    the VLA forms and `VolRMW` as well as `Red.ptrAdd`. Each site is then
    reviewed by hand. A site-level list covers every schedule and every
    operand order, which a run would not;
  - *dynamic, where a proxy exists*: gcc's trapping `-fsanitize=bounds`
    and `-fsanitize=bounds-strict` (N2's subscripts and some N3 shapes,
    by the source forms above) and
    `-fsanitize=object-size` at `-O2` (some N3-N5 shapes), on the rows
    that run. A trap reports only a signal, so each trapping run is
    rerun with the sanitizer's reporting runtime (without the recorded
    GCC 11.5 wrappers' `-fsanitize-undefined-trap-on-error`, with
    `-fno-sanitize-recover`), or its trap address symbolized, to get the
    source location, which is mapped to its elaborated site and so to its
    rows. A trap that cannot be attributed has the disposition
    *unattributed*: it is reported, counted against every row the static
    inventory lists for that program, and blocks the Profile decision
    until it is attributed.

  The PR lists every site and hit, each row's count and the resulting
  decision, and reports them to the coordinator. If real code reaches a
  row, a Profile switch is added for that case (ruling Q2).
- **A wrong resolution** (section 3) would be a P1: it could make a
  defined access undefined through the wrong declared member. The rule
  is restricted to C17's same-address chains, never reaches siblings,
  (structure and union members, 6.7.2.1p15, p16; an array and its
  element 0, by decay, 6.3.2.1p3, and for an explicit conversion between
  an array pointer and an element pointer the model's resolution, which
  6.3.2.3p7 leaves to the round trip),
  gives nothing when the match is not unique, has a fixture per chain
  kind (upward to a structure, to a union, to an array; downward;
  non-unique), and has mutants that drop each direction. One past is no
  longer a resolution case (section 3): its fixtures are the conversion
  fixture, which checks restoration by evidence before resolution, and
  the reload fixture, which checks the reload's own endpoint predicate
  (section 3.6).
- **Cross-unit translation**. Where no translation exists, the rule makes
  a fresh root or the designation is not declared, and the fallback is
  today's rule.

## 11. Deferred to the implementing PRs, and open items

Deferred:
- The exact spelling of `Des.boundOf`, `subAt?` and `Des.Decl`, and
  whether `Des.ty` and `Ev.ty` are `QualType`s or table indices (section 2.2). An
  index alone cannot encode a variably modified snapshot (one
  declaration of `int (*p)[n]` gives several), so an index form carries
  the evaluated dimension vector beside it.
- The `Narrow` and `ConvSub` payloads of the IR instructions (S2a).
- The full fixture list per row of section 4, and the mutants.
- The instrumented intake pass of the corpus gate (section 10.3).

Open, each a later decision, not part of this design's PRs:
- Object size and the checking contracts: #1066, with #1049 and the
  fortify-only aborts of ruling R4.
- C17-PROFILE section 8's remaining whole-object qualifier cases (a
  union's last-stored member; a structure copy over a `const` flexible
  element).
- #1040, #1041 and #1062 (section 10.2).
- #1078: deleting 3d's syntactic qualifier recovery, which this design
  keeps as a conjunct (section 5.2, ruling Q-C), and the designation
  precision for builtin consumers (round-11 checkpoint). A non-goal here.
- #1061: the hypothetical element's precise treatment (round-11
  checkpoint, section 2.2), and the formations at or past the block's
  end it blocks (`c17-1037-2`, section 2.2; section 10.2). A non-goal
  here.
- #1093: the bit-field designator's commit of an ambiguous base (former
  N11), after the dead-fragment read repair (c17-143, c17-144); ruling
  Q-J. A non-goal here.
- #1094: declared-root precision for whole bases (ruling Q-K, which
  supersedes Q-F). A non-goal here.
- #1095: the owner and qualifier anchor of a character byte outside the
  object its designation designates (ruling Q-L). A non-goal here.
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
- R2. The retirements are grouped: S2b (N1-N5), S3 (N6, N10; N6 later dropped), S4 (N7,
  N8), each PR with a table per row of obligation, fixture, mutant and
  anchor update; C17-PROFILE section 9's wording is amended to allow it.
  Later rounds added N12 to S3 (R3.1), N13 to S2b (round 4; moved to
  #1061 at the round-11 checkpoint), and S2c with N11 alone (N9 dropped,
  R4.A; N11 moved to #1093 by Q-J after round 13, so S2c has no row).
- R3. c17-7 stays named and is not in N7; the designation-aware
  `ZeroDst` is #1040.
- R4 (now #1066's input). A design for the object size gives a precise answer only where the contract's abort implies
  C17 undefined behaviour, the unknown answer elsewhere; fortify-only
  aborts are a later Profile decision.
- R5. Static and thread-local initialisers keep `PtrSub.whole`,
  documented as more defined; designating them is #1041; the intake
  lifts (#1067) must not rely on them.
- R6 (now #1066's input). Object-size facts come only from evaluation-free address chains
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
  keep it. The rebase gives the ancestor's own bound, which contains the
  pointer's object but can be narrower than the bound the pointer had (a
  flexible-like extent), and restores a bound from a widened view
  (section 3.5; corrected after round 8, the rule unchanged). Historical:
  superseded by ledger 188 G a (below).
- R2.2. The designated qualifier checks cover ordinary accesses and the
  builtins the semantics executes. External library calls keep today's
  check, and c17-6 stays named for that route (section 5.2). Narrowed
  after round 8: a builtin copy's volatility keeps 3d's result (below).
- R2.3 (now #1066's input). Object size covers type 0 only and tightens the checking
  contracts first; types 1 to 3 keep the unknown answer. #1049 is
  pre-existing.
- R2.4. A flexible member of a structure that is a union member ranges
  to the end of the innermost enclosing union's storage (section 3.8), named as a more-defined entry in
  S2b. After round 4 this goes through `trailElem`, with `famElemIn`
  unchanged (sections 2.2, 3.8). Since G a, S2b's entry covers the
  enforcement through a bounded, non-fresh base; a widened ISO `[]`
  access is K4b's (section 4.3).

Ruled after review round 3:

- R3.1. N12: an access through a stored pointer to a complex part,
  unsequenced with a write of the whole complex object, is 6.5p2
  undefined behaviour, in S3's group. The doc also lists the other
  direction, a part write with a whole read, on the same reading (a
  part is an element of the complex object); S3 has a fixture for each.
- R3.2. D5 is defined, and is named as a more-defined entry in S3
  unconditionally.
- R3.3 (now #1066's input). The object-size guarantee is for glibc's
  wrapper form. A direct call to a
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
- R4.B (now #1066's input). `Red.objectSize` gives `R` only as the size argument of a
  destination-relative checking builtin whose destination is the same
  chain. Every other context gets the unknown answer. Each tightened
  contract states glibc's exact abort condition, with a boundary test
  per builtin. The coordinator then moved object size out of this
  design, at the round-6 pause.
- R4.C. A hypothetical element of an empty flexible member keeps today's
  block checks, so member selection into it where the composite does not
  fit in the block, and arithmetic past the block, stay undefined
  (where the block holds the element, selection stays defined,
  `c17-1037-1`). This is named as less defined than C17,
  blocking #1061. The `hyp` marker added after round 4 was moved to
  #1061 at the round-11 checkpoint (section 2.2).
- R4.D. `Ptr.amb` carries a `PtrSub` for its upper interpretation.
  Reassembly compares by location and falls back to whole (sections
  2.2, 3.2, 3.6).

Ruled at the round-6 pause (narrowing):

- Object size and the checking contracts (former S5) move to #1066; this
  design claims no object-size precision.
- The intake lifts (former S6) move to #1067; this design leaves the
  intake unchanged.
- `Touch` follows one principle (section 5.1), with the producers as a
  checklist.
- The IR obligation is one principle with a list of known asymmetries
  (section 7).

Ruled after the round-6 pause:

- The `lvRepr` family and ledger 182:a's C1 stay, as the fallback
  classification for pairs without declared paths on both touches (N6 is
  dropped; section 5.1).
- A designation records its root's own bound in `Des.top`, which
  `Des.boundOf` gives for the root view itself (section 3). Since ledger
  188 G a (below), a conversion gives it only by a bounded pointer's
  direct upward step along 6.7.2.1p15, p16, or by restoring a saved
  root bound on an exact `void *` round trip (section 3.5).
- R3.5, amended after round 7: the qualifier special case of
  `Des.resolve` matches the corresponding signed or unsigned type only
  when no exact candidate exists (section 3).

Ruled after round 8:

- R2.2 case 1 is narrowed: a builtin copy's volatility keeps 3d's
  result, for the scalar and aggregate rows and for a destination cast
  dropping `volatile`; N8 covers ordinary accesses through a non-volatile
  lvalue of the program only (section 5.2).
- R2.1's summary is corrected: the rebase gives the ancestor's own
  bound, which can be narrower than the pointer's previous bound and
  restores one from a widened view; the rule is unchanged (section 3.5).
  (Since ledger 188 G a, below, the rebase bounds only a bounded
  pointer, along 6.7.2.1p15, p16 steps.)

Ruled after round 9:

- Q-C. S4 keeps 3c's and 3d's checks unchanged, 3d's syntactic recovery
  included, as a conjunct: an access is refused if they refuse it or if
  case 1 refuses it, and S4 deletes nothing. S4's IR obligation covers
  only case 1's added refusals; the direct-operand copy is a listed
  `SilentBad` asymmetry, safe because C refuses (sections 5.2, 7). The
  deletion is #1078, with round 9's four counterexamples as its
  acceptance tests.
- Q-D (coordinating with VLA). The IR's VLA allocation has the shape
  docs/design/VLA.md section 4.1 adopts: `DynDecl` carries the type
  template with the variable dimensions as holes, and `Inst.dynAlloc s n
  dims` instantiates it into `Block.ty`, with `n = vlaExact template
  dims` checked. Whichever of S2a and VLA PR 2 or 3 lands first owns the
  change, and the `(2, 3)` against `(3, 2)` test goes with whichever adds
  `dims` (section 6).

Ruled at the round-11 checkpoint (narrowing; each removed part is a
follow-up with its own design rounds):

- The hypothetical element of an empty flexible-like array is not
  modelled: no `hyp` marker and no N13. Its bytes that the block has stay
  accessible, and one past it formable where the block has the whole
  element, as today, named as `c17-1037-1`;
  the precise treatment is #1061's. R4.C is unchanged (section 2.2).
- Case 1 covers only the program's ordinary lvalue accesses (load,
  store, character, typed aggregate, bit-field). Every builtin consumer
  (`va_*`, compare-exchange's `expected`, the overflow store, the asm
  pre-read, the copy) keeps 3d's and 3c's result; their designation
  precision is a follow-up with #1078 (section 5.2).
- The corpus gate's site list is derived mechanically from the rules
  whose premises the PR changes (section 10.3).
- A complex part is classified only when `__real__` or `__imag__` formed
  it, by a part flag that `Red.complexPartLoc` sets; casts fall back to
  main's classification exactly (sections 3.2, 5.1).

Ruled after round 12:

- Q-E. Case 1's volatile character row applies only when the anchor
  aggregate itself inherits `volatile`; a byte of an unqualified
  aggregate overlapping a volatile member keeps 3d's result (6.7.3p7).
- Q-F. A whole base into a declared block resolves against the block's
  declared view first; a declared block with no such object there stays
  block-only (c17-14's remainder); an untyped or `unknown` block keeps
  the bounded fresh root (section 3.2). Superseded by Q-K after round 13.
- Q-G. Ordinary `_Atomic` lvalue operations are outside case 1, with the
  atomic builtins (#1078).
- Q-H. `litZeroAgg` keeps today's tags until #1062.
- Q-I. K&R parameter entry widens a character or `void` pointer
  parameter's argument by the destination type, an exact-type one
  included: `c17-1037-3`, more defined (section 4.3).

Ruled after round 13 (narrowing; each moved part is a follow-up with its
own design rounds; digest item 94):

- Q-J. The bit-field designator does not commit an ambiguous base:
  `Red.bfMember` adds no commit, c17-112 stays named, and N11 is gone.
  S2c keeps only `Red.arrayDecay`'s `ZeroPick` commit. `Red.bfMember`'s
  commit, every consumer found in rounds 12 and 13, the program-wide alias gate, and
  its prerequisite, the dead-fragment representation reads (c17-143,
  c17-144), are #1093's (section 3.2).
- Q-K, superseding Q-F. Member selection through a whole base, or
  through a widened one whose designation does not resolve, keeps `bound
  = none` and records a fresh-root designation. That root is unbounded
  (`top = none`), so every projection, decay and conversion derived from
  it keeps the block's bound. A widened base whose designation resolves
  (`(struct S *)(unsigned char *)&s`) is not affected: its member
  selection is bounded by the resolved member, as R1 and Q5 give (this
  sentence is superseded by ledger 188 G a, below: the selection is
  widened). N1-N4 do not cover whole
  bases (c17-14's remainder, section 4.1). S2b pins today's block-level
  results for the ABI, `malloc`, integer and byte routes and the
  chained `&e->i.x`. Declared-root precision is #1094's (sections 3,
  3.2).

Ruled at the round-15 checkpoint (digest item 95):

- Q-L. A character access has a declared owner (S3) and a qualifier
  anchor (S4) only when its byte lies in `B`, the object its designation
  designates there; no ancestor is searched. Other bytes keep main's
  classification and 3c's and 3d's result. S3 and S4 pin today's
  verdicts for the widened `u.c[1]` against `u.i` and for an interior
  byte of a volatile `u.a[0]`. The owner search is #1095's (sections
  5.1, 5.2).
- A sticky designation is kept by every conversion but cases 1 and 3,
  and is never rebased: the ancestor rebase of round 14 is dropped
  (section 3.5).

Ruled at the round-20 checkpoint:

- Q-M (sequencing). S2b requires #885 to have merged; the design
  specifies only the post-#885 probes, and the passages and fixtures for
  the other merge order are removed (sections 3.2, 10.2).

Ledger 188, block G, option a (Kim, 2026-12-21):

1. Land the #1061 and #1062 C-SEMANTICS rows on main now (c17-1037-2
   landed with #1137; c17-1037-1 and c17-1062-1 with #1218).
2. Land designation together with the #1067 intake lifts it enables,
   each with a link and an execution invariant.
3. Narrow pointer arithmetic only with a positive array-object witness
   (section 3, *Positive witnesses*). Whether the innermost-union
   endpoint of a flexible member's extent (R2.4) is such a witness is
   not settled here: it is #1227 (SOP G P2.5), which lists the parts
   of this design a change would cascade into.
4. Replace the rule that a conversion back to the designated type
   restores the bound with identity evidence kept through exact round
   trips (section 3.5, *Identity evidence*). Neither that rule nor its
   converse ("never restore") is proved, so neither is a blanket rule.
5. Keep #1066 (`__builtin_object_size`) separate.

Items 3 and 4 amend this design. Where they conflict, they supersede:
- Q2's re-designation "on a round trip back to the designated type":
  the bound comes back only from identity evidence (section 3.5);
- the conversion exception of `Des.resolve` at the one-past position
  (section 3): removed;
- R2.1 as summarised after round 8 ("it restores a bound from a widened
  view"): the upward rebase bounds only a bounded pointer, and only
  along 6.7.2.1p15, p16 steps, not through an array's element 0;
- the round-6 ruling that a conversion back to the root's type restores
  `Des.top`: a bounded pointer's direct upward step along 6.7.2.1p15,
  p16 gives it, and a widened pointer gets it back only by restoring
  saved evidence on an exact `void *` round trip that recorded it;
- Q-K's confirmation that a widened pointer whose designation resolves
  stays bounded at member selection (R1, Q5): member selection and
  decay (case (a)) through it are widened, with the resolved designation
  recorded;
- the typed reload's ancestor bound (section 3.6): a reload at another
  type widens, computing no ancestor bound; its designation is still rebased as case 4 rebases it, for
  `Touch` and the qualifier checks (round 36's P1.1: an unrebased
  designation left a stale volatile anchor for S4);
- the bounds of fresh roots: a fresh root's member selections and decays
  (case (b) included) keep the base's bound (`Des.fresh`), except the
  decay of an empty flexible member, which is sticky with no bound.

Ruled at the round-36 checkpoint (narrowing (b)): identity evidence is
recorded only by a conversion to a `void` pointer type, and kept only
by conversions between `void` pointer types and by value moves within
one full expression, using values not read back from storage; everything else clears it
(section 3.5). That drops the intermediate-type record (`via`, its unit
and dimensions) and the evidence
carried through stores, reloads, pointer fragments copied by `memcpy`, reassembly, atomics, calls,
returns, K&R entry and `va_arg`. Each case that leaves block-defined,
where round 35's rule restored, is in section 4.3's case table with the
row whose full trigger it meets, or with its pending ledger entry or its
obligation on a later lift.

By route, against the stop-round design (07bbbcb5f) that it amends:
every superseded rule made a pointer narrower than the amended rules
do, except one exact round trip the evidence newly restores, where the
old type match did not resolve the designated object: a part pointer's
(`(double *)(void *)&__imag__ s.z` back to `double *`). It
gives back the pointer's own bound before its conversion, only within
one full expression, and is listed in N5 (section 3.5). The comparison
is by source type, not, as the stop round's match was, against the
designation; a source type that does not agree with its designation
records nothing (`(int (*)[3])(void *)(q = p)` for `int (*p)[] = &s.a`
with `int a[2]`, and its pointer-to-pointer analogue), so those round
trips stay widened, as at the stop round (section 3.5). For the bounds
rows, N1 to N5, the amendment only removes undefined behaviour the stop
round had, apart from that restoring route and the #1254 refusals
below (N1 and N2 for a selection under a fixed declaration), each removed case now
defined at the block's bound or at a fresh view's inherited bound where
that is wider than the C17 member range, and disposed of in section 4.3 (c17-14's remainder and
the evidence case table). The design's other rows (N7, N8, N10, N12)
keep their predicates, and their accounting against main is section
4.1's; the witness sets those predicates receive change where the
selection policy changes (ruling on #1254: a level-3 `[1]` selection of
a definition with `[]` no longer gets the definition's extra-element
anchor, so fewer accesses reach the S4 predicate), and separately where
section 5.2 now discards the definition-side element witness for an
`objEnv` element anchor on a possibly flexible array (sweep rows 2 and
6), a changed input to N7 and N8.

One further change narrows, deliberately, in the safe direction under
decision 72 (ruling on #1254, option b): a selection's flexible-like
arrays follow the selecting unit's declaration, so the stop round's
widening of an `objEnv` block's possibly flexible arrays to the block,
and of a defined object's arrays to its definition's flexible member,
is gone. Section 5.2's per-element witness drop for an `objEnv` block
(round 51) also narrows: the element-anchored write to byte 9 of a
foreign `const char data[1]`, which round 50's text kept at 3c's
result, is refused (N7), since every compatible definition has that
`const` element (6.7.6.2p6: a compatible array type has length 1 or is
incomplete; 6.7.2.1p18: the replacement array covers element 0). C17
makes the write undefined (6.7.3p6), so this is a completeness limit
of the frontend's refusal, not a loss of definedness; it is indexed
in section 8.2. At level 3, a unit declaring `a[1]` that reads `a[1]` is now
refused (N2), and one that forms `a + 3` (N1), as C17 makes them
undefined (6.5.6p8 at and past the declared member's one-past
position), where the stop round defined them; the defining unit's own selections keep the
flexible extent (section 3, *The bound of a resolved object*). The
qualifier witnesses still follow the definition (section 5.2).
