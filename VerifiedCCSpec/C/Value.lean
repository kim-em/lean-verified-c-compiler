/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import VerifiedCCSpec.C.Float
import VerifiedCCSpec.C.Complex
import VerifiedCCSpec.C.SmallGaps
import LeanCFrontend.Ast.Program
import VerifiedCCSpec.C.Vla
import LeanCFrontend.Check.WellTyped

/-!
# Types, integer arithmetic, conversions and ABI values

The pieces of the C semantics that depend on types: the scalar types of
the first slice (the integer types and pointers), their sizes, alignments
and memory chunks (from the frontend's `Target` record, never recomputed
here: lean-c-frontend `docs/INTERFACE.md`), the integer operators with
their undefined cases, the conversions of C11 6.3, and the translation of
values to and from the ABI-level values that cross the boundary with the
environment (`docs/C-SEMANTICS.md`, *Values*, *Integers*, *Conversions*,
*Events*).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Scalar types -/

/-- Atomics: the base of an atomic type that the semantics accesses as a
scalar, an integer, pointer or floating type with a format the
semantics has (`fltFmt`: `float` and `double`, and `long double` on
`x86_64_linux_ldbl64`, where it is binary64; not the baseline's x87
`long double`), with the size `sz` the frontend gives the atomic type,
which is the base's (C11 6.2.5p27 lets them differ; GCC's x86-64 sizes
do not, lean-c-frontend `docs/AST.md`, *Atomic types*). The atomic
versions of other types (structures, unions, complex types) are outside
the semantics (docs/C-SEMANTICS.md, *Atomics*). This is the memory
access only: a floating type passed or returned at a call has a separate
condition (`noAbiTy`), under which `long double` has no ABI value on
either target. -/
def atomicScalarOk (T : Target) : CType → Nat → Bool
  | .int k, sz => (T.intLayout k).size == sz
  | .pointer _, sz => T.pointer.size == sz
  | .float k, sz => (fltFmt T k).isSome && (T.floatLayout k).size == sz
  | _, _ => false

/-- The size in bytes of a scalar type of the slice. -/
def scalarSize (T : Target) : CType → Option Nat
  | .int k => some (T.intLayout k).size
  | .pointer _ => some T.pointer.size
  | .float k => (fltFmt T k).map fun _ => (T.floatLayout k).size
  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).size
  -- C23 `nullptr_t`: the size of a pointer to a character type (C23 7.21.2).
  | .nullptr => some T.pointer.size
  -- Atomics: the atomic version of an integer or pointer type, of the
  -- frontend's size, which is its base's (docs/C-SEMANTICS.md, *Atomics*).
  | .atomic b sz _ => if atomicScalarOk T b sz then some sz else none
  | _ => none

/-- The alignment in bytes of a scalar type of the slice. -/
def scalarAlign (T : Target) : CType → Option Nat
  | .int k => some (T.intLayout k).align
  | .pointer _ => some T.pointer.align
  | .float k => (fltFmt T k).map fun _ => (T.floatLayout k).align
  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).align
  -- C23 `nullptr_t`: the alignment of a pointer to a character type (C23 7.21.2).
  | .nullptr => some T.pointer.align
  -- Atomics: the frontend's alignment of the atomic type (`Target.atomicAlign`).
  | .atomic b sz al => if atomicScalarOk T b sz then some al else none
  | _ => none

/-- The size in bytes of a scalar whose layout `scalarSize` gives (an
enumerated type, say, has none: its table is not an argument), or of a one-dimensional
array of a fixed number of them (C11 6.2.5p20: `n` contiguous
elements); `none` otherwise, also for an array of arrays (`int [2][3]`,
an object type of the slice since aggregates PR C), which `objSize`
sizes at any depth where its element's layout is known. -/
def sizeOf (T : Target) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (scalarSize T t).map (n * ·)
  | t => scalarSize T t

/-- The alignment of a scalar whose layout `scalarAlign` gives (an
enumerated type, say, has none), or of a one-dimensional array of them (an array's is
its element type's); `none` otherwise, also for an array of arrays, which
`objAlign` aligns at any depth where its element's layout is known. -/
def alignOf (T : Target) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => scalarAlign T t
  | t => scalarAlign T t

/-! ### Structures and unions

The layout of a structure or union is its unit's composite table entry
(lean-c-frontend `docs/AST.md`, *The composite table*: sizes, alignments
and member offsets computed by the frontend under the System V x86-64
rules, never recomputed here). Composite types name their entry by
index, so the functions below take the unit's table (`Linked.comps`). -/

/-- The size of the structure or union at entry `c` of the table `cs`,
once it is complete. -/
def compSize (cs : Array Composite) (c : CompositeId) : Option Nat :=
  match cs[c]? with
  | some d => if d.complete then some d.size else none
  | none => none

/-- The alignment of the structure or union at entry `c` of `cs`, once it
is complete. -/
def compAlign (cs : Array Composite) (c : CompositeId) : Option Nat :=
  match cs[c]? with
  | some d => if d.complete then some d.align else none
  | none => none

/-- Member `i` of the structure or union at entry `c` of `cs`. -/
def memberOf (cs : Array Composite) (c : CompositeId) (i : Nat) : Option Member :=
  match cs[c]? with
  | some d => d.members[i]?
  | none => none

/-- The size in bytes of an object type, with the unit's composite table
`cs`: a scalar, a complete structure or union, or an array of a fixed
number `n` of elements of an object type, which is `n` times the
element's size (C11 6.2.5p20: `n` contiguous elements, with no padding
between them, 6.5.3.4p6: `sizeof a / sizeof a[0]` is the number of
elements). The element may itself be an array (6.7.6.2p3: `int a[2][3]`
is an array of two arrays of three `int`s), to any depth. It is `sizeOf`
on the types without structures and unions that `sizeOf` gives a size
(`Proof.CStep.objSize_of_sizeOf`). -/
def objSize (T : Target) (cs : Array Composite) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (objSize T cs t).map (n * ·)
  | .composite c => compSize cs c
  | t => scalarSize T t

/-- The alignment of an object type, with the unit's composite table: an
array's is its element type's, to any depth (C11 6.2.5p20, 6.7.6.2p3;
System V AMD64 ABI §3.1.2: "an array uses the same alignment as its
elements"). -/
def objAlign (T : Target) (cs : Array Composite) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => objAlign T cs t
  | .composite c => compAlign cs c
  | t => scalarAlign T t

/-- The memory chunk an object of this type is accessed with. A bit-field
width type (`IntKind.bits`, which GNU `__typeof__((0, s.b))` of a
bit-field `s.b` gives an object; `__typeof__(s.b)` itself is refused) has none: its values are not those of the
chunk of its storage size (a 3-bit `unsigned` holds 0 to 7, C17 6.2.6.1p3,
6.7.2.1p10), and a character read of that chunk would make the
indeterminate-read rule's pick of any byte (`Mem.LoadChar.pick`) a value
of it. Bit-field members are read and written by `BFRead`/`BFWrite`,
never through a chunk; the intake refuses the type (`slice.type`). -/
def chunkOf (T : Target) : CType → Option Chunk
  | .int .bool => some .bool
  | .int (.bits ..) => none
  | .int k => some (.int (T.intLayout k).size (T.isSigned k))
  | .pointer (.mk (.function _) _ _) => some .fnPtr
  | .pointer _ => some .ptr
  | .float k => (fltFmt T k).map .flt
  | .complex k => (cplxFmt T k).map .cplx
  -- Atomics: an atomic integer, pointer or floating object is accessed with
  -- its base's chunk.
  | .atomic (.int .bool) sz _ => if atomicScalarOk T (.int .bool) sz then some .bool else none
  | .atomic (.int k) sz _ => if atomicScalarOk T (.int k) sz then some (.int (T.intLayout k).size (T.isSigned k)) else none
  | .atomic (.pointer (.mk (.function _) _ _)) sz _ => if T.pointer.size = sz then some .fnPtr else none
  | .atomic (.pointer _) sz _ => if T.pointer.size = sz then some .ptr else none
  | .atomic (.float k) sz _ => if atomicScalarOk T (.float k) sz then (fltFmt T k).map .flt else none
  | _ => none

/-! ### Type compatibility (C11 6.2.7)

Types are compared as C compares them: by their meaning, never by the
typedef names they were written with (`QualType.written` is spelling
metadata, lean-c-frontend `docs/AST.md`), and with their qualifiers. The
frontend's `QualType.same` is `partial`, so it cannot be unfolded in the
definitions; this is a total, structural version of the relation C
actually asks for between declarations and calls, compatibility. -/

/-- A type that the default argument promotions change (C11 6.5.2.2p6):
the integer types of rank below `int`, and `float`. An enumerated type
counts as changed here, where its compatible type is not known; across
units, `funCompatIn` asks `promoChangesIn`, which knows it. An
atomic type counts as changed when its non-atomic type does: GCC's
resolution of a point C17 leaves unclear (docs/C-SEMANTICS.md, *Type
compatibility*), under which `int f();` and `int f(_Atomic int x) { ... }`
are compatible and `int f(_Atomic short x) { ... }` is not. -/
def promoChanges : CType → Bool
  | .int .bool | .int .char | .int .schar | .int .uchar | .int .short | .int .ushort => true
  | .float .float | .enum _ => true
  | .atomic b _ _ => promoChanges b
  | _ => false

/-- Array lengths that let two arrays of compatible element types be
compatible (C17 6.7.6.2p6): unless both are integer constant expressions
(`fixed`), when they must be equal, any two: an incomplete length, a
variable one or `[*]` is compatible with every length. -/
def arrayLenCompat : ArrayLen → ArrayLen → Bool
  | .fixed n, .fixed n' => n == n'
  | _, _ => true

mutual
/-- Compatible unqualified types (C11 6.2.7p1, 6.7.2p5: `int` and
`signed int` are one type; 6.7.6.1p2: pointers to compatible types with
identical qualifiers; 6.7.6.2p6: arrays of compatible element types whose
lengths, if both are constant, agree, `arrayLenCompat`; that the lengths
of two variable length arrays in a context requiring compatibility
evaluate equal is not checked; 6.7.6.3p15: functions; 6.2.5p27, 6.7.3p11: the atomic versions of compatible types,
of one recorded size: a model requirement, not a consequence of 6.2.7p1,
which can make two units' structures of different sizes compatible
(`char data[]` with `char data[8]` as last members, 6.7.6.2p6), a pair
`CompMatch` excludes as well; for the other bases the frontend's size is
the base's, so the condition costs nothing. `tyCompatIn` also lets an
incomplete atomic structure or union, of size 0, match). Structures, unions and enumerations are compared by
their entry in the table, which is exact within one translation unit. Across units, the
entries are the units' own, structures and unions are compared member by
member (`tyCompatIn`, `CompMatch`, `Linked.CompatTy`), and enumerated types by
their constants (`enumMatch`, `Linked.enumRel`), and with their
compatible integer types (C11 6.7.2.2p4), which `tyCompatIn` reads in
the units' tables. Here, without the tables, an enumerated type is
compatible only with itself. -/
def tyCompat : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => a == b
  | .enum a, .enum b => a == b
  | .float a, .float b => a == b
  | .complex a, .complex b => a == b
  | .pointer a, .pointer b => qtCompat a b
  | .array a n, .array b n' => qtCompat a b && arrayLenCompat n n'
  | .function f, .function g => funCompat f g
  | .composite a, .composite b => a == b
  | .nullptr, .nullptr => true
  -- Atomics: atomic versions of compatible types (C17 6.2.7p1, 6.2.5p27),
  -- of one size (the frontend's alignments may differ, `docs/AST.md`).
  | .atomic a sz _, .atomic b sz' _ => tyCompat a b && sz == sz'
  | _, _ => false
  termination_by structural t => t

/-- Compatible qualified types: identically qualified versions of
compatible types (C11 6.7.3p10). The typedef name is ignored. -/
def qtCompat : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q == q' && tyCompat t t'
  termination_by structural q => q

/-- Compatible function types (C11 6.7.6.3p15): compatible return types;
if both have prototypes, the same number of parameters, compatible
(unqualified, 6.7.6.3p15) parameter types and the same use of the
ellipsis; if only one has, it has no ellipsis and no parameter type that
the default argument promotions change. (For a K&R definition,
6.7.6.3p15 also compares the prototype's parameters with the
definition's; a call checks this with `ArgsOK`.) -/
def funCompat : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    qtCompat r r' &&
      (if p && p' then v == v' && paramsCompat ps ps'
       else if p then !v && ps.all (fun q => !promoChanges q.ty)
       else if p' then !v' && ps'.all (fun q => !promoChanges q.ty)
       else true)
  termination_by structural f => f

/-- Parameter lists, pairwise, as unqualified types. -/
def paramsCompat : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: qs, .mk t' _ _ :: qs' => tyCompat t t' && paramsCompat qs qs'
  | _, _ => false
  termination_by structural qs => qs
end

/-- What `tyCompatIn` asks of the enumerated types of two units (the
left type's and the right type's, `Linked.enumRel`): which entries of
their enum tables are compatible enumerated types (`rel`), and the
compatible integer type of each unit's entries (`left`, `right`; C17
6.7.2.2p4, `EnumInfo.compatible`), `none` for an entry that is not
complete (a GNU forward reference, whose compatible type is not
chosen yet, 6.7.2.2p4: the type is incomplete until the closing brace). -/
structure EnumCmp where
  rel : Nat → Nat → Bool
  left : Nat → Option IntKind
  right : Nat → Option IntKind

/-- `promoChanges`, with the compatible integer types `K` of the unit's
enumerated types: an enumerated type is changed by the default argument
promotions as its compatible integer type is (C17 6.3.1.1p1: an
enumerated type has its compatible type's rank, so it promotes to `int`
or `unsigned int` when that rank is at most `int`'s, 6.3.1.1p2, which it
is compatible with exactly when its compatible type is one of these, and
is unchanged above it, as with `unsigned long`), an atomic one as its non-atomic
type is (`promoChanges`), and one with no known compatible type counts
as changed. So with `E`'s compatible type `unsigned int`, `int f();`
and `int f(enum E x) { ... }` are compatible, as GCC has them. GCC's
`packed` attribute changes that only when it picks a type the
promotions change: `enum __attribute__((packed)) E { A }` is
`unsigned char`, so not compatible; with `A = 65536` it is still
`unsigned int`, so compatible. -/
def promoChangesIn (K : Nat → Option IntKind) : CType → Bool
  | .enum e => match K e with
    | some k => promoChanges (.int k)
    | none => true
  | .atomic b _ _ => promoChangesIn K b
  | t => promoChanges t

mutual
/-- `tyCompat` across translation units (C11 6.2.7p1): structures and
unions, whose table entries are the units' own, are compared through a
relation `R` between the entries of the two units' composite tables, which
`Linked.CompatBy` asks to relate only member-by-member compatible
entries (`CompMatch`), and enumerated types through the relation `E.rel`
between the entries of their enum tables (`Linked.enumRel`: by their
constants, `enumMatch`). An enumerated type is compatible with its
compatible integer type (C17 6.7.2.2p4), read in its own unit's table
(`E.left`, `E.right`): `enum E` and `unsigned int` for an `E` whose
compatible type is `unsigned int`, as GCC has them; not when the entry
is incomplete. The qualifiers are compared without the alignment of an
aligned typedef (`qtCompatIn`). Otherwise as `tyCompat`. -/
def tyCompatIn (R : Nat → Nat → Bool) (E : EnumCmp) : CType → CType → Bool
  | .void, .void => true
  | .int a, .int b => a == b
  | .enum a, .enum b => E.rel a b
  -- An enumerated type and its compatible integer type (C17 6.7.2.2p4).
  | .enum a, .int k => (E.left a).any (· == k)
  | .int k, .enum b => (E.right b).any (· == k)
  | .float a, .float b => a == b
  | .complex a, .complex b => a == b
  | .pointer a, .pointer b => qtCompatIn R E a b
  | .array a n, .array b n' => qtCompatIn R E a b && arrayLenCompat n n'
  | .function f, .function g => funCompatIn R E f g
  | .composite a, .composite b => R a b
  | .nullptr, .nullptr => true
  -- Atomics: atomic versions of compatible types (C17 6.2.7p1, 6.2.5p27),
  -- of one size; the frontend gives an atomic structure or union whose
  -- type is incomplete in its unit the size 0, which a completed one in
  -- another unit matches (`struct S; _Atomic(struct S) *p;`).
  | .atomic a sz _, .atomic b sz' _ =>
      tyCompatIn R E a b && (sz == sz' || (match a with | .composite _ => sz == 0 || sz' == 0 | _ => false))
  | _, _ => false
  termination_by structural t => t

/-- `qtCompat` across units, with the C qualifiers alone (`Quals.cvr`):
the alignment an aligned typedef gives (`Quals.align`, GCC's `typedef
int AI __attribute__((aligned(8)))`) is no qualifier, and GCC treats
`AI *` and `int *` as compatible. -/
def qtCompatIn (R : Nat → Nat → Bool) (E : EnumCmp) : QualType → QualType → Bool
  | .mk t q _, .mk t' q' _ => q.cvr == q'.cvr && tyCompatIn R E t t'
  termination_by structural q => q

/-- `funCompat` across units; the default argument promotions change an
enumerated type as its compatible integer type (`promoChangesIn`). -/
def funCompatIn (R : Nat → Nat → Bool) (E : EnumCmp) : FunType → FunType → Bool
  | .mk r ps v p, .mk r' ps' v' p' =>
    qtCompatIn R E r r' &&
      (if p && p' then v == v' && paramsCompatIn R E ps ps'
       else if p then !v && ps.all (fun q => !promoChangesIn E.left q.ty)
       else if p' then !v' && ps'.all (fun q => !promoChangesIn E.right q.ty)
       else true)
  termination_by structural f => f

/-- `paramsCompat` across units. -/
def paramsCompatIn (R : Nat → Nat → Bool) (E : EnumCmp) : List QualType → List QualType → Bool
  | [], [] => true
  | .mk t _ _ :: qs, .mk t' _ _ :: qs' => tyCompatIn R E t t' && paramsCompatIn R E qs qs'
  | _, _ => false
  termination_by structural qs => qs
end

/-- Corresponding members `m` and `m'` of two compatible structure or
union types (C11 6.2.7p1), given the relations `R` and `E` for the
entries their types name: the same name (or none for both), bit-field
layout (width included), the same offset, and compatible types. The
recorded alignment (`Member.align`) takes no part: in the driver's units
it is GNU layout data (`packed`, `aligned`, an atomic type's), as the
driver refuses alignment specifiers on members, and the layout is
compared through the offsets, the bit-field data and the structure or
union's size and alignment (`CompMatch`). So two members that differ
only in an alignment specifier match, where C17 6.2.7p1 makes the types
incompatible (docs/C-SEMANTICS.md, *Known imprecisions*). -/
def memberMatch (R : Nat → Nat → Bool) (E : EnumCmp) (m m' : Member) : Bool :=
  m.name == m'.name && m.offset == m'.offset && m.bitField == m'.bitField &&
    qtCompatIn R E m.type m'.type

/-- The members `ms` of a union correspond one to one to the members
`ms'` of another (C17 6.2.7p1, which lets a union list them in any
order): some reordering `σ` of `ms'` matches `ms` member by member
(`memberMatch`). -/
def MembersCorrespond (R : Nat → Nat → Bool) (E : EnumCmp) (ms ms' : List Member) : Prop :=
  ∃ σ, σ.Perm ms' ∧ ms.length = σ.length ∧ (ms.zip σ).all (fun mm => memberMatch R E mm.1 mm.2) = true

/-- Entries `c` and `c'` of two units' tables are compatible structure or
union types (C11 6.2.7p1), given the relation `R` for the entries their
members name (and `E` for the enumerated types they name): the same tag
(or none for both) and kind; and, if both are complete, a one-to-one
correspondence between their members (`memberMatch`: names, offsets,
bit-field layouts and types, not recorded alignments), and the
same size and alignment. The layout is a requirement of this model, not
of 6.2.7p1, which asks only that the members correspond: compatible
types usually share a layout on one target, but not always (`struct S
{ char tag; char data[]; }` and the same with `char data[1]` have
compatible members, 6.7.6.2p6, and sizes 1 and 2 on x86-64), so such
pairs are refused (docs/C-SEMANTICS.md, *Type compatibility*). Whether
a structure ends in a flexible array member (`hasFlexibleArray`) takes
no part either: `char data[]` and `char data[1]` as last members are
compatible (6.7.6.2p6), so `struct F { long n; char tag; char data[];
}` and the same with `char data[1]`, both of size 16, are compatible.
Whether GCC's
`packed` attribute was written takes no part: it is no C type
information, and the layout it gives is compared (offsets, alignments,
size). A
structure's members correspond in order; a union's in any order
(`MembersCorrespond`). An incomplete entry is compatible with any of its
tag and kind (6.2.7p1: the further requirements are of types completed
in both). -/
def CompMatch (R : Nat → Nat → Bool) (E : EnumCmp) (c c' : Composite) : Prop :=
  c.tag = c'.tag ∧ c.isUnion = c'.isUnion ∧
    ((c.complete && c'.complete) = true →
      c.size = c'.size ∧ c.align = c'.align ∧
        if c.isUnion then MembersCorrespond R E c.members.toList c'.members.toList
        else c.members.size = c'.members.size ∧
          (c.members.toList.zip c'.members.toList).all (fun mm => memberMatch R E mm.1 mm.2) = true)

/-- `v` is a value of the integer type `k` (C11 6.2.5, 6.2.6.2). -/
def InRange (T : Target) (k : IntKind) (v : Int) : Prop := T.intMin k ≤ v ∧ v ≤ (T.intMax k : Int)

instance (T : Target) (k : IntKind) (v : Int) : Decidable (InRange T k v) := by
  unfold InRange; infer_instance

/-! ### Integer arithmetic

`ArithKind.signed w` and `.unsigned w` are the frontend's: the operation
is performed in that type, the operands already converted to it. `none`
means the operation is undefined. -/

/-- `x` fits a signed type of width `w`. -/
def FitsSigned (w : Nat) (x : Int) : Prop := -(2 ^ (w - 1) : Int) ≤ x ∧ x < 2 ^ (w - 1)

instance (w : Nat) (x : Int) : Decidable (FitsSigned w x) := by unfold FitsSigned; infer_instance

/-- Reduction modulo `2 ^ w` (C11 6.2.5p9: unsigned arithmetic cannot
overflow). -/
def wrapU (w : Nat) (x : Int) : Int := x % (2 ^ w : Int)

/-- The two's-complement reading of `x` modulo `2 ^ w`. -/
def wrapS (w : Nat) (x : Int) : Int := (BitVec.ofInt w x).toInt

/-- A signed result: defined only if representable (C11 6.5p5: an
exceptional condition, a result not in the range of representable
values, is undefined). -/
def checkS (w : Nat) (x : Int) : Option Int := if FitsSigned w x then some x else none

/-- The integer operators, in arithmetic `signed w` (`signed = true`) or
`unsigned w`. For shifts `b` is the right operand, of its own promoted
type. Undefined cases:
* signed overflow of `+`, `-`, `*` (C11 6.5p5);
* division or remainder by zero (6.5.5p5);
* a signed quotient that is not representable (`INT_MIN / -1`), which
  makes `%` undefined too (6.5.5p6);
* a shift by a negative amount or by at least the width (6.5.7p3).

A signed left shift by `0 ≤ b < w` is GCC's (its manual, *Integers
implementation*): `a * 2 ^ b` reduced modulo `2 ^ w` and read as a
signed `w`-bit value, also for a negative `a` or
a result not representable, which C17 leaves undefined (6.5.7p4;
docs/C-SEMANTICS.md, *More defined than C17*, c17-137).
Signed division truncates toward zero (6.5.5p6). A right shift of a
negative signed value is implementation-defined (6.5.7p5); the semantics
fixes an arithmetic shift (docs/C-SEMANTICS.md,
*Implementation-defined behaviour*). Bitwise operators act on the
two's-complement representation (6.2.6.2p2; every C23 integer type is
two's complement, and every type of the target is). -/
def intArith (op : ArithOp) (signed : Bool) (w : Nat) (a b : Int) : Option Int :=
  let bit (f : BitVec w → BitVec w → BitVec w) : Int :=
    let r := f (BitVec.ofInt w a) (BitVec.ofInt w b)
    if signed then r.toInt else r.toNat
  match op with
  | .add => if signed then checkS w (a + b) else some (wrapU w (a + b))
  | .sub => if signed then checkS w (a - b) else some (wrapU w (a - b))
  | .mul => if signed then checkS w (a * b) else some (wrapU w (a * b))
  | .div => if b = 0 then none else if signed then checkS w (a.tdiv b) else some (a / b)
  | .rem => if b = 0 then none else
      if signed then (if FitsSigned w (a.tdiv b) then some (a.tmod b) else none) else some (a % b)
  | .shl => if b < 0 ∨ (w : Int) ≤ b then none else
      if signed then some (wrapS w (a * 2 ^ b.toNat))
      else some (wrapU w (a * 2 ^ b.toNat))
  | .shr => if b < 0 ∨ (w : Int) ≤ b then none else some (a / 2 ^ b.toNat)
  | .bitAnd => some (bit (· &&& ·))
  | .bitXor => some (bit (· ^^^ ·))
  | .bitOr => some (bit (· ||| ·))

/-- The arithmetic of an integer `ArithKind`: signedness and width. -/
def arithIntOf : ArithKind → Option (Bool × Nat)
  | .signed w => some (true, w)
  | .unsigned w => some (false, w)
  | _ => none

/-- Unary minus and complement (C11 6.5.3.3p3–4). Negating the most
negative signed value overflows (6.5p5). -/
def intUnary (op : UnaryArith) (signed : Bool) (w : Nat) (a : Int) : Option Int :=
  match op with
  | .neg => if signed then checkS w (-a) else some (wrapU w (-a))
  | .bitNot => let r := ~~~(BitVec.ofInt w a); some (if signed then r.toInt else r.toNat)

/-- A comparison of two numbers (C11 6.5.8p6, 6.5.9p3). -/
def cmpNum (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .lt => decide (a < b) | .gt => decide (b < a) | .le => decide (a ≤ b) | .ge => decide (b ≤ a)
  | .eq => decide (a = b) | .ne => decide (a ≠ b)

/-- Integer-to-integer conversion (C11 6.3.1.2, 6.3.1.3): to `_Bool`,
nonzero is 1; to an unsigned type, reduction modulo `2 ^ N` (6.3.1.3p2);
to a signed type, the value if representable, otherwise
implementation-defined (6.3.1.3p3), which the semantics fixes as
reduction modulo `2 ^ N` into the type's range (docs/C-SEMANTICS.md,
*Implementation-defined behaviour*). -/
def convInt (T : Target) (k : IntKind) (v : Int) : Int :=
  if k = .bool then (if v = 0 then 0 else 1)
  else if T.isSigned k then wrapS (T.intWidth k) v
  else wrapU (T.intWidth k) v

/-! ### Integer builtins (GCC; milestone 4)

The byte swap and bit counts of GCC's builtins (`__builtin_bswap16/32/64`,
`__builtin_clz`, `__builtin_ctz`, `__builtin_popcount` and their `l` and
`ll` variants; docs/C-SEMANTICS.md, *Builtins*). The frontend converts
the operand to the unsigned type of the builtin's width `w`, in bits
(lean-c-frontend `docs/AST.md`, *Builtins*), so `BitVec.ofInt w a` is the
operand's bits. The counts are Lean core's `BitVec.clz`, `BitVec.ctz`
and `BitVec.cpop`; `clz` and `ctz` of zero are undefined (GCC's manual),
so they have no value there. -/

/-- The `n` low bytes of `x` in reverse order: the lowest byte becomes
the highest. -/
def byteSwap : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 256 * 256 ^ n + byteSwap n (x / 256)

/-- The byte swaps and bit counts at the widths of this slice's fixed-width
set: 16, 32 and 64 bits for a byte swap, 32 and 64 for a count (the
widths the frontend gives `__builtin_bswap16/32/64` and the `clz`, `ctz`
and `popcount` forms). Others, such as `__builtin_bswap128` or the
generic `__builtin_clzg`, are outside the slice. `kidsOf` and
`NodeInSlice` use it, so a node at another width is stuck, not
undefined. -/
def bitWidthOk : Builtin → Bool
  | .bswap w => w == 16 || w == 32 || w == 64
  | .clz w | .ctz w | .popcount w => w == 32 || w == 64
  | _ => false

/-- The value of a byte-swap or bit-count builtin on the operand `a`;
none for zero under `clz` and `ctz` (undefined), for a width the
frontend does not give, and for every other builtin. -/
def bitBuiltin (b : Builtin) (a : Int) : Option Int :=
  match b with
  | .bswap w => if w = 16 ∨ w = 32 ∨ w = 64 then some (byteSwap (w / 8) (BitVec.ofInt w a).toNat) else none
  | .clz w => if (w = 32 ∨ w = 64) ∧ BitVec.ofInt w a ≠ 0 then some (BitVec.ofInt w a).clz.toNat else none
  | .ctz w => if (w = 32 ∨ w = 64) ∧ BitVec.ofInt w a ≠ 0 then some (BitVec.ofInt w a).ctz.toNat else none
  | .popcount w => if w = 32 ∨ w = 64 then some (BitVec.ofInt w a).cpop.toNat else none
  | _ => none

/-- The infinitely precise result of an overflow-checking builtin
(`__builtin_add_overflow`, `sub`, `mul`; GCC's manual, *Integer Overflow
Builtins*): the operation on the operands' values as mathematical
integers. -/
def ovfOp : OverflowOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-! ### Truth values -/

/-- The truth value of a scalar used as a condition, or as an operand of
`!`, `&&`, `||`, `?:` (C11 6.8.4.1p2, 6.8.5p4, 6.5.3.3p5, 6.5.13p3,
6.5.14p3, 6.5.15p4): whether it compares unequal to 0. Using an
indeterminate value, or a pointer to a dead object (C11 6.2.4p2), has no
truth value (undefined). -/
def truth (m : Mem) : Val → Option Bool
  | .int v => some (v != 0)
  | .ptr p => m.ptrTruth (m.norm p)
  | v@(.f32 _) | v@(.f64 _) => fltTruth v
  | v@(.c32 _ _) | v@(.c64 _ _) => cplxTruth v
  | _ => none

/-! ### Conversions (C11 6.3) -/

/-- A scalar type of the slice: an integer type, a pointer type, a
floating type with values (`float`, `double`; not `long double`), or a
complex type with values (C11 6.2.5p21: the arithmetic types are scalar
types). -/
def IsScalar (T : Target) : CType → Prop
  | .int _ | .pointer _ => True
  | .float k => (fltFmt T k).isSome
  | .complex k => (cplxFmt T k).isSome
  | _ => False

/-- An array type with a run-time length at some depth (`int[n]`,
`int[2][n]`, `int[*]`): variably modified. -/
def runtimeArray : CType → Bool
  | .array (.mk t _ _) len => lenRuntime len || runtimeArray t
  | _ => false
  termination_by structural t => t

/-- The alignment of the innermost element of an array type: for a
complete array, a VLA of a positive bound or of unspecified size
(`int[*]`) included, the array's (C17 6.5.3.4p3, 6.7.6.2p4), and, as the
model's layout rule, also for an incomplete array of unknown size
(`int[]`): `objAlign`'s with the unit's composite
table, or, where that gives none, the frontend's layout of the unit `P`
(`alignOfTy`: enumerated, atomic and x87 `long double` types, and the
complex types `scalarAlign` does not cover). Separately, at least the
alignment the frontend keeps on an element type at any depth
(`Quals.align`, from an `aligned` attribute on a typedef, a GCC
extension). -/
def rowAlign (T : Target) (P : Program) : CType → Nat
  | .array (.mk t q _) _ => max q.align (rowAlign T P t)
  | t => ((objAlign T P.composites t).orElse fun _ => LeanCFrontend.Check.alignOfTy T P t).getD 1
  termination_by structural t => t

/-- The alignment a pointer to `q` must have (C11 6.3.2.3p7), with the
unit's program `P`: that of the referenced type, an array's its innermost
element's at any depth, also for an unknown or run-time length (`int
[2][3]`, `int []`, `int [n]` ask `int`'s; `rowAlign`), a structure's or
union's its table entry's, an enumerated type's its compatible type's,
and at least the alignment the frontend keeps on the pointee type
(`Quals.align`). The natural layout falls back to 1 for the types
without one here (for example `void`, a function type, an incomplete
structure or union, an incomplete GNU enumerated type, an `_Atomic`
incomplete structure or union, recorded at alignment 0) before the
maximum with `Quals.align`. The result is the
requirement of the checked branch of `Conv.ptrToPtr`. -/
def ptrAlign (T : Target) (P : Program) (q : QualType) : Nat :=
  max q.quals.align (rowAlign T P q.ty)

/-- A pointer to (qualified or unqualified) `void`. -/
def fromVoidPtr : CType → Bool
  | .pointer (.mk .void _ _) => true
  | _ => false

/-- `src` is a pointer to a type of which `q` is a version with the same
or more qualifiers (C11 6.3.2.3p2: `int *` to `const int *`), and with
the same GNU `aligned` alignment (`Quals.align`). -/
def addsQuals (src : CType) (q : QualType) : Bool :=
  match src with
  | .pointer q' => CType.same q'.ty q.ty && q.quals.includes q'.quals && q.quals.align == q'.quals.align
  | _ => false

/-- `src` and `dst` are pointers to the same type, differing at most in
its qualifiers, with the same GNU `aligned` alignment (`Quals.align`):
`int *` and `const int *`, `void **` and `void *const *`
(`Red.convQualImplicit`). -/
def qualsOnly (src dst : CType) : Bool :=
  match src, dst with
  | .pointer q', .pointer q => CType.same q'.ty q.ty && q'.quals.align == q.quals.align
  | _, _ => false

/-- The conversions of the slice, as the frontend tags them
(`ConvKind`), from type `src` to type `dst` in the unit `P`: `Conv T P m
k src dst v m' v'`.
Lvalue conversion and the decays are not value conversions; the
expression rules handle them. -/
inductive Conv (T : Target) (P : Program) (m : Mem) : ConvKind → CType → CType → Val → Mem → Val → Prop
  /-- Integer to integer (promotions, usual arithmetic conversions,
  default argument promotions, conversion as if by assignment, casts). -/
  | int {k src dst k₁ k₂ v} : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨
      k = .assign ∨ k = .cast → src = .int k₁ → dst = .int k₂ →
      Conv T P m k src dst (.int v) m (.int (convInt T k₂ v))
  /-- A scalar to `_Bool` (C11 6.3.1.2): 0 if it compares equal to 0. -/
  | toBool {src dst v t} : truth m v = some t → Conv T P m .toBool src dst v m (.int (if t then 1 else 0))
  /-- A null pointer constant to a pointer type (C11 6.3.2.3p3). -/
  | nullInt {src dst} : Conv T P m .nullToPointer src dst (.int 0) m (.ptr (.addr 0))
  | nullPtr {src dst p} : Conv T P m .nullToPointer src dst (.ptr p) m (.ptr p)
  /-- Pointer to integer (C11 6.3.2.3p6), exposing the provenance (TS
  6010). A result that is not representable in the integer type is
  undefined (6.3.2.3p6), so there is no rule for it; neither is there one
  for a pointer to a dead object (6.2.4p2). -/
  | ptrToInt {src dst k p m' a} : dst = .int k → m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a →
      InRange T k a.toNat → Conv T P m .pointerToInt src dst (.ptr p) m' (.int a.toNat)
  /-- Integer to pointer to an object type (C11 6.3.2.3p5,
  implementation-defined; TS 6010 PNVI-ae-udi): the integer's 64-bit
  pattern, with the provenance `Mem.IntToPtr` gives it. -/
  | intToPtr {src dst q v p} : dst = .pointer q → (∀ f, q.ty ≠ .function f) → m.IntToPtr (BitVec.ofInt 64 v) p →
      Conv T P m .intToPointer src dst (.int v) m.bumpAmb (.ptr p)
  /-- Integer to pointer to a function type (C11 6.3.2.3p5,
  implementation-defined): the function exposed at that address, or,
  with none there, that address with empty provenance
  (`Mem.IntToFunPtr`). -/
  | intToFunPtr {src dst q f v p} : dst = .pointer q → q.ty = .function f →
      m.IntToFunPtr (BitVec.ofInt 64 v) p → Conv T P m .intToPointer src dst (.int v) m (.ptr p)
  /-- Pointer to pointer. For the model's alignment check, see `fromVoidPtr`, `addsQuals`,
  `ptrAlign` and `Mem.Aligned` (docs/C-SEMANTICS.md, *Conversions* and *Alignment*). -/
  | ptrToPtr {src dst q p} : dst = .pointer q →
      (fromVoidPtr src = true ∨ addsQuals src q = true ∨ m.Aligned (m.norm p) (ptrAlign T P q)) →
      Conv T P m .pointerToPointer src dst (.ptr p) m (.ptr p)
  /-- A cast to `void` discards the value (C11 6.3.2.2). -/
  | toVoid {src dst v} : Conv T P m .toVoid src dst v m .void
  /-- An integer of at most 64 bits to a floating type (C11 6.3.1.4p2,
  `intToFlt`): always defined. (The result is named by an equation, so
  that `cases` on a conversion to a given value can unify it.) -/
  | intToFlt {k src dst k₁ fk f v r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      T.intWidth k₁ ≤ 64 → dst = .float fk → fltFmt T fk = some f → intToFlt T k₁ f v = r →
      Conv T P m k src dst (.int v) m r
  /-- A floating value to an integer type of at most 64 bits other than
  `_Bool` (C11 6.3.1.4p1, `fltToInt`; the wider types are `fltToWide`,
  as for `intToFlt` and `wideToFlt`): undefined when the truncated value is out of
  range (6.3.1.4p1), and for a NaN or an infinity (outside its finite
values; C11 4p2), so there is no rule for those.
  Conversion to `_Bool` is `toBool` (6.3.1.2). -/
  | fltToInt {k src dst fk f k₂ v r} : (k = .assign ∨ k = .cast) → src = .float fk → fltFmt T fk = some f →
      dst = .int k₂ → k₂ ≠ .bool → T.intWidth k₂ ≤ 64 → fltToInt T k₂ f v = some r →
      Conv T P m k src dst v m (.int r)
  /-- Between the floating types (C11 6.3.1.5, `FltConv`): any result the
  C view permits; never undefined. -/
  | fltToFlt {k src dst fk₁ fk₂ f₁ f₂ v v'} :
      (k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) → src = .float fk₁ →
      fltFmt T fk₁ = some f₁ → dst = .float fk₂ → fltFmt T fk₂ = some f₂ → FltConv f₁ f₂ v v' →
      Conv T P m k src dst v m v'
  -- The complex slice (C11 6.3.1.6, 6.3.1.7; docs/C-SEMANTICS.md,
  -- *Complex types*). A complex value never converts by the integer
  -- promotions or the default argument promotions (6.5.2.2p6 promotes
  -- only `float`).
  /-- An integer of at most 64 bits to a complex type (C11 6.3.1.7p1): the
  real part is the integer converted to the corresponding real type
  (`intToFlt`), the imaginary part `+0`. -/
  | intToCplx {k src dst k₁ fk f v re r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      T.intWidth k₁ ≤ 64 → dst = .complex fk → cplxFmt T fk = some f → intToFlt T k₁ f v = re →
      cplxOfParts re (f.val f.zero) = some r → Conv T P m k src dst (.int v) m r
  /-- A real floating value to a complex type (C11 6.3.1.7p1): the real
  part converted to the corresponding real type (`FltConv`), the
  imaginary part `+0`. -/
  | fltToCplx {k src dst fk₁ fk₂ f₁ f₂ v re r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) →
      src = .float fk₁ → fltFmt T fk₁ = some f₁ → dst = .complex fk₂ → cplxFmt T fk₂ = some f₂ →
      FltConv f₁ f₂ v re → cplxOfParts re (f₂.val f₂.zero) = some r → Conv T P m k src dst v m r
  /-- Between the complex types (C11 6.3.1.6): each part converted
  (`FltConv`). -/
  | cplxToCplx {k src dst fk₁ fk₂ f₁ f₂ v re im re' im' r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) →
      src = .complex fk₁ → cplxFmt T fk₁ = some f₁ → dst = .complex fk₂ → cplxFmt T fk₂ = some f₂ →
      cplxRe v = some re → cplxIm v = some im → FltConv f₁ f₂ re re' → FltConv f₁ f₂ im im' →
      cplxOfParts re' im' = some r → Conv T P m k src dst v m r
  /-- A complex value to a real floating type (C11 6.3.1.7p2): the
  imaginary part is discarded and the real part converted (`FltConv`).
  The usual arithmetic conversions never convert a complex operand to a
  real type (6.3.1.8p1: the domain is kept). -/
  | cplxToFlt {k src dst fk₁ fk₂ f₁ f₂ v re r} : (k = .assign ∨ k = .cast) →
      src = .complex fk₁ → cplxFmt T fk₁ = some f₁ → dst = .float fk₂ → fltFmt T fk₂ = some f₂ →
      cplxRe v = some re → FltConv f₁ f₂ re r → Conv T P m k src dst v m r
  /-- A complex value to an integer type of at most 64 bits other than
  `_Bool` (C11 6.3.1.7p2, 6.3.1.4p1): the imaginary part is discarded and
  the real part converted (`fltToInt`), undefined where that is. To
  `_Bool` the conversion is `toBool` (6.3.1.2: either part nonzero). -/
  | cplxToInt {k src dst fk f k₂ v re r} : (k = .assign ∨ k = .cast) → src = .complex fk →
      cplxFmt T fk = some f → dst = .int k₂ → k₂ ≠ .bool → T.intWidth k₂ ≤ 64 → cplxRe v = some re →
      fltToInt T k₂ f re = some r → Conv T P m k src dst v m (.int r)
  /-- An integer of more than 64 bits (`__int128`, `unsigned __int128`)
  to a complex type (C11 6.3.1.7p1): the real part is the integer
  converted to the corresponding real type (`wideIntToFlt`, as
  `wideToFlt`), the imaginary part `+0`. -/
  | wideToCplx {k src dst k₁ fk f v re r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      64 < T.intWidth k₁ → dst = .complex fk → cplxFmt T fk = some f → wideIntToFlt f v = re →
      cplxOfParts re (f.val f.zero) = some r → Conv T P m k src dst (.int v) m r
  /-- A complex value to an integer type of more than 64 bits (C11
  6.3.1.7p2, 6.3.1.4p1): the imaginary part is discarded and the real
  part converted (`fltToInt`, as `fltToWide`), undefined where that is. -/
  | cplxToWide {k src dst fk f k₂ v re r} : (k = .assign ∨ k = .cast) → src = .complex fk →
      cplxFmt T fk = some f → dst = .int k₂ → 64 < T.intWidth k₂ → cplxRe v = some re →
      fltToInt T k₂ f re = some r → Conv T P m k src dst v m (.int r)
  -- Small constructs (docs/C-SEMANTICS.md, *Small constructs*): identity
  -- casts, and the integer types wider than 64 bits to and from the
  -- floating types.
  /-- A cast of a pointer to its own type (`(int *)p` for an `int *p`; the
  frontend's identity `cast`, `ConvKind.cast` with `fromCast`): the value
  is unchanged (C11 6.5.4p5; 6.3p2: a conversion to a compatible type does
  not change the value). The operand already has the type, so no
  alignment is asked. An indeterminate operand has no rule (undefined, as
  for `pointerToPointer`). The type is the operand's own or a compatible
  one (`tyCompat`, which relates a type to itself, a pointer to an atomic
  or complex type included). -/
  | castPtr {src dst q p} : src = .pointer q → tyCompat src dst = true →
      Conv T P m .cast src dst (.ptr p) m (.ptr p)
  /-- An integer of more than 64 bits (`__int128`, `unsigned __int128`) to a
  floating type (C11 6.3.1.4p2, `wideIntToFlt`): rounded to nearest, never
  undefined (F.3: a value that rounds beyond `float`'s range, from
  `2^128 - 2^103` up, becomes an infinity; one between the largest
  finite `float` and that bound rounds to it). -/
  | wideToFlt {k src dst k₁ fk f v r} : (k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .int k₁ →
      64 < T.intWidth k₁ → dst = .float fk → fltFmt T fk = some f → wideIntToFlt f v = r →
      Conv T P m k src dst (.int v) m r
  /-- A floating value to an integer type of more than 64 bits (C11
  6.3.1.4p1, `fltToInt`, whose range is the type's): undefined when the
  truncated value is out of range, and for a NaN or an infinity (outside
  6.3.1.4p1's finite values; C11 4p2). -/
  | fltToWide {k src dst fk f k₂ v r} : (k = .assign ∨ k = .cast) → src = .float fk → fltFmt T fk = some f →
      dst = .int k₂ → 64 < T.intWidth k₂ → fltToInt T k₂ f v = some r →
      Conv T P m k src dst v m (.int r)

/-- A floating type with values on the target. -/
def IsFlt (T : Target) : CType → Prop
  | .float k => (fltFmt T k).isSome
  | _ => False

/-- A complex type with values on the target. -/
def IsCplx (T : Target) : CType → Prop
  | .complex k => (cplxFmt T k).isSome
  | _ => False

/-- An integer type of at most 64 bits (not `__int128`), the integer
types the floating conversions cover. -/
def IsInt64 (T : Target) : CType → Prop
  | .int k => T.intWidth k ≤ 64
  | _ => False

/-- An integer type of more than 64 bits (`__int128`, `unsigned __int128`). -/
def IsWideInt (T : Target) : CType → Prop
  | .int k => 64 < T.intWidth k
  | _ => False

/-- The conversions to, from and between the complex types that the
slice covers (`Conv.intToCplx`, `fltToCplx`, `cplxToCplx`, `cplxToFlt`,
`cplxToInt`, `wideToCplx`, `cplxToWide`). -/
def CplxConvInSlice (T : Target) (k : ConvKind) (src dst : CType) : Prop :=
  ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ (IsInt64 T src ∨ IsWideInt T src ∨ IsFlt T src ∨ IsCplx T src) ∧
    IsCplx T dst) ∨
  ((k = .assign ∨ k = .cast) ∧ IsCplx T src ∧ (IsFlt T dst ∨ (IsInt64 T dst ∧ dst ≠ .int .bool) ∨ IsWideInt T dst))

/-- A cast to the operand's own type that is no arithmetic conversion: of
a pointer (`Conv.castPtr`), or of a structure or union (`Red.castAgg`). -/
def CastSame (src dst : CType) : Prop :=
  (∃ q, src = .pointer q ∧ tyCompat src dst = true) ∨
    ∃ c, src = .composite c ∧ dst = .composite c

/-- The conversions the slice covers: every conversion in this domain
either has a result (`Conv`) or is undefined. -/
def ConvInSlice (T : Target) (k : ConvKind) (src dst : CType) : Prop :=
  match k with
  | .intPromotion | .usualArith | .defaultArgPromotion | .assign | .cast =>
      ((∃ k₁, src = .int k₁) ∧ ∃ k₂, dst = .int k₂) ∨
      ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ IsInt64 T src ∧ IsFlt T dst) ∨
      ((k = .assign ∨ k = .cast) ∧ IsFlt T src ∧ IsInt64 T dst ∧ dst ≠ .int .bool) ∨
      ((k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) ∧ IsFlt T src ∧ IsFlt T dst) ∨
      ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ IsWideInt T src ∧ IsFlt T dst) ∨
      ((k = .assign ∨ k = .cast) ∧ IsFlt T src ∧ IsWideInt T dst) ∨
      (k = .cast ∧ CastSame src dst) ∨
      CplxConvInSlice T k src dst
  -- C23 6.3.1.2, 6.3.2.4: `nullptr_t` converts to `_Bool` (false) and a
  -- null pointer constant to `nullptr_t` (`nullptr`); a missing value
  -- (`.void`) has no conversion, so using it is undefined (6.9.1p12).
  | .toBool => IsScalar T src ∨ src = .nullptr
  | .nullToPointer => (∃ q, dst = .pointer q) ∨ dst = .nullptr
  | .pointerToInt => (∃ q, src = .pointer q) ∧ ∃ k, dst = .int k
  | .intToPointer => (∃ k, src = .int k) ∧ ∃ q, dst = .pointer q
  | .pointerToPointer => (∃ q, src = .pointer q) ∧ ∃ q, dst = .pointer q
  | .toVoid => True
  | _ => False

/-! ### ABI-level values -/

/-- A value crossing the boundary with the environment, at the ABI level:
the `w` bits of an integer or pointer argument or result (an `int` is 32
bits, a pointer 64 bits as its address), or the `w` bits of a value of
class SSE (psABI §3.2.3). -/
inductive AbiVal where
  | mk (w : Nat) (v : BitVec w)
  /-- **The floats slice, the ABI (PR 2).** A value of class SSE: the
  bit pattern of a `float` (`w = 32`) or a `double` (`w = 64`), of class
  SSE (psABI §3.2.3), wherever the psABI places it. The event records
  the class, so an `int` and a `float` of one width, which the psABI
  places by different rules, are different values. The class comes from
  the source's types, and the relation reads each value where a value of
  its class goes; a machine label has no class, so it may match events of
  either class when its registers hold both values.
  `ToAbi` and `OfAbi` convert a `float` or `double` to and from one; the
  boundary relation finds it where the shared classifier places a value
  of its class (`Target.Abi.ArgsAt`, `Target.Abi.RetAt`). -/
  | sse (w : Nat) (v : BitVec w)
  /-- A structure or union argument or result: its bytes, in memory
  order (the object representation, C11 6.2.6.1p4). Where the System V
  ABI puts them (registers, the stack, the hidden result pointer) is the
  target's business (docs/TARGET-SEMANTICS.md); the class of each
  eightbyte follows from the type, which both sides agree on. -/
  | agg (bytes : List (BitVec 8))
  /-- **An argument the environment did not pass** (decision 50,
  docs/design/ABI-MATCH.md, section 4): the environment called one of
  our functions with a stack slot that is not readable (unmapped, or
  reaching into our suspended caller's frame) where a value of class
  INTEGER (`sse` false) or SSE (`sse` true) of `w` bits belongs. It
  carries the class and the width, so its shape (`AbiVal.shape`) is that
  of the parameter, and the call's argument list still has the callee's
  layout. No conversion to an ABI value produces one (`ToAbi`,
  `VolAbi`), so the units never pass, return or access one; only the
  environment's call in carries one, as an argument, and that call's
  label is then a violation's (`Step.envBad`). No conversion from one
  reads it (`OfAbi`), so a call in that passes one is the environment's
  violation (`EnvViolation`), never undefined behaviour. -/
  | unread (sse : Bool) (w : Nat)
  deriving DecidableEq, Repr

/-- An argument the environment did not pass (`AbiVal.unread`). Only a
call in's arguments may be one: the environment's other values (a
return's result, an `asm` block's outputs) come in registers, which are
always readable, so a response carrying one is impossible (`RetShape`,
`AsmViolation`). -/
def AbiVal.isUnread : AbiVal → Bool
  | .unread .. => true
  | _ => false

/-- The width in bits of the ABI value of an integer or pointer type
(class INTEGER, `AbiVal.mk`). -/
def abiWidth (T : Target) (t : CType) : Option Nat :=
  match t with
  | .int _ | .pointer _ => (scalarSize T t).map (8 * ·)
  -- Floating values cross the boundary in SSE registers (`AbiVal.sse`,
  -- `fltFmt`): none.
  | _ => none

/-! #### Structures and unions at the boundary (milestone 4, the ABI step) -/

/-- The bytes of a structure or union value as the environment receives
them: each byte's integer value (`Mem.intByte`, once its fragments are
exposed), or, for an indeterminate byte, any byte. -/
inductive AbiBytes (m : Mem) : List AByte → List (BitVec 8) → Prop
  | nil : AbiBytes m [] []
  | cons {b bs v vs} : (m.intByte b = some v ∨ m.intByte b = none) → AbiBytes m bs vs →
      AbiBytes m (b :: bs) (v :: vs)

/-- The size of an object type for the padding rules: its storage in the
target's layout, as the frontend lays out composites, so as `objSize`
with arrays of any dimension and every floating type (a `long double`
member occupies its 16 bytes though no rule reads it). -/
def layoutSize (T : Target) (cs : Array Composite) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (layoutSize T cs t).map (n * ·)
  | .composite c => compSize cs c
  | .float k => some (T.floatLayout k).size
  | .complex k => some (2 * (T.floatLayout k).size)
  | .atomic _ size _ => some size
  | .nullptr => some T.pointer.size
  | t => scalarSize T t

/-- Member `mb` of a structure or union covers byte `o` of it: a named
bit-field the bytes holding its bits (an unnamed one none: its bits are
padding, C17 6.7.2.1p12), another member its bytes (all those from its
offset on if its size is unknown: a flexible array member's bytes within
the structure are padding, `PadAt.fam`; `LaidOut` rules out the other
members of unknown size where padding matters). -/
def memberCovers (T : Target) (cs : Array Composite) (mb : Member) (o : Nat) : Prop :=
  match mb.bitField with
  | some bf => mb.name.isSome = true ∧
      bf.unitOffset + bf.bitPos / 8 ≤ o ∧ o * 8 < bf.unitOffset * 8 + bf.bitPos + bf.width
  | none => mb.offset ≤ o ∧ ∀ s, layoutSize T cs mb.type.ty = some s → o < mb.offset + s

/-- The bytes of a floating format's value representation: the x87
extended format's 80 bits are 10 bytes of the 16 a `long double` takes
on x86-64 (System V ABI, 3.1.2), the others fill their storage. -/
def fmtBytes : FloatFormat → Nat
  | .binary32 => 4
  | .binary64 => 8
  | .x87Extended => 10
  | .binary128 => 16

/-- Byte `o` of an object of type `t` is a padding byte (C11 6.2.6.1p6),
with the unit's table `cs`: in a structure or union, a byte within its
size that no member covers, or that every member covering it covers as
padding (a member of a union may cover another's padding, which is then
no padding of the union); in an array, an element's padding; in a
floating object, a byte past its format's value representation (the six
bytes after an x87 `long double`'s ten, in each part of a complex one). A
bit-field covers the bytes holding its bits (C11 6.7.2.1p11: the rest of
its storage unit holds other bit-fields or padding). -/
inductive PadAt (T : Target) (cs : Array Composite) : CType → Nat → Prop
  | comp {c : CompositeId} {d : Composite} {o : Nat} : cs[c]? = some d → o < d.size →
      (∀ mb ∈ d.members, memberCovers T cs mb o → mb.bitField = none) →
      (∀ mb ∈ d.members, memberCovers T cs mb o → PadAt T cs mb.type.ty (o - mb.offset)) →
      PadAt T cs (.composite c) o
  | elem {q n i sz o} : layoutSize T cs q.ty = some sz → i < n → o < sz → PadAt T cs q.ty o →
      PadAt T cs (.array q (.fixed n)) (i * sz + o)
  | flt {k o} : fmtBytes (T.floatFormat k) ≤ o → o < (T.floatLayout k).size → PadAt T cs (.float k) o
  | cplx {k i o} : i < 2 → fmtBytes (T.floatFormat k) ≤ o → o < (T.floatLayout k).size →
      PadAt T cs (.complex k) (i * (T.floatLayout k).size + o)
  /-- A byte of a structure from a flexible array member's offset on
  (`PadAt.comp` bounds it by the structure's size): a copy ignores the
  member (C11 6.7.2.1p18), so the byte is padding. Elements that lie
  within the structure's size (`struct S { _Alignas(16) int n; void *p[];
  }`, `p[0]` at offset 8 of 16) "might be copied or simply overwritten
  with indeterminate values" (6.7.2.1, EXAMPLE 2); the model takes the
  second, so a pointer element's provenance is not kept (`PadStore`),
  and a compiler that copies the bytes, as GCC does, refines it. -/
  | fam {q o} : PadAt T cs (.array q .incomplete) o

/-- Where the padding bytes of an object of type `t` are is known: every
member of a structure or union (at any depth, bit-fields aside, whose
storage units are their own) has a storage size `layoutSize` gives. Not
so for a member of enumerated type, whose size is the enum table's: the
rules that store a structure or union value (`PadStore`) leave such
types out (outside the domain; the intake refuses enumerated members). A
flexible array member needs no size: the structure is copied without it
(C11 6.7.2.1p18), and the bytes from its offset to the structure's size
are padding (`PadAt.fam`). -/
inductive LaidOut (T : Target) (cs : Array Composite) : CType → Prop
  | comp {c : CompositeId} {d : Composite} : cs[c]? = some d →
      (∀ mb ∈ d.members, mb.bitField = none → (∀ q, mb.type.ty ≠ .array q .incomplete) →
        (layoutSize T cs mb.type.ty).isSome) →
      (∀ mb ∈ d.members, mb.bitField = none → LaidOut T cs mb.type.ty) →
      LaidOut T cs (.composite c)
  | elem {q n} : LaidOut T cs q.ty → LaidOut T cs (.array q (.fixed n))
  | leaf {t} : (∀ c, t ≠ .composite c) → (∀ q n, t ≠ .array q (.fixed n)) → LaidOut T cs t

/-- The bytes `bs'` that storing the structure or union value `bs` of
type `t` writes (C11 6.2.6.1p6: when a value is stored in an object of
structure or union type, the bytes corresponding to padding take
unspecified values): each member byte as it is; a padding byte either
as it is, if it is an integer byte, or as any integer byte, whatever it
was (so a padding byte `0xA5` may become `0`, `toAbi_agg_pad_any`). C17
calls an unspecified value indeterminate too (3.19.2); this semantics
chooses a concrete integer byte for it, which later reads use, so
reading it through a character type is defined whatever happens later
(C17 6.2.6.1p6 leaves the padding unspecified, so the choice is free). -/
def PadStore (T : Target) (cs : Array Composite) (t : CType) (bs bs' : List AByte) : Prop :=
  LaidOut T cs t ∧ bs'.length = bs.length ∧ ∀ i b b', bs[i]? = some b → bs'[i]? = some b' →
    (b' = b ∧ (PadAt T cs t i → ∃ v, b = .int v)) ∨ (PadAt T cs t i ∧ ∃ v, b' = .int v)

/-- The type `q` has a volatile part: it is volatile-qualified, or an
element or member of it at any depth is (`cs` is the unit's table). A
whole access to such a structure or union would access its volatile
members, whose accesses are events (docs/C-SEMANTICS.md, *Volatile
accesses*): the rules for structure and union values leave them out.
The elements counted are those of a fixed-length array: a whole copy
ignores a flexible array member (C11 6.7.2.1p18; its bytes are padding,
`PadAt.fam`), so its volatile elements are not accessed. The members
counted are not unnamed bit-fields, which have no value to access (their
bits are padding, C17 6.7.2.1p12, `memberCovers`), whatever their
qualifiers; an anonymous structure or union member is counted. -/
inductive VolIn (cs : Array Composite) : QualType → Prop
  | here {q} : q.quals.volatile = true → VolIn cs q
  | elem {q e n} : q.ty = .array e (.fixed n) → VolIn cs e → VolIn cs q
  | member {q : QualType} {c i} {mb : Member} : q.ty = .composite c → memberOf cs c i = some mb → VolIn cs mb.type →
      (mb.bitField = none ∨ mb.name.isSome = true) → VolIn cs q

/-- A unit value of type `t` as an ABI value. A pointer becomes its
address, exposing its block (TS 6010: the environment may convert it).
A `float` or `double` becomes its bit pattern, of class SSE (psABI
§3.2.3), unchanged (a NaN keeps its sign and payload; the conversion to
the parameter type, if any, is the caller's, C11 6.5.2.2p7). A `long
double` has none (`noAbiTy`). An indeterminate value has none: passing
one to the environment is undefined (docs/C-SEMANTICS.md,
*Restrictions*). -/
inductive ToAbi (T : Target) (cs : Array Composite) (es : Array EnumInfo) (m : Mem) : CType → Val → Mem → AbiVal → Prop
  | int {k v n} : scalarSize T (.int k) = some n → ToAbi T cs es m (.int k) (.int v) m (.mk (8 * n) (BitVec.ofInt (8 * n) v))
  | ptr {q p m' a} : m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a → ToAbi T cs es m (.pointer q) (.ptr p) m' (.mk 64 a)
  -- The floats slice, the C side of the ABI: SSE values.
  | f32 {k b} : abiFmt T k = some .f32 → ToAbi T cs es m (.float k) (.f32 b) m (.sse 32 b)
  | f64 {k b} : abiFmt T k = some .f64 → ToAbi T cs es m (.float k) (.f64 b) m (.sse 64 b)
  /-- A structure or union: as many bytes as its size in the unit's
  table `cs` (as `OfAbi.agg` reads them), its bytes (`AbiBytes`), after exposing the
  block of every live pointer fragment among them, as the environment
  may use the pointers it receives (TS 6010). The bytes are those of the
  parameter or result object the value initialises, so its padding bytes
  take unspecified values (`PadStore`, C11 6.2.6.1p6, 6.5.2.2p4): a
  padding byte written through a character type need not reach the
  environment. An indeterminate byte (an uninitialised member) is any
  byte: passing the value is defined (6.2.6.1p6), and what the
  environment sees there is unspecified. The fragment of a pointer to a
  dead object, in a member byte, is the byte of the pointer's address
  (`ExposeFrags.fragDead` reveals the block if needed, `Mem.intByte`,
  #555). Where C17 keeps the byte's value, that is the value it keeps: a
  byte copied from a pointer while its pointee lived, outside any pointer
  subobject, or a byte of a pointer subobject that in C17 still
  represents a live pointer (one of its bytes overwritten by an equal
  byte of another pointer; 6.2.6.1p4, 7.24.2.1p2, 6.5.2.2p4). Where the
  pointer the subobject represents is itself to the dead object, so that
  its value is indeterminate (6.2.4p2), it is one of the bytes C17
  allows. -/
  | agg {c bs bs' m' vs} : objSize T cs (.composite c) = some vs.length →
      PadStore T cs (.composite c) bs bs' → Mem.ExposeFrags m bs' m' → AbiBytes m' bs' vs →
      ToAbi T cs es m (.composite c) (.agg bs) m' (.agg vs)
  -- Enumerated types at the boundary (enum-abi): as the compatible integer type.
  /-- A value of the enumerated type of entry `e` of the unit's enum
  table `es`: as a value of its compatible integer type (C17 6.7.2.2p4),
  the one the frontend chose (`EnumInfo.compatible`, as GCC chooses it:
  `unsigned int` if no constant is negative, else `int`, or the first
  wider type that holds the constants; the smallest character or `short`
  type that holds them under GCC's `packed`, else as without it; a C23
  fixed underlying type as written). An
  enumerated type has the size, alignment and representation of that
  type, and psABI §3.2.3 classifies it as it (INTEGER), so the ABI value
  is that type's. The entry must be complete: an incomplete one (a GNU
  forward declaration, `enum P;`) records only a placeholder compatible
  type, and a value of an incomplete type has no ABI value. -/
  | enum {e info v m' a} : es[e]? = some info → info.complete = true → ToAbi T cs es m (.int info.compatible) v m' a →
      ToAbi T cs es m (.enum e) v m' a

/-- The value of a volatile access's event (`Event.vol`) as an ABI value:
an integer as `ToAbi` has it; a floating value as its bit pattern; a pointer as its address, revealed but not
exposed (`Mem.RevealPtr`). The event puts the address in the trace, but
the access converts no pointer to an integer, and only such a
conversion exposes (TS 6010, PNVI-ae-udi): a pointer stored to or loaded
from a volatile object does not let the environment use its object
(docs/C-SEMANTICS.md, *Volatile accesses*). An indeterminate value, or a
pointer to a dead object, has none (an explicit restriction, as for
`ToAbi`). -/
inductive VolAbi (T : Target) (m : Mem) : CType → Val → Mem → AbiVal → Prop
  | int {k v n} : scalarSize T (.int k) = some n → VolAbi T m (.int k) (.int v) m (.mk (8 * n) (BitVec.ofInt (8 * n) v))
  | ptr {q p m' a} : m.LivePtr (m.norm p) → m.RevealPtr (m.norm p) m' → m'.ptrAddr (m.norm p) = some a →
      VolAbi T m (.pointer q) (.ptr p) m' (.mk 64 (BitVec.ofNat 64 a))
  /-- A floating value as its bit pattern (the access's full width; the
  call ABI of floating values is not involved). -/
  | f32 {k b} : fltFmt T k = some .f32 → VolAbi T m (.float k) (.f32 b) m (.mk 32 b)
  | f64 {k b} : fltFmt T k = some .f64 → VolAbi T m (.float k) (.f64 b) m (.mk 64 b)

/-- Convert a list of values (with their types). -/
inductive ToAbiList (T : Target) (cs : Array Composite) (es : Array EnumInfo) : Mem → List (CType × Val) → Mem → List AbiVal → Prop
  | nil {m} : ToAbiList T cs es m [] m []
  | cons {m m₁ m' t v vs a as} : ToAbi T cs es m t v m₁ a → ToAbiList T cs es m₁ vs m' as →
      ToAbiList T cs es m ((t, v) :: vs) m' (a :: as)

/-- An ABI value from the environment as a unit value of type `t`. The
width must be the type's; an integer is read with the type's signedness;
a `_Bool` must be 0 or 1 (otherwise the environment broke the ABI); a
pointer to an object type gets its provenance as by an integer-to-pointer
conversion: the environment passes addresses, and only exposed objects
are found (`Mem.IntToPtr`); a pointer to a function type designates the
function exposed at that address, or, with none there, is that address
with empty provenance, the null pointer among them (`Mem.IntToFunPtr`),
so a pointer to a function passed to the environment and given back
designates that function again, while it is the function exposed at
that address.
A bit-field width type (`IntKind.bits`) is no parameter or result type,
so none is read from the ABI. A `float` or `double` is read from an SSE
value of its width, any bit pattern, unchanged, a signalling NaN
included (the dialect's choice, docs/PROFILE.md, *NaN results*: Annex F
leaves signalling NaNs undefined, F.2.1); an INTEGER value is none, nor is an SSE one an
integer or a pointer. -/
inductive OfAbi (T : Target) (cs : Array Composite) (es : Array EnumInfo) (m : Mem) : CType → AbiVal → Mem → Val → Prop
  | int {k n} {v : BitVec (8 * n)} : k ≠ .bool → k.isBits = false → scalarSize T (.int k) = some n →
      OfAbi T cs es m (.int k) (.mk (8 * n) v) m (.int (if T.isSigned k then v.toInt else v.toNat))
  | bool {v : BitVec 8} : v.toNat ≤ 1 → OfAbi T cs es m (.int .bool) (.mk 8 v) m (.int v.toNat)
  | ptr {q a p} : (∀ f, q.ty ≠ .function f) → m.IntToPtr a p → OfAbi T cs es m (.pointer q) (.mk 64 a) m.bumpAmb (.ptr p)
  | funPtr {q f a p} : q.ty = .function f → m.IntToFunPtr a p → OfAbi T cs es m (.pointer q) (.mk 64 a) m (.ptr p)
  -- The floats slice, the C side of the ABI: SSE values.
  | f32 {k} {b : BitVec 32} : abiFmt T k = some .f32 → OfAbi T cs es m (.float k) (.sse 32 b) m (.f32 b)
  | f64 {k} {b : BitVec 64} : abiFmt T k = some .f64 → OfAbi T cs es m (.float k) (.sse 64 b) m (.f64 b)
  /-- A structure or union of the unit's table `cs`: as many bytes as its
  size, each an integer byte (a pointer member read later gets its
  provenance as from an integer: `Mem.Decode.ptrInts` for a pointer to
  an object type or to `void`, as `ptr` has it, and `Mem.Decode.fnInts` for one to a
  function type, as `funPtr` has it).
  The bytes of a `_Bool` member are not checked: a structure holding a
  `_Bool` member's non-value representation (written through a character
  type) is no trap representation (6.2.6.1p6), and reading the member is
  what is undefined (`Mem.Decode`). -/
  | agg {c vs} : objSize T cs (.composite c) = some vs.length →
      OfAbi T cs es m (.composite c) (.agg vs) m (.agg (vs.map .int))
  -- Enumerated types at the boundary (enum-abi): as the compatible integer type.
  /-- A result or parameter of the enumerated type of entry `e` of the
  unit's enum table `es`: read as a value of its compatible integer type
  (C17 6.7.2.2p4, `EnumInfo.compatible`, as `ToAbi.enum`), of that
  type's width and signedness. Any value of that type is one of the
  enumerated type, not only an enumeration constant's: the model takes
  GCC's representation, in which the enumerated type has the compatible
  type's values (6.7.2.2p4 asks only that it represent the constants;
  GCC neither narrows nor checks a value), so a value the constants do
  not name is no violation. The entry must be complete, as for
  `ToAbi.enum`. -/
  | enum {e info a m' v} : es[e]? = some info → info.complete = true → OfAbi T cs es m (.int info.compatible) a m' v →
      OfAbi T cs es m (.enum e) a m' v

inductive OfAbiList (T : Target) (cs : Array Composite) (es : Array EnumInfo) : Mem → List CType → List AbiVal → Mem → List Val → Prop
  | nil {m} : OfAbiList T cs es m [] [] m []
  | cons {m m₁ m' t ts a as v vs} : OfAbi T cs es m t a m₁ v → OfAbiList T cs es m₁ ts as m' vs →
      OfAbiList T cs es m (t :: ts) (a :: as) m' (v :: vs)

/-! ### Arguments of calls (C11 6.5.2.2p6) -/

/-- The unsigned type corresponding to a promoted signed one. -/
def corrUnsigned : IntKind → Option IntKind
  | .int => some .uint
  | .long => some .ulong
  | .llong => some .ullong
  | _ => none

/-- A pointer to a (qualified or unqualified) character type or `void`. -/
def charOrVoidPtr : CType → Bool
  | .pointer (.mk .void _ _) | .pointer (.mk (.int .char) _ _) | .pointer (.mk (.int .schar) _ _)
  | .pointer (.mk (.int .uchar) _ _) => true
  | _ => false

/-- The exceptions of C11 6.5.2.2p6 for a call without a prototype to a
K&R definition: a promoted signed integer type and the corresponding
unsigned one, the value representable in both; or two pointers to
character types or `void`. -/
def ArgExc (T : Target) (a p : CType) (v : Val) : Prop :=
  (∃ k k' x, ((a = .int k ∧ p = .int k') ∨ (a = .int k' ∧ p = .int k)) ∧ corrUnsigned k = some k' ∧
    v = .int x ∧ InRange T k x ∧ InRange T k' x) ∨
  (charOrVoidPtr a = true ∧ charOrVoidPtr p = true)

/-- The arguments of a call, of types `as` (as the call converted or
promoted them) and values `vs`, against the parameter types `ps` of the
function called (C11 6.5.2.2p6): as many of them, each of a compatible
type (`compat`, the caller's unit's type against the callee's,
`Linked.CompatTy`), or (`exc`, a call without a prototype to a K&R definition) one of
the exceptions `ArgExc`. With `variadic`, arguments beyond the
parameters are allowed. -/
inductive ArgsOK (T : Target) (compat : CType → CType → Prop) (exc variadic : Bool) :
    List CType → List CType → List Val → Prop
  | nil : ArgsOK T compat exc variadic [] [] []
  | extra {as vs} : variadic = true → ArgsOK T compat exc variadic as [] vs
  | cons {a as p ps v vs} : (compat a p ∨ (exc = true ∧ ArgExc T a p v)) →
      ArgsOK T compat exc variadic as ps vs → ArgsOK T compat exc variadic (a :: as) (p :: ps) (v :: vs)

end VerifiedCC.C
