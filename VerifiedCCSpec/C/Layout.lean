/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program

/-!
# Layout of object types

The sizes, alignments and padding of the object types: the scalar
layouts of the frontend's `Target` record, the size and alignment an
atomic type records (`CType.atomic`) and the composite layouts of the
unit's composite table are read, never recomputed here
(lean-c-frontend `docs/INTERFACE.md`); array extents, the storage of a
complex type for padding (two parts of its real type, C17 6.2.5p13) and
padding bytes are derived from them. They sit below
the memory model (`VerifiedCCSpec/C/Mem.lean` imports this module), so
that the per-byte attributes of a typed block can be stated there
(docs/design/C17-PROFILE.md, section 4.1). The definitions were moved
here unchanged from `Value.lean`, `Float.lean`, `Complex.lean` and
`Mem.lean`.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Floating formats -/

/-- The floating formats of the dialect: IEEE 754 binary32 (`float`) and
binary64 (`double`) (C11 F.2; `VerifiedCCSpec/C/Float.lean`). -/
inductive FFmt where
  | f32
  | f64
  deriving DecidableEq, Repr

/-- The size in bytes of a value of the format. -/
def FFmt.bytes : FFmt → Nat
  | .f32 => 4
  | .f64 => 8

/-- The format of the floating type `k` on the target: `none` for a
format the dialect has no values of (`long double`'s on the default
target, x87 extended, or binary128 on AArch64). -/
def fltFmt (T : Target) (k : FloatKind) : Option FFmt :=
  match T.floatFormat k with
  | .binary32 => some .f32
  | .binary64 => some .f64
  | _ => none

/-- The format of the complex type `complex fk`'s parts on the target
(`none` for `long double _Complex`, which has no values, on every
target: also where `long double` has the format of a `double`,
`x86_64_linux_ldbl64`, as `abiFmt` excludes `long double`). -/
def cplxFmt (T : Target) : FloatKind → Option FFmt
  | .longDouble => none
  | fk => fltFmt T fk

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

/-! ### Enumerated types -/

/-- The compatible integer type of entry `e` of the enum table `es` (C17
6.7.2.2p4; `EnumInfo.compatible`, GCC's choice, or a C23 fixed
underlying type), if the entry is complete. An incomplete one (a GNU
forward declaration `enum e;` never completed, which ISO C rules out,
6.7.2.3p3) has none: its compatible type is not yet known. -/
def enumKind (es : Array EnumInfo) (e : EnumId) : Option IntKind :=
  match es[e]? with
  | some i => if i.complete then some i.compatible else none
  | none => none

/-- The integer kind of an integer type, or of a complete enumerated type
of the table `es` its compatible integer type (`enumKind`); none for any
other type. -/
def intKindIn (es : Array EnumInfo) : CType → Option IntKind
  | .int k => some k
  | .enum e => enumKind es e
  | _ => none

/-- The size in bytes of a scalar type of the slice. -/
def scalarSize (T : Target) (es : Array EnumInfo) : CType → Option Nat
  | .int k => some (T.intLayout k).size
  | .pointer _ => some T.pointer.size
  | .float k => (fltFmt T k).map fun _ => (T.floatLayout k).size
  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).size
  -- C23 `nullptr_t`: the size of a pointer to a character type (C23 7.21.2).
  | .nullptr => some T.pointer.size
  -- Atomics: the atomic version of an integer or pointer type, of the
  -- frontend's size, which is its base's (docs/C-SEMANTICS.md, *Atomics*).
  | .atomic b sz _ => if atomicScalarOk T b sz then some sz else none
  -- A complete enumerated type: its compatible integer type's (C17
  -- 6.7.2.2p4: the enumerated type is compatible with it, so it has its
  -- size; `enumKind`). An incomplete one has none.
  | .enum e => (enumKind es e).map fun k => (T.intLayout k).size
  | _ => none

/-- The alignment in bytes of a scalar type of the slice. -/
def scalarAlign (T : Target) (es : Array EnumInfo) : CType → Option Nat
  | .int k => some (T.intLayout k).align
  | .pointer _ => some T.pointer.align
  | .float k => (fltFmt T k).map fun _ => (T.floatLayout k).align
  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).align
  -- C23 `nullptr_t`: the alignment of a pointer to a character type (C23 7.21.2).
  | .nullptr => some T.pointer.align
  -- Atomics: the frontend's alignment of the atomic type (`Target.atomicAlign`).
  | .atomic b sz al => if atomicScalarOk T b sz then some al else none
  -- A complete enumerated type: its compatible integer type's (`enumKind`).
  | .enum e => (enumKind es e).map fun k => (T.intLayout k).align
  | _ => none

/-- The size in bytes of a scalar whose layout `scalarSize` gives (a
structure, say, has none), or of a one-dimensional
array of a fixed number of them (C11 6.2.5p20: `n` contiguous
elements); `none` otherwise, also for an array of arrays (`int [2][3]`,
an object type of the slice since aggregates PR C), which `objSize`
sizes at any depth where its element's layout is known. -/
def sizeOf (T : Target) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (scalarSize T es t).map (n * ·)
  | t => scalarSize T es t

/-- The alignment of a scalar whose layout `scalarAlign` gives (a
structure, say, has none), or of a one-dimensional array of them (an array's is
its element type's); `none` otherwise, also for an array of arrays, which
`objAlign` aligns at any depth where its element's layout is known. -/
def alignOf (T : Target) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => scalarAlign T es t
  | t => scalarAlign T es t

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
def objSize (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (objSize T cs es t).map (n * ·)
  | .composite c => compSize cs c
  | t => scalarSize T es t

/-- The alignment of an object type, with the unit's composite table: an
array's is its element type's, to any depth (C11 6.2.5p20, 6.7.6.2p3;
System V AMD64 ABI §3.1.2: "an array uses the same alignment as its
elements"). -/
def objAlign (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) (.fixed _) => objAlign T cs es t
  | .composite c => compAlign cs c
  | t => scalarAlign T es t

/-! ### Padding -/

/-- The size of an object type for the padding rules: its storage in the
target's layout, as the frontend lays out composites, so as `objSize`
with arrays of any dimension and every floating type (a `long double`
member occupies its 16 bytes though no rule reads it). -/
def layoutSize (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (layoutSize T cs es t).map (n * ·)
  | .composite c => compSize cs c
  | .float k => some (T.floatLayout k).size
  | .complex k => some (2 * (T.floatLayout k).size)
  | .atomic _ size _ => some size
  | .nullptr => some T.pointer.size
  | t => scalarSize T es t

/-- Member `mb` of a structure or union covers byte `o` of it: a named
bit-field the bytes holding its bits (an unnamed one none: its bits are
padding, C17 6.7.2.1p12), another member its bytes (all those from its
offset on if its size is unknown: a flexible array member's bytes within
the structure are padding, `PadAt.fam`; `LaidOut` rules out the other
members of unknown size where padding matters). -/
def memberCovers (T : Target) (cs : Array Composite) (es : Array EnumInfo) (mb : Member) (o : Nat) : Prop :=
  match mb.bitField with
  | some bf => mb.name.isSome = true ∧
      bf.unitOffset + bf.bitPos / 8 ≤ o ∧ o * 8 < bf.unitOffset * 8 + bf.bitPos + bf.width
  | none => mb.offset ≤ o ∧ ∀ s, layoutSize T cs es mb.type.ty = some s → o < mb.offset + s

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
inductive PadAt (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Nat → Prop
  | comp {c : CompositeId} {d : Composite} {o : Nat} : cs[c]? = some d → o < d.size →
      (∀ mb ∈ d.members, memberCovers T cs es mb o → mb.bitField = none) →
      (∀ mb ∈ d.members, memberCovers T cs es mb o → PadAt T cs es mb.type.ty (o - mb.offset)) →
      PadAt T cs es (.composite c) o
  | elem {q n i sz o} : layoutSize T cs es q.ty = some sz → i < n → o < sz → PadAt T cs es q.ty o →
      PadAt T cs es (.array q (.fixed n)) (i * sz + o)
  | flt {k o} : fmtBytes (T.floatFormat k) ≤ o → o < (T.floatLayout k).size → PadAt T cs es (.float k) o
  | cplx {k i o} : i < 2 → fmtBytes (T.floatFormat k) ≤ o → o < (T.floatLayout k).size →
      PadAt T cs es (.complex k) (i * (T.floatLayout k).size + o)
  /-- A byte of a structure from a flexible array member's offset on
  (`PadAt.comp` bounds it by the structure's size): a copy ignores the
  member (C11 6.7.2.1p18), so the byte is padding. Elements that lie
  within the structure's size (`struct S { _Alignas(16) int n; void *p[];
  }`, `p[0]` at offset 8 of 16) "might be copied or simply overwritten
  with indeterminate values" (6.7.2.1, EXAMPLE 2); the model takes the
  second, so a pointer element's provenance is not kept (`PadStore`),
  and a compiler that copies the bytes, as GCC does, refines it. -/
  | fam {q o} : PadAt T cs es (.array q .incomplete) o

/-- Where the padding bytes of an object of type `t` are is known: every
member of a structure or union (at any depth, bit-fields aside, whose
storage units are their own) has a storage size `layoutSize` gives. Not
so for a member of enumerated type, whose size is the enum table's: the
rules that store a structure or union value (`PadStore`) leave such
types out (outside the domain; the intake refuses enumerated members). A
flexible array member needs no size: the structure is copied without it
(C11 6.7.2.1p18), and the bytes from its offset to the structure's size
are padding (`PadAt.fam`). -/
inductive LaidOut (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Prop
  | comp {c : CompositeId} {d : Composite} : cs[c]? = some d →
      (∀ mb ∈ d.members, mb.bitField = none → (∀ q, mb.type.ty ≠ .array q .incomplete) →
        (layoutSize T cs es mb.type.ty).isSome) →
      (∀ mb ∈ d.members, mb.bitField = none → LaidOut T cs es mb.type.ty) →
      LaidOut T cs es (.composite c)
  | elem {q n} : LaidOut T cs es q.ty → LaidOut T cs es (.array q (.fixed n))
  | leaf {t} : (∀ c, t ≠ .composite c) → (∀ q n, t ≠ .array q (.fixed n)) → LaidOut T cs es t

/-! ### Typed blocks: the declared type and its subobjects

The declared type of an object (C17 6.5p6) and where its subobjects are,
with the qualifiers each inherits (docs/design/C17-PROFILE.md, sections
4.2 and 4.3). A block records its declared type (`Block.ty`,
`VerifiedCCSpec/C/Mem.lean`); the per-bit attributes below are functions
of it and of the block's size. -/

/-- The declared type of an object (C17 6.5p6), with the tables that
interpret it: the unit's composite and enum tables, and the unit they
are from (two same-tag, same-layout entries of one unit are told apart
from matching entries of two units by `unit`). Carrying the tables makes
every attribute a function of the block alone. -/
structure ObjType where
  target : Target
  unit : Nat
  comps : Array Composite
  enums : Array EnumInfo
  type : QualType

/-- What a block says about its declared type: `declared O` for an
object with one; `untyped` for storage with no declared type, where
6.5p6's rules apply (allocated storage, `alloca`, the argument strings),
and for a function's block; `unknown` for storage whose declaration
status or declared type is not available (the environment's private
static storage and its announcements). -/
inductive DeclTy where
  | declared (O : ObjType)
  | untyped
  | unknown

/-- An object of type `t` is `const`: its type is `const`-qualified, or,
for an array, its element type is, to any depth (C17 6.7.3p9: qualifiers
in the specification of an array type qualify the element type, not the
array type, so those of `const int a[2][3]` are on `int`, and the
frontend keeps them there; an array object of such a type is still not
modifiable, 6.3.2.1p1). -/
def constObj : QualType → Bool
  | .mk (.array q' _) q _ => q.const || constObj q'
  | .mk _ q _ => q.const

/-- The size in bytes of an object type, as `layoutSize` gives it (an
enumerated type through the enum table `es`, as `objSize` sizes it), to
any depth of arrays, and of a complex type, the target's complex layout, as
`scalarSize` and the frontend's `sizeof` give it (`layoutSize`'s twice the
real type's size is the padding rules' view), and of an atomic type, the
frontend's recorded size once its base has a size (an atomic type whose
base is never completed records size 0 and is incomplete, as its base
is: C17 6.2.5p1, p22, 6.7.2.4; lean-c-frontend `docs/AST.md`, *Atomic
types*, gives it its base's size once the base is completed). -/
def typedSize (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (typedSize T cs es t).map (n * ·)
  | .complex k => some (T.complexLayout k).size
  | .atomic b sz _ => (typedSize T cs es b).map fun _ => sz
  | t => layoutSize T cs es t

/-- The size of the object type `t` in the tables of `O`. -/
def ObjType.size (O : ObjType) (t : CType) : Option Nat := typedSize O.target O.comps O.enums t

/-! ### Flexible-like trailing arrays

Which trailing arrays of a root view are treated as flexible
(docs/design/SUBOBJECT-PTR.md, section 3.8, *Trailing arrays and
`Profile.flexArrays`*): `Sub` and `Leaf` take the set of such array
paths as an explicit argument, so that `Sub.trailElem` gives the
elements of one beyond its declared length up to its flexible endpoint
(`flexEndAt`). The legacy queries pass `FlexPolicy.empty`, under which
`Sub` and `Leaf` have exactly the witnesses they had before the
argument was added. -/

/-- A set of array paths of a root view to treat as flexible-like
(SUBOBJECT-PTR section 3.8): `flex p` for an array at path `p`. -/
structure FlexPolicy where
  flex : List SubobjectStep → Bool

/-- The empty policy: no array is flexible-like. Every legacy query
passes it (SUBOBJECT-PTR section 3.8). -/
def FlexPolicy.empty : FlexPolicy := ⟨fun _ => false⟩

/-- A trailing array member of length `len` is flexible-like at the
trailing-array level `lvl`, GCC's `-fstrict-flex-arrays` (SUBOBJECT-PTR
section 3.8, ruling Q3): level 0 every one, level 1 those declared
`[]`, `[0]` or `[1]`, level 2 `[]` or `[0]`, level 3 only `[]`. -/
def flexLenAt (lvl : Fin 4) : ArrayLen → Bool
  | .incomplete => true
  | .fixed n => lvl.val = 0 || (lvl.val = 1 && n ≤ 1) || (lvl.val = 2 && n = 0)
  | _ => lvl.val = 0

/-- One step of a designation path in the tables of `O`, from a
subobject at offset `o` of type `t` to the member or element the step
names, with its offset and type; no bound on an element's index is
checked here. A bit-field has no such step (it has no address, C17
6.5.3.2p1, so no `Sub` path). -/
def stepAt? (O : ObjType) : Nat × QualType → SubobjectStep → Option (Nat × QualType)
  | (o, .mk (.composite c) _ _), .member c' i =>
      if c = c' then
        match memberOf O.comps c i with
        | some mb => if mb.bitField = none then some (o + mb.offset, mb.type) else none
        | none => none
      else none
  | (o, .mk (.array e _) _ _), .element i => (O.size e.ty).map fun sz => (o + i * sz, e)
  | _, _ => none

/-- The flexible endpoint of the array at path `p` of an object of type
`O.type` and `n` bytes (SUBOBJECT-PTR sections 3 and 3.8, `Des.flexEnd`):
the end of the innermost union on `p` that contains the array, clipped
to `n`, and `n` when there is none. The endpoint is the model's choice
(ruling R2.4, SUBOBJECT-PTR section 3.8); C17 6.7.2.1p18 specifies only
an ISO flexible member's replacement array. -/
def flexEndAt (O : ObjType) (n : Nat) (p : List SubobjectStep) : Nat :=
  go (0, O.type) n p
where
  /-- Walk `p` from the subobject `st`, `e` the end found so far. -/
  go (st : Nat × QualType) (e : Nat) : List SubobjectStep → Nat
    | [] => e
    | s :: rest =>
      let e' := match st.2 with
        | .mk (.composite c) _ _ =>
            match O.comps[c]? with
            | some d => if d.isUnion then min n (st.1 + d.size) else e
            | none => e
        | _ => e
      match stepAt? O st s with
      | some st' => go st' e' rest
      | none => e

/-- The policy of a root view of type `O.type` at the trailing-array
level `lvl` (SUBOBJECT-PTR section 3.8): an array member is
flexible-like when its length is (`flexLenAt`) and it is trailing: the
last member of its structure, and every step of its path above it is to
the last member of a structure or to a member of a union, with no
`.element` step. -/
def FlexPolicy.ofLevel (lvl : Fin 4) (O : ObjType) : FlexPolicy :=
  ⟨fun p => go O.type p⟩
where
  /-- Whether the path `p` from a subobject of type `t` is trailing and
  ends at a flexible-like array. -/
  go (t : QualType) : List SubobjectStep → Bool
    | [] => false
    | [.member c i] =>
        match t, O.comps[c]? with
        | .mk (.composite c') _ _, some d =>
            c' == c && !d.isUnion && i + 1 == d.members.size &&
              match d.members[i]? with
              | some mb => mb.bitField.isNone &&
                  match mb.type with
                  | .mk (.array _ len) _ _ => flexLenAt lvl len
                  | _ => false
              | none => false
        | _, _ => false
    | .member c i :: rest =>
        match t, O.comps[c]? with
        | .mk (.composite c') _ _, some d =>
            c' == c && (d.isUnion || i + 1 == d.members.size) &&
              match d.members[i]? with
              | some mb => mb.bitField.isNone && go mb.type rest
              | none => false
        | _, _ => false
    | .element _ :: _ => false

/-- `Sub fx O n path o t q`: an object of type `O.type` and `n` bytes has,
at the designation `path` (the frontend's members and indices, outermost
first), a subobject of type `t` at offset `o`, whose qualifiers with
those of every structure, union and array enclosing it are `q` (C17
6.5.2.3p3: a member of a qualified structure or union has the qualified
type; 6.7.3p9: qualifying an array type qualifies its elements). The
subobjects are the object itself and every member and element of a
structure, union or array subobject, recursively (C17 6.2.5p20; each
union member an alternative, 6.7.2.1p16), so an intermediate aggregate
(`a[1]` of type `struct Inner` in `struct Outer { struct Inner a[2];
}`) is one. A bit-field is no subobject here (its bits are leaves,
`Leaf.bitField`). The elements of an array of unknown size (a flexible
array member: no object has an incomplete array type, `DeclTypeOK`) are those
that fit in the `n` bytes (`famElem`), and for an array deeper in the object (`famElemIn`, a
flexible array member of a structure that is a union's member) those
that also fit in that structure's own size: for a flexible array member this is more
defined than 6.7.2.1p18, whose replacement array may not make the
structure larger than the object (with `struct { long n; char a[]; }` in
9 bytes, `a[0]` is a stored, accessible element here; there it may only
have its address formed), as GCC's layout of the member gives it. A
structure with a flexible array member that is itself a member of a
union (6.7.2.1p3 allows it) has no `famElemIn` elements past its own
size (a model choice: docs/design/C17-PROFILE.md, section 4.3); those
within its size are elements (6.7.2.1p18's replacement array fits
there), and a byte of one can also be in a union representation leaf
(`Leaf.unionRepr`, of a shorter alternative). Under a policy that lists
the member's path, `trailElem` gives it elements up to the union's end,
extending that overlap past the structure's size. Choosing between the
leaves by the access's designation is a later part (SUBOBJECT-PTR
section 5.2).
An atomic structure or union is a subobject whose members are not
(6.5.2.3p5). The policy `fx` lists the array paths treated as
flexible-like (`Sub.trailElem`, docs/design/SUBOBJECT-PTR.md, section
3.8); under `FlexPolicy.empty` there are no such paths. -/
inductive Sub (fx : FlexPolicy) (O : ObjType) (n : Nat) : List SubobjectStep → Nat → QualType → Quals → Prop
  | self : Sub fx O n [] 0 O.type O.type.quals
  | member {p o c qc w q d i mb} : Sub fx O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.members[i]? = some mb → mb.bitField = none →
      Sub fx O n (p ++ [.member c i]) (o + mb.offset) mb.type (mb.type.quals.union q)
  /-- A declared element; of an array the policy lists, of positive
  size, only one within its flexible endpoint, as `trailElem`. -/
  | elem {p o e k qa w q i sz} : Sub fx O n p o (.mk (.array e (.fixed k)) qa w) q → i < k →
      O.size e.ty = some sz → (fx.flex p = true → 0 < sz → o + (i + 1) * sz ≤ flexEndAt O n p) →
      Sub fx O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)
  | famElem {p o e qa w q i sz} : Sub fx O n p o (.mk (.array e .incomplete) qa w) q →
      O.size e.ty = some sz → o + (i + 1) * sz ≤ n → p.length ≤ 1 →
      Sub fx O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)
  | famElemIn {p o e qa w q i sz p' c j o' qc w' q' d} :
      Sub fx O n p' o' (.mk (.composite c) qc w') q' → O.comps[c]? = some d → p = p' ++ [.member c j] →
      Sub fx O n p o (.mk (.array e .incomplete) qa w) q →
      O.size e.ty = some sz → o + (i + 1) * sz ≤ n → o + (i + 1) * sz ≤ o' + d.size →
      Sub fx O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)
  /-- An element of a flexible-like array, one whose path the policy
  lists, of positive size (it adds no element of size 0, which has no
  count to fit), that fits below the array's flexible
  endpoint (`flexEndAt`: the innermost enclosing union's end, or the
  object's), past the declared length included, inheriting the array's
  qualifiers like `famElem` (the model's endpoint: ruling R2.4 and
  SUBOBJECT-PTR section 3.8, a reading of C17 6.7.2.1p18 for
  flexible-like members). -/
  | trailElem {p o e len qa w q i sz} : Sub fx O n p o (.mk (.array e len) qa w) q → fx.flex p = true →
      O.size e.ty = some sz → 0 < sz → o + (i + 1) * sz ≤ flexEndAt O n p →
      Sub fx O n (p ++ [.element i]) (o + i * sz) e (e.quals.union q)

/-- The view a padding or representation leaf has: an `unsigned char`
with the qualifiers `q` (C17 6.2.6.1p4: an object's bytes are its
representation). -/
def reprTy (q : Quals) : QualType := .mk (.int .uchar) q none

/-- Member `mb` of a structure or union holds bit `k` of byte `j` of it,
as padding is judged: a named bit-field the bits it occupies (an unnamed
one none: its bits are padding, C17 6.7.2.1p12), another member every
bit of its bytes, when its size is known (a flexible array member none:
its bytes within the structure are padding, `PadAt.fam`, 6.7.2.1p18). -/
def memberHasBit (O : ObjType) (mb : Member) (j k : Nat) : Prop :=
  match mb.bitField with
  | some bf => mb.name.isSome = true ∧ bf.unitOffset * 8 + bf.bitPos ≤ j * 8 + k ∧
      j * 8 + k < bf.unitOffset * 8 + bf.bitPos + bf.width
  | none => ∃ s, O.size mb.type.ty = some s ∧ mb.offset ≤ j ∧ j < mb.offset + s

/-- The qualifiers an array type passes to its innermost elements, with
its own (C17 6.7.3p9; the frontend keeps them on the innermost element
type, as in `const int a[2][n]`). -/
def arrayQuals : QualType → Quals
  | .mk (.array e _) q _ => (arrayQuals e).union q
  | .mk _ q _ => q

/-- `Leaf fx O n j k path o t q`: bit `k` of byte `j` of an object of type
`O.type` and `n` bytes lies in its leaf at designation `path`, of type
`t` at offset `o`, with the inherited qualifiers `q` (as `Sub`). A leaf
is:
* a scalar subobject (an atomic one included, an atomic structure or
  union as a whole), every bit of its bytes;
* a named bit-field, the bits it occupies (`o` is its storage unit's
  offset), so two bit-fields sharing a byte are told apart by the bit;
* the padding of a structure, a bit of it that no member holds
  (`memberHasBit`), with the structure's inherited qualifiers, the bytes
  of a flexible array member within the structure's size included;
* the representation of a union, a bit of it that some member does not
  hold, with the union's inherited qualifiers, so that a bit beyond a
  shorter member keeps a leaf without that member's qualifiers; an
  unnamed bit-field is no such member (the model treats its bits as
  padding, as C17 6.7.2.1p12's footnote describes them), an anonymous
  structure or union member is;
* a byte of the block of a type of no bytes (the byte a variable length
  array of no bytes keeps, `vlaBytes`), with the `const` of its
  innermost element type and no other qualifier. A block larger than a
  type of some bytes (a structure with a flexible array member) has no
  such leaf: its bytes past the type's size are the flexible array
  member's elements (`Sub.famElem`), or have no leaf.
So every bit of the type's own bytes has a leaf (C17 6.2.6.1p4, p6, p7)
for a type C17 defines (a structure or union with no named member,
undefined by 6.7.2.1p8, has bytes with none), and so does every bit of
each whole element of a flexible array member past them; the bytes of a
block past those (a partial trailing element) have none, but for the
reserved byte of a type of no bytes (`Leaf.tail`), and the attributes do
not hold there (`HasLeaf`). The policy `fx` is `Sub`'s: under one that
lists a trailing array, its `Sub.trailElem` elements past the type's
size (the declared length included) have leaves too. -/
inductive Leaf (fx : FlexPolicy) (O : ObjType) (n : Nat) : Nat → Nat → List SubobjectStep → Nat → QualType → Quals → Prop
  | scalar {p o t q s j k} : Sub fx O n p o t q → (∀ c, t.ty ≠ .composite c) → (∀ e l, t.ty ≠ .array e l) →
      O.size t.ty = some s → o ≤ j → j < o + s → k < 8 → Leaf fx O n j k p o t q
  | bitField {p o c qc w q d i mb bf j k} : Sub fx O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.members[i]? = some mb → mb.bitField = some bf → k < 8 → o ≤ j → memberHasBit O mb (j - o) k →
      Leaf fx O n j k (p ++ [.member c i]) (o + bf.unitOffset) mb.type (mb.type.quals.union q)
  | pad {p o c qc w q d j k} : Sub fx O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.isUnion = false → o ≤ j → j < o + d.size → k < 8 → (∀ mb ∈ d.members, ¬ memberHasBit O mb (j - o) k) →
      Leaf fx O n j k p o (reprTy q) q
  | unionRepr {p o c qc w q d mb j k} : Sub fx O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.isUnion = true → o ≤ j → j < o + d.size → k < 8 → mb ∈ d.members → (mb.name.isSome ∨ mb.bitField = none) →
      ¬ memberHasBit O mb (j - o) k →
      Leaf fx O n j k p o (reprTy q) q
  | tail {j k} : O.size O.type.ty = some 0 → j < n → k < 8 →
      Leaf fx O n j k [] 0 (reprTy { const := (arrayQuals O.type).const }) { const := (arrayQuals O.type).const }

/-- Bit `k` of byte `j` has a leaf. -/
def HasLeaf (fx : FlexPolicy) (O : ObjType) (n j k : Nat) : Prop := ∃ p o t q, Leaf fx O n j k p o t q

/-- Bit `k` of byte `j` is `const`: it has a leaf, and every leaf holding
it is `const` (in a union, a byte of a `const` member is also a byte of
its other members, so it is `const` only if they all are). A bit with no
leaf (a type with no layout) is not. -/
def ConstAt (fx : FlexPolicy) (O : ObjType) (n j k : Nat) : Prop :=
  HasLeaf fx O n j k ∧ ∀ p o t q, Leaf fx O n j k p o t q → q.const = true

/-- Bit `k` of byte `j` is volatile: it has a leaf, and every leaf
holding it is volatile-qualified. -/
def VolatileAt (fx : FlexPolicy) (O : ObjType) (n j k : Nat) : Prop :=
  HasLeaf fx O n j k ∧ ∀ p o t q, Leaf fx O n j k p o t q → q.volatile = true

/-- Byte `j` lies in an atomic object: it has a leaf, and every leaf
holding any of its bits is of an atomic type. -/
def AtomicAt (fx : FlexPolicy) (O : ObjType) (n j : Nat) : Prop :=
  (∃ k, HasLeaf fx O n j k) ∧ ∀ k p o t q, Leaf fx O n j k p o t q → ∃ b s a, t.ty = .atomic b s a

/-- Member `l` of `d` is a bit-field of nonzero width. -/
def NzBitField (d : Composite) (l : Nat) : Prop :=
  ∃ mb bf, d.members[l]? = some mb ∧ mb.bitField = some bf ∧ 0 < bf.width

/-- Member `mb`, a bit-field, occupies bit `k` of byte `j` of its
structure or union (named or not). -/
def bitFieldHasBit (mb : Member) (j k : Nat) : Prop :=
  ∃ bf, mb.bitField = some bf ∧ bf.unitOffset * 8 + bf.bitPos ≤ j * 8 + k ∧
    j * 8 + k < bf.unitOffset * 8 + bf.bitPos + bf.width

/-- `MemLoc fx O n path j k`: bit `k` of byte `j` of an object of type
`O.type` and `n` bytes lies in the memory location (C17 3.14) designated
by `path`: a scalar subobject (an atomic object as a whole, aggregates
included, a model choice: 6.5.2.3p5 makes its members inaccessible),
designated by its own path; a maximal run of adjacent members of one
structure that are bit-fields of nonzero width, designated by its first
member (3.14 NOTE 2: a zero-width bit-field, a non-bit-field member or a
nested structure ends the run, whatever the sizes between); or a union's
nonzero-width bit-field member on its own. Two union bit-fields over the
same bits are two locations; how accesses to overlapping alternatives
conflict (5.1.2.4p4) is the concurrency milestone's (#149). Used by no
rule of the sequential semantics. -/
inductive MemLoc (fx : FlexPolicy) (O : ObjType) (n : Nat) : List SubobjectStep → Nat → Nat → Prop
  | scalar {p o t q s j k} : Sub fx O n p o t q → (∀ c, t.ty ≠ .composite c) → (∀ e l, t.ty ≠ .array e l) →
      O.size t.ty = some s → o ≤ j → j < o + s → k < 8 → MemLoc fx O n p j k
  | bfRun {p o c qc w q d i i' l mb j k} : Sub fx O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.isUnion = false → i ≤ l → l ≤ i' → (∀ l', i ≤ l' → l' ≤ i' → NzBitField d l') →
      (i = 0 ∨ ¬ NzBitField d (i - 1)) → ¬ NzBitField d (i' + 1) →
      d.members[l]? = some mb → k < 8 → o ≤ j → bitFieldHasBit mb (j - o) k →
      MemLoc fx O n (p ++ [.member c i]) j k
  | unionBf {p o c qc w q d i mb j k} : Sub fx O n p o (.mk (.composite c) qc w) q → O.comps[c]? = some d →
      d.isUnion = true → NzBitField d i → d.members[i]? = some mb → k < 8 → o ≤ j →
      bitFieldHasBit mb (j - o) k → MemLoc fx O n (p ++ [.member c i]) j k

end VerifiedCC.C
