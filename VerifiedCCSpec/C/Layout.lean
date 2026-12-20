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

/-! ### Padding -/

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

end VerifiedCC.C
