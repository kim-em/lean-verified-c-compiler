/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value

/-!
# String literals: their objects and their bytes

The helper definitions of the string-literal slice (docs/C-SEMANTICS.md,
*String literals*). A string literal is an array object of static storage
duration (C11 6.4.5p6), which the frontend gives as an anonymous
`StringData` of its unit: the element type (`char`, for a `u8` literal
too in C17, or the types of `wchar_t`, `char16_t` and `char32_t`) and its
code units, the terminating null included. Its startup block holds the
code units, each little-endian in the element type's width, and is
read-only (6.4.5p7: modifying the array is undefined). `Linked.strs`,
`Linked.strBlock` and `InitMem.strs` (`Program.lean`) place these blocks
in the startup memory; `Red.stringLit` (`Expr.lean`) designates them;
`Step.initString` (`Step.lean`) copies a literal into an automatic array
(6.7.9p14).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The width in bytes of a code unit of element type `k` (the
frontend's `Target` record). -/
def unitSize (T : Target) (k : IntKind) : Nat := (T.intLayout k).size

/-- The bytes of the code units `us`, each `w` bytes, little-endian (an
integer byte each: a string literal holds no pointer and no
indeterminate byte). -/
def unitBytes (w : Nat) (us : List Nat) : List AByte := us.flatMap fun (u : Nat) => (bytesOfInt w (u : Int)).map .int

/-- The type of the array of the string literal `d` (C11 6.4.5p6):
`d.units.size` elements of its element type, `const`-qualified for a
function's `__func__` (6.4.2.2p1: `static const char __func__[]`). The
declared type of its block (`InitMem.strs`). -/
def strTy (d : StringData) : QualType :=
  .mk (.array (.mk (.int d.elem) { const := d.func } none) (.fixed d.units.size)) {} none

/-- `blk` is the startup block of the string literal `d` (C11 6.4.5p6),
apart from its address, exposure and sharing (which `InitMem`
constrains): an array of `d.units.size` elements of `d.elem`, of the
element type's alignment (the alignment of an array type is its
element type's), holding the code units, terminating null included;
read-only (6.4.5p7: modifying the array is undefined, though its type
`char[N]` is not `const`-qualified); a unit's own object (it has no
linkage, and only its unit can name it). A literal's array is not
`volatile` (C11 6.4.5p6): its declared type, `strTy` (`InitMem.strs`),
has no volatile bit. -/
structure StrBlock (T : Target) (d : StringData) (blk : Block) : Prop where
  size : blk.size = d.units.size * unitSize T d.elem
  align : blk.align = (T.intLayout d.elem).align
  contents : ∀ i, blk.contents i = (unitBytes (unitSize T d.elem) d.units.toList).getD i .undef
  kind : blk.kind = .object false
  owner : blk.owner = .unit

/-- The bytes that `char s[n] = "..."` (or a wide array from a wide
literal) writes into the array (C11 6.7.9p14, p15, p21; the frontend's `InitStep.string units count`): the first
`count` code units of the literal, then zeros up to the `n` elements
(6.7.9p21: the rest of the array is initialised as an object of static
storage duration, to zero, 6.7.9p10), each `w` bytes. With `count = n`
and one unit more than `n`, the terminating null is dropped (6.7.9p14:
it is copied only "if there is room"). -/
def strInitBytes (w : Nat) (units : Array Nat) (count n : Nat) : List AByte :=
  unitBytes w ((List.range n).map fun j => if j < count then units.getD j 0 else 0)

/-- Some object enclosing the subobject at `path` of an object of type
`ty` is volatile-qualified (the subobject's own type excluded): a member
of `volatile struct S x` is volatile though its declared type is not
(C11 6.7.3p9: an array type's qualifiers are its elements'; 6.5.2.3p3:
a member of a qualified structure has the so-qualified type). -/
def volAbove (cs : Array Composite) : QualType → List SubobjectStep → Bool
  | _, [] => false
  | .mk (.array e _) q _, .element _ :: rest => q.volatile || volAbove cs e rest
  | .mk (.composite c) q _, .member _ i :: rest =>
      q.volatile || match memberOf cs c i with
        | some mb => volAbove cs mb.type rest
        | none => false
  | .mk _ q _, _ :: _ => q.volatile

end VerifiedCC.C
