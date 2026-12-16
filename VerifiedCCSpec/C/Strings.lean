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
`StringData` of its unit: the element type (`char`, `unsigned char` for
C23's `u8`, or the types of `wchar_t`, `char16_t` and `char32_t`) and its
code units, the terminating null included. Its startup block holds the
code units, each little-endian in the element type's width, and is
read-only (6.4.5p7: modifying the array is undefined). `Linked.strs`,
`Linked.strBlock` and `InitMem.strs` (`Program.lean`) place these blocks
in the startup memory; `Red.stringLit` (`Expr.lean`) designates them;
`Step.initString` (`Step.lean`) copies a literal into an automatic array
(6.7.9p14).
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-- The width in bytes of a code unit of element type `k` (the
frontend's `Target` record). -/
def unitSize (T : Target) (k : IntKind) : Nat := (T.intLayout k).size

/-- The bytes of the code units `us`, each `w` bytes, little-endian (an
integer byte each: a string literal holds no pointer and no
indeterminate byte). -/
def unitBytes (w : Nat) (us : List Nat) : List AByte := us.flatMap fun (u : Nat) => (bytesOfInt w (u : Int)).map .int

/-- `blk` is the startup block of the string literal `d` (C11 6.4.5p6),
apart from its address, exposure and sharing (which `InitMem`
constrains): an array of `d.units.size` elements of `d.elem`, of the
element type's alignment (the alignment of an array type is its
element type's), holding the code units, terminating null included;
read-only (6.4.5p7: modifying the array is undefined, though its type
`char[N]` is not `const`-qualified); a unit's own object (it has no
linkage, and only its unit can name it). -/
structure StrBlock (T : Target) (d : StringData) (blk : Block) : Prop where
  size : blk.size = d.units.size * unitSize T d.elem
  align : blk.align = (T.intLayout d.elem).align
  contents : ∀ i, blk.contents i = (unitBytes (unitSize T d.elem) d.units.toList).getD i .undef
  kind : blk.kind = .object false
  owner : blk.owner = .unit

/-- The bytes that `char s[n] = "..."` writes into the array (C11
6.7.9p14, p21; the frontend's `InitStep.string units count`): the first
`count` code units of the literal, then zeros up to the `n` elements
(6.7.9p21: the rest of the array is initialised as an object of static
storage duration, to zero, 6.7.9p10), each `w` bytes. With `count = n`
and one unit more than `n`, the terminating null is dropped (6.7.9p14:
it is copied only "if there is room"). -/
def strInitBytes (w : Nat) (units : Array Nat) (count n : Nat) : List AByte :=
  unitBytes w ((List.range n).map fun j => if j < count then units.getD j 0 else 0)

end VerifiedCC.C
