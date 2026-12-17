/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsEnumFloat

/-!
# Regression tests of the C semantics: the alignment a pointer conversion asks (conv-align)

A pointer-to-pointer conversion whose result is not correctly aligned for
the referenced type is undefined (C17 6.3.2.3p7, `Conv.ptrToPtr`). The
alignment is `ptrAlign T P q`, with the unit's program `P` (`rowAlign`):
a structure's or union's from its table entry, an enumerated type's from
its compatible type, an array's from its innermost element at any depth
and for any length, and at least the pointee's GNU alignment
(`Quals.align`). The tests convert a `char *` at an address a foreign
caller may pass (`OfAbi.ptr` checks no alignment; SemTestsR4
`qual_conv_misaligned_ok`), in the unit `unitCA`:

* a structure (`struct_conv_ok`, `struct_conv_ub`), a union
  (`union_conv_ok`, `union_conv_ub`), an array of structures
  (`struct_arr_conv_ub`), an enumerated type (`enum_conv_ok`,
  `enum_conv_ub`);
* an `aligned(16)` typedef of `int` (#418): `aligned_typedef_conv_ub`
  at address 4, `aligned_typedef_conv_ok` at 16;
* variable length arrays of structures, unions and enumerated types
  (#157 round 12): `vla_struct_conv_ub`, `vla_union_conv_ub`,
  `vla_enum_conv_ub`;
* a structure incomplete in its unit asks nothing (more defined than
  C17; docs/C-SEMANTICS.md, *Alignment*): `incomplete_conv_ok`;
* the redex rule passes the activation's unit: `red_struct_conv_no_step`,
  `red_struct_conv_step`.
-/

namespace VerifiedCC.C.SemTestsConvAlign

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsEnumFloat (rv qt)
open VerifiedCC.C.SemTests (intTy)
open VerifiedCC.C.SemTestsR1 (charQT)

abbrev T : Target := Target.x86_64_linux

/-- `struct S { int x; }`: 4 bytes, aligned to 4. -/
def compS : Composite :=
  { tag := some "S", isUnion := false, size := 4, align := 4, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 }] }
/-- `union U { double d; char c; }`: 8 bytes, aligned to 8. -/
def compU : Composite :=
  { tag := some "U", isUnion := true, size := 8, align := 8, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := charQT, offset := 0, align := 1 }] }
/-- `struct I;`, incomplete in the unit. -/
def compI : Composite :=
  { tag := some "I", isUnion := false, size := 0, align := 1, complete := false,
    hasFlexibleArray := false, packed := false, members := #[] }
/-- `enum E { A, B }`, compatible with `unsigned int`. -/
def enumE : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)],
    complete := true }

/-- The unit: `struct S` is entry 0, `union U` 1, `struct I` 2; `enum E` is entry 0. -/
def unitCA : Program where
  target := "x86_64-linux"
  composites := #[compS, compU, compI]
  enums := #[enumE]
  strings := #[]
  globals := #[]
  functions := #[]

def LCA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitCA] }
def ctxCA : Ctx := ⟨LCA, Act.start 0 default default⟩

def sQT : QualType := .mk (.composite 0) {} none
def uQT : QualType := .mk (.composite 1) {} none
def iQT : QualType := .mk (.composite 2) {} none
def eQT : QualType := .mk (.enum 0) {} none
/-- `A` for `typedef int A __attribute__((aligned(16)))`. -/
def a16QT : QualType := .mk (.int .int) { align := 16 } none
def vla (e : QualType) : QualType := .mk (.array e (.variable "n")) {} none

/-- The conversion of a `char *` at address `a` to a pointer to `q`. -/
abbrev CharTo (q : QualType) (a : Nat) (m' : Mem) (v : Val) : Prop :=
  Conv T unitCA Mem.empty.bumpAmb .pointerToPointer (.pointer charQT) (.pointer q) (.ptr (.addr a)) m' v

/-- No conversion at `a`: the alignment `ptrAlign` gives does not divide it. -/
macro "no_conv" : tactic => `(tactic| (
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) ⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩
    exact absurd this (by decide)
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]))

/-! ### Structures, unions, arrays of them, enumerated types -/

theorem struct_conv_ok : CharTo sQT 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf]; decide))

theorem struct_conv_ub (m' : Mem) (v : Val) : ¬ CharTo sQT 2 m' v := by no_conv

theorem union_conv_ok : CharTo uQT 8 Mem.empty.bumpAmb (.ptr (.addr 8)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf]; decide))

theorem union_conv_ub (m' : Mem) (v : Val) : ¬ CharTo uQT 4 m' v := by no_conv

/-- `struct S (*)[2]`: the element's alignment. -/
theorem struct_arr_conv_ub (m' : Mem) (v : Val) :
    ¬ CharTo (.mk (.array sQT (.fixed 2)) {} none) 2 m' v := by no_conv

theorem enum_conv_ok : CharTo eQT 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf]; decide))

theorem enum_conv_ub (m' : Mem) (v : Val) : ¬ CharTo eQT 2 m' v := by no_conv

/-! ### An `aligned` typedef (#418) -/

theorem aligned_typedef_conv_ub (m' : Mem) (v : Val) : ¬ CharTo a16QT 4 m' v := by no_conv

theorem aligned_typedef_conv_ok : CharTo a16QT 16 Mem.empty.bumpAmb (.ptr (.addr 16)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf]; decide))

/-! ### Variable length arrays of structures, unions and enumerated types -/

theorem vla_struct_conv_ub (m' : Mem) (v : Val) : ¬ CharTo (vla sQT) 2 m' v := by no_conv

theorem vla_union_conv_ub (m' : Mem) (v : Val) : ¬ CharTo (vla uQT) 4 m' v := by no_conv

theorem vla_enum_conv_ub (m' : Mem) (v : Val) : ¬ CharTo (vla eQT) 2 m' v := by no_conv

/-! ### An incomplete structure -/

/-- A pointer to a structure incomplete in its unit asks no alignment
(`compAlign` none, `alignOfTy` none: 1), so `(struct I *)p` converts at
any address: more defined than C17, whose 6.3.2.3p7 asks the alignment
of the structure the program completes elsewhere. -/
theorem incomplete_conv_ok : CharTo iQT 1 Mem.empty.bumpAmb (.ptr (.addr 1)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf]; decide))

/-! ### The redex rule takes the activation's unit -/

/-- `(struct S *)p` for a `char *p` holding address `a`. -/
def castS (a : Nat) : RExpr :=
  .op (.conv .pointerToPointer (rv (.pointer charQT)) true false) (qt (.pointer sQT)) [.val (.ptr (.addr a)) []]

theorem red_struct_conv_no_step : ¬ ∃ r' m', Red ctxCA (castS 2) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact struct_conv_ub _ _ hc
  | convEnumFlt _ hs => cases hs

theorem red_struct_conv_step : Red ctxCA (castS 4) Mem.empty.bumpAmb (.val (.ptr (.addr 4)) []) Mem.empty.bumpAmb :=
  .conv struct_conv_ok

end VerifiedCC.C.SemTestsConvAlign
