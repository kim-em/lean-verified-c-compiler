/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsEnumFloat
import VerifiedCC.C.SemTestsConvAlignTactics

/-!
# Regression tests of the C semantics: the alignment a pointer conversion asks (conv-align)

A checked pointer-to-pointer conversion (`Conv.ptrToPtr` not from `void
*` and not adding only qualifiers) whose result is not correctly aligned
for the referenced type is undefined (C17 6.3.2.3p7). The alignment is `ptrAlign T P q`, with the unit's program `P` (`rowAlign`):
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
  at address 4, `aligned_typedef_conv_ok` at 16, and from `void *`
  unchecked, `aligned_typedef_void_ok`; an `aligned` pointer declarator
  (`aligned_ptr_conv`, at 8 and 16);
* variable length arrays of structures, unions and enumerated types
  (#157 round 12): `vla_struct_conv_ub`, `vla_union_conv_ub`,
  `vla_enum_conv_ub`, and of unspecified size (`vla_unspec_conv`); a
  fixed array with an outer `aligned` typedef (`aligned_arr_conv`); an
  incomplete pointee keeping `Quals.align` (`incomplete_aligned_conv`);
  one past the end of a block (`blk_struct_conv_end`);
* a plain structure incomplete in its unit (no kept `Quals.align`) asks
  nothing, its natural alignment falling back to 1 (more defined than
  C17 where another unit completes it compatibly with a stricter
  alignment; docs/C-SEMANTICS.md, *Alignment*): `incomplete_conv_ok`, and in
  a unit linked with one completing the tag, by its own table
  (`incomplete_linked_conv`);
* a structure whose size is not its alignment (`struct_size_conv_ok`), a
  null pointer (`null_conv_ok`), arrays of rows (`struct_rows_conv_ub`,
  `aligned_rows_conv`), an enumerated type of another compatible type
  (`enum_wide_conv`), types only the frontend lays out
  (`atomic_struct_conv`, `complex_ld_conv`);
* the exemptions (`void *`, added qualifiers) at a misaligned address
  (`exempt_conv_ok`); a pointer into a structure object at offsets 0 and 1
  (`blk_struct_conv_ok`, `blk_struct_conv_ub`, `red_blk_struct_conv_ub`);
* the redex rule passes the activation's unit, unit 1 after a decoy unit
  0 whose entry 0 has alignment 1: `red_struct_conv_no_step`,
  `red_struct_conv_ub`, `red_struct_conv_step`, and in unit 0
  `red_decoy_conv_step`; a cast removing `const` is checked
  (`qual_cast_no_step`), the implicit conversion of a comparison is not
  (`qual_implicit_step`);
* a revealed address decides, not the block's declared alignment
  (`red_revealed_conv_step`, `red_revealed_conv_no_step`), and the
  aligned cast is not undefined in any memory with that block there,
  also after more revelations (`red_revealed_conv_defined`);
* a constructed redex evaluated in `staticCtx` of unit 1 (the context
  `StaticExprUB` uses) asks that unit's table (`static_struct_conv`; a
  redex test, not a test of `StaticExprUB`'s choice of unit);
* positives that pin no more than the alignment: `struct_arr_conv_ok`,
  `vla_conv_ok`; a GNU-aligned structure (`aligned_struct_conv`).
-/

namespace VerifiedCC.C.SemTestsConvAlign

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsEnumFloat (rv qt)
open VerifiedCC.C.SemTests (intTy)
open VerifiedCC.C.SemTestsR1 (charQT aligned_of)
open VerifiedCC.C.SemTests (intObj placement_one blk0)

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
/-- `struct S2 { int x, y; }`: 8 bytes, aligned to 4 (its size is not its
alignment). -/
def compS2 : Composite :=
  { tag := some "S2", isUnion := false, size := 8, align := 4, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 },
      { name := some "y", type := intTy, offset := 4, align := 4 }] }
/-- `struct C { char c; }`: 1 byte, aligned to 1. -/
def compC : Composite :=
  { tag := some "C", isUnion := false, size := 1, align := 1, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "c", type := charQT, offset := 0, align := 1 }] }
/-- `struct __attribute__((aligned(16))) A16 { int x; }` (GNU): its
table entry records alignment 16, more than its member's 4. -/
def compA16 : Composite :=
  { tag := some "A16", isUnion := false, size := 16, align := 16, complete := true,
    hasFlexibleArray := false, packed := false,
    members := #[{ name := some "x", type := intTy, offset := 0, align := 4 }] }
/-- `enum E { A, B }`, compatible with `unsigned int`. -/
def enumE : EnumInfo :=
  { tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0), ("B", 1)],
    complete := true }
/-- `enum F : unsigned long { Z }` (a fixed underlying type, C23 syntax,
not C17's: the frontend's extension): aligned to 8, not the 4 of `enum E`. -/
def enumF : EnumInfo :=
  { tag := some "F", compatible := .ulong, fixedUnderlying := true, enumerators := #[("Z", 0)],
    complete := true }

/-- The unit: `struct S` is entry 0, `union U` 1, `struct I` 2, `struct
S2` 3, `struct A16` 4; `enum E` is entry 0, `enum F` 1. -/
def unitCA : Program where
  target := "x86_64-linux"
  composites := #[compS, compU, compI, compS2, compA16]
  enums := #[enumE, enumF]
  strings := #[]
  globals := #[]
  functions := #[]

/-- A decoy unit whose composite entry 0 is `struct C`, of alignment 1,
and whose enumeration entry 0 is `enum F` (alignment 8, where `unitCA`'s
`enum E` has 4). -/
def unitDecoy : Program := { unitCA with composites := #[compC], enums := #[enumF] }

/-- `unitCA` is unit 1, after the decoy: a rule that read unit 0's table,
not the activation's, would give entry 0 alignment 1. -/
def LCA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitDecoy, unitCA] }
def ctxCA : Ctx := ⟨LCA, Act.start 1 default default⟩

def sQT : QualType := .mk (.composite 0) {} none
def uQT : QualType := .mk (.composite 1) {} none
def iQT : QualType := .mk (.composite 2) {} none
def eQT : QualType := .mk (.enum 0) {} none
def fQT : QualType := .mk (.enum 1) {} none
def s2QT : QualType := .mk (.composite 3) {} none
def a16SQT : QualType := .mk (.composite 4) {} none
/-- `A` for `typedef int A __attribute__((aligned(16)))`. -/
def a16QT : QualType := .mk (.int .int) { align := 16 } none
def vla (e : QualType) : QualType := .mk (.array e (.variable "n")) {} none

/-- The conversion of a `char *` at address `a` to a pointer to `q`. -/
abbrev CharTo (q : QualType) (a : Nat) (m' : Mem) (v : Val) : Prop :=
  Conv T unitCA Mem.empty.bumpAmb .pointerToPointer (.pointer charQT) (.pointer q) (.ptr (.addr a)) m' v

/-! ### Structures, unions, arrays of them, enumerated types -/

theorem struct_conv_ok : CharTo sQT 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

theorem struct_conv_ub (m' : Mem) (v : Val) : ¬ CharTo sQT 2 m' v := by no_conv

/-- `struct A16` asks its table entry's alignment, 16, not its member's. -/
theorem aligned_struct_conv (m' : Mem) (v : Val) :
    ¬ CharTo a16SQT 8 m' v ∧ CharTo a16SQT 16 Mem.empty.bumpAmb (.ptr (.addr 16)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-- `struct S2` asks its alignment, 4, not its size, 8. -/
theorem struct_size_conv_ok : CharTo s2QT 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

/-- A null pointer converts to a null pointer of any pointer type (C17
6.3.2.3p4): address 0 is aligned for everything. -/
theorem null_conv_ok : CharTo sQT 0 Mem.empty.bumpAmb (.ptr (.addr 0)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

theorem union_conv_ok : CharTo uQT 8 Mem.empty.bumpAmb (.ptr (.addr 8)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

theorem union_conv_ub (m' : Mem) (v : Val) : ¬ CharTo uQT 4 m' v := by no_conv

/-- `struct S (*)[2]`: the element's alignment. -/
theorem struct_arr_conv_ub (m' : Mem) (v : Val) :
    ¬ CharTo (.mk (.array sQT (.fixed 2)) {} none) 2 m' v := by no_conv

/-- ... and no more: `struct S`'s 4 does, at fixed and unknown lengths. -/
theorem struct_arr_conv_ok :
    CharTo (.mk (.array sQT (.fixed 2)) {} none) 4 Mem.empty.bumpAmb (.ptr (.addr 4)) ∧
      CharTo (.mk (.array (.mk (.array sQT (.fixed 2)) {} none) .incomplete) {} none) 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  ⟨.ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide)),
   .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-- `struct S (*)[][2]`, `struct S (*)[n][2]`: the innermost element's,
through an unknown and a run-time length. -/
theorem struct_rows_conv_ub (m' : Mem) (v : Val) :
    ¬ CharTo (.mk (.array (.mk (.array sQT (.fixed 2)) {} none) .incomplete) {} none) 2 m' v ∧
      ¬ CharTo (.mk (.array (.mk (.array sQT (.fixed 2)) {} none) (.variable "n")) {} none) 2 m' v :=
  ⟨by no_conv, by no_conv⟩

/-- `typedef int Row[8] __attribute__((aligned(32))); Row (*)[2]`: the row
typedef's alignment, 32, at a fixed length, so 16 does not do. -/
def rowA : QualType := .mk (.array intTy (.fixed 8)) { align := 32 } none
theorem aligned_rows_conv (m' : Mem) (v : Val) : ¬ CharTo (.mk (.array rowA (.fixed 2)) {} none) 16 m' v ∧
    CharTo (.mk (.array rowA (.fixed 2)) {} none) 32 Mem.empty.bumpAmb (.ptr (.addr 32)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

theorem enum_conv_ok : CharTo eQT 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

theorem enum_conv_ub (m' : Mem) (v : Val) : ¬ CharTo eQT 2 m' v := by no_conv

/-- `enum F` asks its compatible type's alignment, 8. -/
theorem enum_wide_conv (m' : Mem) (v : Val) : ¬ CharTo fQT 4 m' v ∧ CharTo fQT 8 Mem.empty.bumpAmb (.ptr (.addr 8)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-! ### Types laid out only by the frontend: an atomic structure, `_Complex long double` -/

/-- `_Atomic(struct S2)`, recorded at alignment 8 (C17 6.2.5p27 lets it
differ from `struct S2`'s 4). -/
def atS2 : QualType := .mk (.atomic (.composite 3) 8 8) {} none
theorem atomic_struct_conv (m' : Mem) (v : Val) : ¬ CharTo atS2 4 m' v ∧ CharTo atS2 8 Mem.empty.bumpAmb (.ptr (.addr 8)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-- `_Complex long double`: 16. -/
def cldQT : QualType := .mk (.complex .longDouble) {} none
theorem complex_ld_conv (m' : Mem) (v : Val) : ¬ CharTo cldQT 8 m' v ∧ CharTo cldQT 16 Mem.empty.bumpAmb (.ptr (.addr 16)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-! ### An `aligned` typedef (#418) -/

theorem aligned_typedef_conv_ub (m' : Mem) (v : Val) : ¬ CharTo a16QT 4 m' v ∧ ¬ CharTo a16QT 8 m' v :=
  ⟨by no_conv, by no_conv⟩

theorem aligned_typedef_conv_ok : CharTo a16QT 16 Mem.empty.bumpAmb (.ptr (.addr 16)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

/-- `typedef int A4[4] __attribute__((aligned(32)))` as the immediate
pointee: a fixed array keeps its outer `Quals.align` (32, above `int`'s 4). -/
def a32ArrQT : QualType := .mk (.array intTy (.fixed 4)) { align := 32 } none
theorem aligned_arr_conv (m' : Mem) (v : Val) :
    ¬ CharTo a32ArrQT 16 m' v ∧ CharTo a32ArrQT 32 Mem.empty.bumpAmb (.ptr (.addr 32)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-- `int * __attribute__((aligned(16)))`, the pointee of `(int *
__attribute__((aligned(16))) *)p`: an `aligned` pointer declarator keeps
16 on the pointer type, which a conversion to a pointer to it asks. -/
def a16PQT : QualType := .mk (.pointer intTy) { align := 16 } none
theorem aligned_ptr_conv (m' : Mem) (v : Val) :
    ¬ CharTo a16PQT 8 m' v ∧ CharTo a16PQT 16 Mem.empty.bumpAmb (.ptr (.addr 16)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-- From `void *` the `aligned(16)` typedef's alignment is not checked
either (`fromVoidPtr` comes first): `(A *)v` at address 4 converts. -/
theorem aligned_typedef_void_ok :
    Conv T unitCA Mem.empty.bumpAmb .pointerToPointer (.pointer (.mk .void {} none)) (.pointer a16QT)
      (.ptr (.addr 4)) Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  .ptrToPtr rfl (.inl rfl)

/-! ### Variable length arrays of structures, unions and enumerated types -/

theorem vla_struct_conv_ub (m' : Mem) (v : Val) : ¬ CharTo (vla sQT) 2 m' v := by no_conv

theorem vla_union_conv_ub (m' : Mem) (v : Val) : ¬ CharTo (vla uQT) 4 m' v := by no_conv

theorem vla_enum_conv_ub (m' : Mem) (v : Val) : ¬ CharTo (vla eQT) 2 m' v := by no_conv

/-- `struct S (*)[*]`, a VLA of unspecified size (C17 6.7.6.2p4): the
element's alignment too. -/
theorem vla_unspec_conv (m' : Mem) (v : Val) :
    ¬ CharTo (.mk (.array sQT .unspecified) {} none) 2 m' v ∧
      CharTo (.mk (.array sQT .unspecified) {} none) 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-- ... and no more: the element's own alignment does, whatever the length. -/
theorem vla_conv_ok :
    CharTo (vla sQT) 4 Mem.empty.bumpAmb (.ptr (.addr 4)) ∧ CharTo (vla eQT) 4 Mem.empty.bumpAmb (.ptr (.addr 4)) ∧
      CharTo (vla uQT) 8 Mem.empty.bumpAmb (.ptr (.addr 8)) ∧
      CharTo (vla (.mk (.array sQT (.fixed 2)) {} none)) 4 Mem.empty.bumpAmb (.ptr (.addr 4)) :=
  ⟨.ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide)),
   .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide)),
   .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide)),
   .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-! ### An incomplete structure -/

/-- A pointer to a plain structure incomplete in its unit asks no
alignment (`compAlign` none, `alignOfTy` none: 1, and no `Quals.align`),
so `(struct I *)p` converts at any address. This fixture has no
completion; where another unit completes the tag compatibly with an
alignment above 1 (C17 6.2.7p1), 6.3.2.3p7 asks that alignment, and the
model is more defined (the two-unit case: `incomplete_linked_conv`). -/
theorem incomplete_conv_ok : CharTo iQT 1 Mem.empty.bumpAmb (.ptr (.addr 1)) :=
  .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))

/-- An incomplete pointee that keeps `Quals.align := 16` (an AST case: the
pinned frontend refuses an `aligned` typedef of an incomplete type) asks
16: the natural 1 is maxed with it. -/
theorem incomplete_aligned_conv (m' : Mem) (v : Val) :
    ¬ CharTo (.mk (.composite 2) { align := 16 } none) 8 m' v ∧
      CharTo (.mk (.composite 2) { align := 16 } none) 16 Mem.empty.bumpAmb (.ptr (.addr 16)) :=
  ⟨by no_conv, .ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))⟩

/-! ### The exemptions come first -/

/-- At address 2, which `struct S` (alignment 4) does not divide: a
conversion from `void *` (`fromVoidPtr`, the model's exemption: more
defined than C17, docs/C-SEMANTICS.md `c17-4`) and one that only adds
`const` (`addsQuals`, as C17 6.3.2.3p2 defines it) check no alignment, while the
checked one from `char *` has no step (`struct_conv_ub`). -/
theorem exempt_conv_ok :
    Conv T unitCA Mem.empty.bumpAmb .pointerToPointer (.pointer (.mk .void {} none)) (.pointer sQT)
        (.ptr (.addr 2)) Mem.empty.bumpAmb (.ptr (.addr 2)) ∧
      Conv T unitCA Mem.empty.bumpAmb .pointerToPointer (.pointer sQT) (.pointer (.mk (.composite 0) { const := true } none))
        (.ptr (.addr 2)) Mem.empty.bumpAmb (.ptr (.addr 2)) :=
  ⟨.ptrToPtr rfl (.inl rfl), .ptrToPtr rfl (.inr (.inl rfl))⟩

/-! ### A pointer into an object -/

/-- `struct S a[2];` as block 0 (8 bytes, two `struct S`, aligned to 4):
`(struct S *)(char *)a` converts, `(struct S *)((char *)a + 1)` does not
(in the placement at 8, it is at 9). -/
theorem blk_struct_conv_ok :
    Conv T unitCA intObj .pointerToPointer (.pointer charQT) (.pointer sQT) (.ptr (.blk 0 0 .whole)) intObj (.ptr (.blk 0 0 .whole)) :=
  .ptrToPtr rfl (.inr (.inr (by
    simp only [Mem.norm]
    exact aligned_of intObj 0 _ 0 4 rfl (by decide) (Nat.dvd_zero _))))

/-- One past the end (offset 8, C17 6.5.6p8), aligned: converts. -/
theorem blk_struct_conv_end :
    Conv T unitCA intObj .pointerToPointer (.pointer charQT) (.pointer sQT) (.ptr (.blk 0 8 .whole)) intObj (.ptr (.blk 0 8 .whole)) :=
  .ptrToPtr rfl (.inr (.inr (by
    simp only [Mem.norm]
    exact aligned_of intObj 0 _ 8 4 rfl (by decide) (by decide))))

theorem blk_struct_conv_ub (m' : Mem) (v : Val) :
    ¬ Conv T unitCA intObj .pointerToPointer (.pointer charQT) (.pointer sQT) (.ptr (.blk 0 1 .whole)) m' v := by
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) (placement_one _ 8 (by decide) (by decide) (by decide) (by simp [blk0]))
    exact absurd this (by decide)
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-! ### The redex rule takes the activation's unit -/

/-- `(struct S *)p` for a `char *p` holding address `a`. -/
def castS (a : Nat) : RExpr :=
  .op (.conv .pointerToPointer (rv (.pointer charQT)) true false []) (qt (.pointer sQT)) [.val (.ptr (.addr a)) []]

theorem red_struct_conv_no_step : ¬ ∃ r' m', Red ctxCA (castS 2) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact struct_conv_ub _ _ hc
  | convEnumFlt _ hs => cases hs

/-- The misaligned cast is undefined (C17 6.3.2.3p7), not merely stuck: a
redex of the slice with no step (`RedWrong`, so `Step.exprUB`), even if
its result is discarded. -/
theorem red_struct_conv_ub : RedWrong ctxCA (castS 2) Mem.empty.bumpAmb :=
  .inl ⟨⟨by simp [RExpr.done], by simp only [NodeInSlice, ConvInSlice]; exact ⟨⟨_, rfl⟩, _, rfl⟩⟩, red_struct_conv_no_step⟩

/-- `(struct S *)((char *)&s + 1)` as a redex: undefined, with no step. -/
def castB (off : Nat) : RExpr :=
  .op (.conv .pointerToPointer (rv (.pointer charQT)) true false []) (qt (.pointer sQT)) [.val (.ptr (.blk 0 off .whole)) []]

theorem red_blk_struct_conv_ub : RedWrong ctxCA (castB 1) intObj := by
  refine .inl ⟨⟨by simp [RExpr.done], by simp only [NodeInSlice, ConvInSlice]; exact ⟨⟨_, rfl⟩, _, rfl⟩⟩, ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact blk_struct_conv_ub _ _ hc
  | convEnumFlt _ hs => cases hs

/-- A block declared with alignment 1 (`char buf[8]`), revealed at
address `a`: a cast of a pointer to its start to `struct S *` is judged
by the revealed address, not the declared alignment. At 4096 it steps,
at 4097 it has none (C17 6.3.2.3p7). -/
def revMem (a : Nat) : Mem := SemTests.mem1 (blk0 (SemTests.fxBytes 8) 8 1 (.object true) .unit (some a) true)

theorem red_revealed_conv_step :
    Red ctxCA (castB 0) (revMem 4096) (.val (.ptr (.blk 0 0 .whole)) []) (revMem 4096) :=
  .conv (.ptrToPtr rfl (.inr (.inr (by
    simp only [Mem.norm]
    intro pl hc
    have h := (hc.1.1 0 _ rfl).2.2.2 4096 rfl
    simp only [Mem.locOf, Ptr.loc, h]
    decide))))

/-- Revealing more addresses keeps a revealed block. -/
theorem revealed_keep {m m₁ : Mem} (h : Mem.RevealMore m m₁) :
    ∀ {b blk}, m.blocks b = some blk → blk.addr.isSome = true → m₁.blocks b = some blk := by
  induction h with
  | refl => exact fun hb _ => hb
  | step hr _ ih =>
    intro b blk hb ha
    apply ih _ ha
    cases hr with
    | known => exact hb
    | fresh hb' _ hn _ =>
      simp only [Mem.update]
      split
      · subst_vars; rw [hb] at hb'; cases hb'; simp [hn] at ha
      · exact hb
  | dead hr _ ih =>
    intro b blk hb ha
    apply ih _ ha
    cases hr with
    | fresh hb' _ hn _ =>
      simp only [Mem.update]
      split
      · subst_vars; rw [hb] at hb'; cases hb'; simp [hn] at ha
      · exact hb
    | _ => exact hb

/-- At 4096 the aligned cast is not undefined either, in any memory in
which block 0 is revealed there, whatever other blocks, revealed or not,
it has: it steps, and it steps in every memory that reveals more
addresses (`RedUB.placed`), as block 0 stays at 4096. -/
theorem red_revealed_conv_defined (m : Mem) (hm : m.blocks 0 = some (blk0 (SemTests.fxBytes 8) 8 1 (.object true) .unit (some 4096) true)) :
    ¬ RedWrong ctxCA (castB 0) m := by
  have hstep : ∀ m₁, Mem.RevealMore m m₁ → ∃ r' m', Red ctxCA (castB 0) m₁ r' m' := fun m₁ hm₁ =>
    ⟨_, _, .conv (.ptrToPtr rfl (.inr (.inr (by
      simp only [Mem.norm]
      intro pl hc
      have h := (hc.1.1 0 _ (revealed_keep hm₁ hm rfl)).2.2.2 4096 rfl
      simp only [Mem.locOf, Ptr.loc, h]
      decide))))⟩
  rintro (⟨_, hno⟩ | hub)
  · exact hno (hstep _ .refl)
  · cases hub with
    | placed hm _ hno => exact hno (hstep _ hm)
    | picked _ hc => obtain ⟨_, _, _, _, ht, -⟩ := hc; cases ht
    | _ => first | contradiction | simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, castB]

theorem red_revealed_conv_no_step : ¬ ∃ r' m', Red ctxCA (castB 0) (revMem 4097) r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc =>
    cases hc with
    | ptrToPtr hdst hal =>
      cases hdst
      rcases hal with hv | hv | hal
      · cases hv
      · exact absurd hv (by decide)
      have := hal (fun _ => 4097) (placement_one _ 4097 (by decide) (by decide) (by decide) (by simp [blk0]))
      exact absurd this (by decide)
    | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]
  | convEnumFlt _ hs => cases hs

/-- The same redex in unit 0, the decoy, whose entry 0 has alignment 1:
it steps at address 2, where unit 1's has none. -/
def ctxDecoy : Ctx := ⟨LCA, Act.start 0 default default⟩

theorem red_decoy_conv_step : Red ctxDecoy (castS 2) Mem.empty.bumpAmb (.val (.ptr (.addr 2)) []) Mem.empty.bumpAmb :=
  .conv (.ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide)))

/-- `(enum E *)p` for a `char *p` at address 4: in unit 1 (`enum E`,
alignment 4) it steps; in unit 0, the decoy, whose enumeration entry 0
is `enum F` (alignment 8), it has none: the rule takes the activation's
enumeration table too. -/
def castE (a : Nat) : RExpr :=
  .op (.conv .pointerToPointer (rv (.pointer charQT)) true false []) (qt (.pointer eQT)) [.val (.ptr (.addr a)) []]

theorem red_enum_unit :
    Red ctxCA (castE 4) Mem.empty.bumpAmb (.val (.ptr (.addr 4)) []) Mem.empty.bumpAmb ∧
      ¬ ∃ r' m', Red ctxDecoy (castE 4) Mem.empty.bumpAmb r' m' := by
  refine ⟨.conv (.ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))), ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => revert hc; no_conv
  | convEnumFlt _ hs => cases hs

/-- `(struct S *)up` for an `unsigned *up` at address 2 (a foreign
caller's, 6.3.2.3p5): the intake admits the cast (equal type
alignments), and the semantics judges the value: undefined (6.3.2.3p7). -/
def castUS : RExpr :=
  .op (.conv .pointerToPointer (rv (.pointer (.mk (.int .uint) {} none))) true false []) (qt (.pointer sQT))
    [.val (.ptr (.addr 2)) []]

theorem red_uint_struct_conv_ub : RedWrong ctxCA castUS Mem.empty.bumpAmb := by
  refine .inl ⟨⟨by simp [RExpr.done], by simp only [NodeInSlice, ConvInSlice]; exact ⟨⟨_, rfl⟩, _, rfl⟩⟩, ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => revert hc; no_conv
  | convEnumFlt _ hs => cases hs

/-- `(struct S *)cp` for a `const struct S *cp` at address 2: a cast
that removes a qualifier is checked (C17 6.3.2.3p7), so it has no step;
the implicit operand conversion of `p == cp` (`Red.convQualImplicit`,
6.5.9p2) steps. -/
def castCS (cst : Bool) : RExpr :=
  .op (.conv .pointerToPointer (rv (.pointer (.mk (.composite 0) { const := true } none))) cst false [])
    (qt (.pointer sQT)) [.val (.ptr (.addr 2)) []]

theorem qual_cast_no_step : ¬ ∃ r' m', Red ctxCA (castCS true) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc =>
    cases hc with
    | ptrToPtr hdst hal =>
      cases hdst
      rcases hal with hv | hv | hal
      · cases hv
      · exact absurd hv (by decide)
      have := hal (fun _ => 8) ⟨⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
      fun _ _ _ h => (nomatch h)⟩
      exact absurd this (by decide)
    | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]
  | convEnumFlt _ hs => cases hs

theorem qual_implicit_step : Red ctxCA (castCS false) Mem.empty.bumpAmb (.val (.ptr (.addr 2)) []) Mem.empty.bumpAmb :=
  .convQualImplicit rfl

theorem red_struct_conv_step : Red ctxCA (castS 4) Mem.empty.bumpAmb (.val (.ptr (.addr 4)) []) Mem.empty.bumpAmb :=
  .conv struct_conv_ok

/-! ### Static initialisers and another unit's completion -/

/-- A redex in `staticCtx LCA 1`, the context `StaticExprUB` gives a
static initialiser of unit 1 (constructed here, not reached from a
typed initialiser), asks unit 1's table: the cast at
address 2 is undefined there (`_Alignas(4) static unsigned char raw[8];
static struct S *p = (struct S *)(raw + 2);`), at 4 it steps. -/
theorem static_struct_conv :
    RedWrong (staticCtx LCA 1) (castS 2) Mem.empty.bumpAmb ∧
      Red (staticCtx LCA 1) (castS 4) Mem.empty.bumpAmb (.val (.ptr (.addr 4)) []) Mem.empty.bumpAmb := by
  refine ⟨.inl ⟨⟨by simp [RExpr.done], by simp only [NodeInSlice, ConvInSlice]; exact ⟨⟨_, rfl⟩, _, rfl⟩⟩, ?_⟩,
    .conv struct_conv_ok⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact struct_conv_ub _ _ hc
  | convEnumFlt _ hs => cases hs

/-- `struct S;`, incomplete: the same tag as `compS`. -/
def compSInc : Composite := { compI with tag := some "S" }

/-- The incomplete entry is compatible with the completion (C17 6.2.7p1:
same tag and kind; `CompMatch` asks no more of an incomplete entry). -/
theorem compSInc_match (R : Nat → Nat → Bool) (E : EnumCmp) : CompMatch R E compSInc compS :=
  ⟨rfl, rfl, fun h => absurd h (by decide)⟩

/-- A unit 0 in which entry 0 is `struct S`, incomplete, linked with
`unitCA`, whose entry 0 completes it (alignment 4; `compSInc_match`):
the cast in unit 0 asks alignment 1 and steps at address 2; in unit 1 it
has none. Each unit is judged by its own table (C-SEMANTICS *Incomplete
pointees*), not by a compatible completion elsewhere. -/
def unitInc : Program := { unitCA with composites := #[compSInc] }
def LInc : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitInc, unitCA] }

theorem incomplete_linked_conv :
    Red ⟨LInc, Act.start 0 default default⟩ (castS 2) Mem.empty.bumpAmb (.val (.ptr (.addr 2)) []) Mem.empty.bumpAmb ∧
      ¬ ∃ r' m', Red ⟨LInc, Act.start 1 default default⟩ (castS 2) Mem.empty.bumpAmb r' m' := by
  refine ⟨.conv (.ptrToPtr rfl (.inr (.inr fun _ _ => by simp only [Mem.norm, Mem.locOf, Ptr.loc]; decide))), ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact struct_conv_ub _ _ hc
  | convEnumFlt _ hs => cases hs

end VerifiedCC.C.SemTestsConvAlign
