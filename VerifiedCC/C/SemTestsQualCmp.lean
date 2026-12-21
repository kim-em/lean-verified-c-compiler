/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsEnumFloat

/-!
# Regression tests of the C semantics: comparisons of pointers that differ in qualifiers (#406)

C17 permits the comparison of pointers to qualified or unqualified
versions of compatible types (6.5.8p2, 6.5.9p2). When the two pointer
operands have different types, the frontend converts the right one to
the left one's type (LeanCFrontend Elab/Expr.lean:889), an implicit
pointer-to-pointer conversion (`cst = false`).
When the pointees have the same unqualified type and GNU alignment
(`qualsOnly`) it may remove a qualifier, and it keeps the value with no
alignment check (`Red.convQualImplicit`). The positive tests are of the
conversion step, for any pointer (a foreign caller may pass a misaligned
one, `OfAbi.ptr`; SemTestsR4 `qual_conv_misaligned_ok`) and footprint;
the comparison itself (`Red.ptrEq`, `Red.ptrRel`) has no alignment
premise. tests/lean/VoidPtrTests.lean checks the frontend's tags of these
conversions (`retPtp`).

* the conversions of the four cases of #406: `eq1_conv`, `eq2_conv`,
  `eq3_conv`, `eq4_conv`; a `restrict` removed: `restrict_conv`; one
  removed and one added: `add_remove_conv`; the same nonzero GNU
  alignment: `same_align_conv`;
* the cast `(int *)q` of a `const int *q` at address 1 has no step
  (`cast_drop_no_step`: `Conv.ptrToPtr` checks it, SemTestsR4
  `qual_conv_drop_ub`);
* the implicit conversions of `int *` at address 1 to `const unsigned *`
  (another type) and to `const A *` for an `aligned(16)` typedef `A`
  are not `Red.convQualImplicit`'s, and `Conv.ptrToPtr` refuses them:
  `implicit_other_type_no_step`, `implicit_align_no_step`; nor is the
  one of `int **` to `const int **`, a qualifier one level deeper:
  `implicit_inner_qual_no_step`.

`scripts/mutation_check.py` checks that the tests reject their
mutations (docs/design/MUTATIONS.md, *Comparisons of pointers that
differ in qualifiers*).
-/

namespace VerifiedCC.C.SemTestsQualCmp

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsEnumFloat (ctxE rv qt)
open VerifiedCC.C.SemTestsR4 (cIntQT cUIntQT cA16QT)
open VerifiedCC.C.SemTests (intTy)

/-- `void *`, and `void *const`, the pointee of `void *const *`. -/
def vpQT : QualType := .mk (.pointer (.mk .void {} none)) {} none
def cvpQT : QualType := .mk (.pointer (.mk .void {} none)) { const := true } none
/-- `int *`, and `int *restrict`, the pointee of `int *restrict *`. -/
def intPQT : QualType := .mk (.pointer intTy) {} none
def rIntPQT : QualType := .mk (.pointer intTy) { restrict := true } none
/-- `int *const`, and `const int *`'s pointer type `const int *` as a pointee
(of `const int **`). -/
def cIntPQT : QualType := .mk (.pointer intTy) { const := true } none
def pcIntQT : QualType := .mk (.pointer cIntQT) {} none
/-- `A` for `typedef int A __attribute__((aligned(16)))`. -/
def a16QT : QualType := .mk (.int .int) { align := 16 } none

/-- The conversion node by kind `pointerToPointer`, implicit (`cst =
false`) or a cast (`cst = true`), of an operand of type `src` evaluated
to the pointer `p` (by default the misaligned address 1) with footprint
`fp`. -/
def ptp (cst : Bool) (src dst : CType) (fp : List Touch := []) (p : Ptr := .addr 1) : RExpr :=
  .op (.conv .pointerToPointer (rv src) cst false []) (qt dst) [.val (.ptr p) fp]

/-! ### The four cases of #406 -/

/-- `int eq1(int *p, const int *q) { return p == q; }`: `q` converts to
`int *`, removing `const`. -/
theorem eq1_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer cIntQT) (.pointer intTy) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-- `int eq2(const int *q, int *p) { return q == p; }`: `p` converts to
`const int *`. -/
theorem eq2_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer intTy) (.pointer cIntQT) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-- `int eq3(void **p, void *const *q) { return p == q; }`: `q` converts
to `void **`, removing `const`. -/
theorem eq3_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer cvpQT) (.pointer vpQT) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-- `int eq4(void *const *q, void **p) { return q == p; }`: `p` converts
to `void *const *`. -/
theorem eq4_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer vpQT) (.pointer cvpQT) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-- `int f(int **p, int *restrict *q) { return p == q; }`: `q` converts
to `int **`, removing only `restrict` (C17 6.7.3p2). -/
theorem restrict_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer rIntPQT) (.pointer intPQT) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-- `int f(int *const *p, int *restrict *q) { return p != q; }`: `q`
converts to `int *const *`, removing `restrict` and adding `const`. -/
theorem add_remove_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer rIntPQT) (.pointer cIntPQT) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-- `const A *` to `A *` for `typedef int A __attribute__((aligned(16)))`:
the same nonzero GNU alignment. -/
theorem same_align_conv (m : Mem) (fp : List Touch) (p : Ptr) :
    Red ctxE (ptp false (.pointer cA16QT) (.pointer a16QT) fp p) m (.val (.ptr p) fp) m :=
  .convQualImplicit rfl

/-! ### Still checked -/

/-- `(int *)q` for the misaligned `const int *q`: a cast that removes a
qualifier is checked (C17 6.3.2.3p7), so it has no step. -/
theorem cast_drop_no_step :
    ¬ ∃ r' m', Red ctxE (ptp true (.pointer cIntQT) (.pointer intTy)) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact SemTestsR4.qual_conv_drop_ub _ _ hc
  | convEnumFlt _ hs => cases hs

/-- An implicit conversion of the misaligned `int *` to `const unsigned
*`, a different type: checked, so it has no step. -/
theorem implicit_other_type_no_step :
    ¬ ∃ r' m', Red ctxE (ptp false (.pointer intTy) (.pointer cUIntQT)) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact SemTestsR4.qual_conv_other_type_ub _ _ hc
  | convQualImplicit hq => exact absurd hq (by decide)
  | convEnumFlt _ hs => cases hs

/-- An implicit conversion of the misaligned `int *` to `const A *` for
`typedef int A __attribute__((aligned(16)))`, another GNU alignment, is
not `Red.convQualImplicit`'s, and `Conv.ptrToPtr` refuses address 1: no
step. -/
theorem implicit_align_no_step :
    ¬ ∃ r' m', Red ctxE (ptp false (.pointer intTy) (.pointer cA16QT)) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact SemTestsR4.qual_conv_align_ub _ _ hc
  | convQualImplicit hq => exact absurd hq (by decide)
  | convEnumFlt _ hs => cases hs

/-- `int **` at address 1 to `const int **`: the pointees `int *` and
`const int *` are different types (C17 6.7.6.1p2), and `Conv.ptrToPtr`
refuses address 1 for a pointer to a pointer. -/
theorem inner_qual_conv_ub (m' : Mem) (v : Val) :
    ¬ Conv ctxE.L.target (ctxE.L.prog ctxE.act.unit) Mem.empty.bumpAmb .pointerToPointer (.pointer intPQT) (.pointer pcIntQT)
      (.ptr (.addr 1)) m' v := by
  intro h
  cases h with
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) ⟨⟨fun _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h), fun _ h => (nomatch h)⟩,
      fun _ _ _ h => (nomatch h)⟩
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | fltToWide hk => rcases hk with h | h <;> cases h
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- ... so the implicit conversion has no step: `qualsOnly` compares the
pointees' types with their inner qualifiers. -/
theorem implicit_inner_qual_no_step :
    ¬ ∃ r' m', Red ctxE (ptp false (.pointer intPQT) (.pointer pcIntQT)) Mem.empty.bumpAmb r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => exact inner_qual_conv_ub _ _ hc
  | convQualImplicit hq => exact absurd hq (by decide)
  | convEnumFlt _ hs => cases hs

end VerifiedCC.C.SemTestsQualCmp
