/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR4
import VerifiedCC.C.SemTestsEnumFloat

/-!
# Regression tests of the C semantics: comparisons of pointers that differ in qualifiers (#406)

When the two pointer operands of a comparison have different types, the
frontend converts the right one to the left one's type (C17 6.5.8p2,
6.5.9p2), an implicit pointer-to-pointer conversion (`cst = false`) that
may remove a qualifier of the pointed-to type. Such a conversion keeps
the value with no alignment check (`Red.convQualImplicit`, `qualsOnly`).
The tests are of the conversion step, on a pointer at address 1 that a
foreign caller may pass (`OfAbi.ptr`; SemTestsR4 `qual_conv_misaligned_ok`),
with any footprint; the comparison itself (`Red.ptrEq`, `Red.ptrRel`) has
no alignment premise. tests/lean/VoidPtrTests.lean checks that the
frontend tags these conversions so (`retPtp`).

* the conversions of the four cases of #406: `eq1_conv`, `eq2_conv`,
  `eq3_conv`, `eq4_conv`;
* a cast that removes a qualifier has no step: `cast_drop_no_step`
  (SemTestsR4 `qual_conv_drop_ub`);
* an implicit conversion that changes the type, or between pointees of
  different GNU alignments, is not `Red.convQualImplicit`'s, so has no
  step at address 1: `implicit_other_type_no_step`,
  `implicit_align_no_step`.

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

/-- The conversion node by kind `pointerToPointer`, implicit (`cst =
false`) or a cast (`cst = true`), of an operand of type `src` evaluated
to the misaligned pointer at address 1 with footprint `fp`. -/
def ptp (cst : Bool) (src dst : CType) (fp : List Touch := []) : RExpr :=
  .op (.conv .pointerToPointer (rv src) cst false) (qt dst) [.val (.ptr (.addr 1)) fp]

/-! ### The four cases of #406 -/

/-- `int eq1(int *p, const int *q) { return p == q; }`: `q` converts to
`int *`, removing `const`. -/
theorem eq1_conv (m : Mem) (fp : List Touch) :
    Red ctxE (ptp false (.pointer cIntQT) (.pointer intTy) fp) m (.val (.ptr (.addr 1)) fp) m :=
  .convQualImplicit rfl

/-- `int eq2(const int *q, int *p) { return q == p; }`: `p` converts to
`const int *`. -/
theorem eq2_conv (m : Mem) (fp : List Touch) :
    Red ctxE (ptp false (.pointer intTy) (.pointer cIntQT) fp) m (.val (.ptr (.addr 1)) fp) m :=
  .convQualImplicit rfl

/-- `int eq3(void **p, void *const *q) { return p == q; }`: `q` converts
to `void **`, removing `const`. -/
theorem eq3_conv (m : Mem) (fp : List Touch) :
    Red ctxE (ptp false (.pointer cvpQT) (.pointer vpQT) fp) m (.val (.ptr (.addr 1)) fp) m :=
  .convQualImplicit rfl

/-- `int eq4(void *const *q, void **p) { return q == p; }`: `p` converts
to `void *const *`. -/
theorem eq4_conv (m : Mem) (fp : List Touch) :
    Red ctxE (ptp false (.pointer vpQT) (.pointer cvpQT) fp) m (.val (.ptr (.addr 1)) fp) m :=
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

end VerifiedCC.C.SemTestsQualCmp
