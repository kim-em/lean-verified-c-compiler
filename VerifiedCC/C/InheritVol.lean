/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# The inherited volatile qualifier of an initialisation step

`C.inheritVol` is the declared type of the subobject unless
`C.inheritsVol` holds: the subobject is volatile only through an
enclosing object (`C.volAbove`) and is not complex or `nullptr_t`,
which keep their declared type. So it is the declared type at the empty
path and wherever no enclosing object is volatile.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

theorem inheritVol_of {cs : Array Composite} {ty : QualType} {path : List SubobjectStep} {sty : QualType}
    (h : inheritsVol cs ty path sty = false) : inheritVol cs ty path sty = sty := by
  simp [inheritVol, h]

theorem inheritsVol_of_volAbove {cs : Array Composite} {ty : QualType} {path : List SubobjectStep} {sty : QualType}
    (h : volAbove cs ty path = false) : inheritsVol cs ty path sty = false := by
  simp [inheritsVol, h]

theorem inheritVol_of_volAbove {cs : Array Composite} {ty : QualType} {path : List SubobjectStep} {sty : QualType}
    (h : volAbove cs ty path = false) : inheritVol cs ty path sty = sty :=
  inheritVol_of (inheritsVol_of_volAbove h)

@[simp] theorem volAbove_nil (cs : Array Composite) (ty : QualType) : volAbove cs ty [] = false := by
  simp [volAbove]

@[simp] theorem inheritVol_nil (cs : Array Composite) (ty sty : QualType) : inheritVol cs ty [] sty = sty :=
  inheritVol_of_volAbove (volAbove_nil cs ty)

/-- The volatile qualifier is the only change. -/
theorem inheritVol_ty (cs : Array Composite) (ty : QualType) (path : List SubobjectStep) (sty : QualType) :
    (inheritVol cs ty path sty).ty = sty.ty := by
  unfold inheritVol; split <;> rfl

/-- An object with a volatile enclosing object along a path has a
volatile part (`VolPart`): so a compound literal's store or zero step
inside a volatile object (`Red.litStore`, `Red.litZero`,
`Red.litZeroAgg`, whose `volAbove` premise refuses it) is never reached
from `Red.litStart` or `Red.litStartAgg`, which refuse a literal with a
volatile part. -/
theorem volPart_of_volAbove (cs : Array Composite) :
    ∀ (path : List SubobjectStep) (ty : QualType), volAbove cs ty path = true → VolPart cs ty
  | [], _, h => by simp [volAbove] at h
  | s :: rest, ⟨t, q, w⟩, h => by
    by_cases hq : q.volatile = true
    · exact .qual hq
    · have hq' : q.volatile = false := by simpa using hq
      cases s with
      | element j =>
        cases t with
        | array e n =>
          simp only [volAbove, hq', Bool.false_or] at h
          exact .elem (volPart_of_volAbove cs rest e h)
        | _ => simp [volAbove, hq'] at h
      | member c' i =>
        cases t with
        | composite c =>
          simp only [volAbove, hq', Bool.false_or] at h
          split at h
          · exact .member (by assumption) (volPart_of_volAbove cs rest _ h)
          · cases h
        | _ => simp [volAbove, hq'] at h

end VerifiedCC.C
