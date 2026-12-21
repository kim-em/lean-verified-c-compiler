/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolWhole

/-!
# Tests of `VolWhole`: an object with a volatile part is volatile throughout

The lemmas' premises hold of concrete types, and their conclusions agree
with `volRanges` computed:

* `volatile int`, `volatile int[3]` (the frontend keeps an array's
  qualifier on its elements) and `volatile int[2][3]`: `hasVolatile`
  and an object size hold (`decide`), so `volRanges_whole` gives all
  their bytes, which the computed ranges are too, and the last byte is a
  hit (`volHit_wholeRange`);
* the control `int[3]`: no volatile part, and no volatile bytes;
* `hasVolatile_of_compat`: an array of volatile elements is compatible
  only with one whose elements are volatile too.
-/

namespace VerifiedCC.Proof.Lower.VolWholeTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Proof.Lower.VolWhole

def vq : Quals := { volatile := true }

/-- `volatile int`. -/
def vInt : QualType := ⟨.int .int, vq, none⟩
/-- `volatile int[3]`, as the frontend gives it: the qualifier on the elements. -/
def vArr : QualType := ⟨.array vInt (.fixed 3), {}, none⟩
/-- `volatile int[2][3]`. -/
def vArr2 : QualType := ⟨.array vArr (.fixed 2), {}, none⟩
/-- `int[3]`, the control. -/
def pArr : QualType := ⟨.array ⟨.int .int, {}, none⟩ (.fixed 3), {}, none⟩

abbrev T : Target := Target.x86_64_linux

/-- An enumerated-type comparison relating everything (no enumerated type occurs). -/
def anyE : EnumCmp := ⟨fun _ _ => true, fun _ => none, fun _ => none⟩

theorem vInt_whole : volRanges T #[] 4 vInt = wholeRange 4 := volRanges_whole (by decide) (by decide)
theorem vArr_whole : volRanges T #[] 12 vArr = wholeRange 12 := volRanges_whole (by decide) (by decide)
theorem vArr2_whole : volRanges T #[] 24 vArr2 = wholeRange 24 := volRanges_whole (by decide) (by decide)

/-- The computed ranges are all the bytes. -/
theorem vArr_computed : volRanges T #[] 12 vArr = [(0, 12)] ∧ volRanges T #[] 24 vArr2 = [(0, 24)] := by decide

/-- The last byte of `volatile int[2][3]` is volatile. -/
theorem vArr2_last : VolHit (volRanges T #[] 24 vArr2) 23 1 := by
  rw [vArr2_whole]; exact volHit_wholeRange (by decide)

/-- The control has no volatile part and no volatile bytes. -/
theorem pArr_none : hasVolatile pArr = false ∧ volRanges T #[] 12 pArr = [] := by decide

/-- A declaration compatible with `volatile int[3]` has a volatile part. -/
theorem compat_vArr (b : QualType) (hq : vArr.quals.volatile = b.quals.volatile)
    (ht : tyCompatIn (fun _ _ => true) anyE vArr.ty b.ty = true) : hasVolatile b = true :=
  hasVolatile_of_compat hq ht (by decide)

/-- `int[3]` is not compatible with `volatile int[3]`. -/
theorem compat_pArr : tyCompatIn (fun _ _ => true) anyE vArr.ty pArr.ty = false := by decide

end VerifiedCC.Proof.Lower.VolWholeTests
