/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolWhole
import VerifiedCC.Proof.Iface.Mx

/-!
# Tests of `VolWhole`: an object whose type `C.hasVolatile` is volatile throughout

The lemmas' premises hold of concrete types, and their conclusions agree
with `volRanges` computed:

* `volatile int`, `volatile int[3]` (the frontend keeps an array's
  qualifier on its elements) and `volatile int[2][3]`: `hasVolatile`
  and an object size hold (`decide`), so `volRanges_whole` gives all
  their bytes; for the two arrays the ranges computed by `decide` are
  all the bytes too; for each of the three, every bit of the last byte
  is volatile in the typed blocks' sense (`C.VolatileAt`, by
  `volatileAt_of_coversB`, its coverage decided);
* the control `int[3]`: no volatile part, and no volatile bytes;
* `hasVolatile_of_compat`: `volatile int[]` is compatible with
  `volatile int[3]` (C17 6.7.6.2p6), and has a volatile part, which the
  lemma gives from `volatile int[3]`'s; `int[3]` is not compatible with
  `volatile int[3]` (6.7.3p11, 6.7.6.2p6).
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

theorem vInt_whole : volRanges T #[] #[] 4 vInt = wholeRange 4 := volRanges_whole (by decide) (by decide)
theorem vArr_whole : volRanges T #[] #[] 12 vArr = wholeRange 12 := volRanges_whole (by decide) (by decide)
theorem vArr2_whole : volRanges T #[] #[] 24 vArr2 = wholeRange 24 := volRanges_whole (by decide) (by decide)

/-- The computed ranges are all the bytes. -/
theorem vArr_computed : volRanges T #[] #[] 12 vArr = [(0, 12)] ∧ volRanges T #[] #[] 24 vArr2 = [(0, 24)] := by decide

/-- Each of the three as a declared type, with no composites or enumerations. -/
def objOf (t : QualType) : ObjType := ⟨T, 0, #[], #[], t⟩

/-- The last byte of each is volatile, every bit of it (`C.VolatileAt`). -/
theorem vInt_last {k : Nat} (hk : k < 8) : VolatileAt (objOf vInt) 4 3 k :=
  volatileAt_of_coversB (by decide) (by decide) (by decide) (by decide) hk
theorem vArr_last {k : Nat} (hk : k < 8) : VolatileAt (objOf vArr) 12 11 k :=
  volatileAt_of_coversB (by decide) (by decide) (by decide) (by decide) hk
theorem vArr2_last {k : Nat} (hk : k < 8) : VolatileAt (objOf vArr2) 24 23 k :=
  volatileAt_of_coversB (by decide) (by decide) (by decide) (by decide) hk

/-- The control has no volatile part and no volatile bytes. -/
theorem pArr_none : hasVolatile pArr = false ∧ volRanges T #[] #[] 12 pArr = [] := by decide

/-- A declaration compatible with `volatile int[3]` has a volatile part. -/
theorem compat_vArr (b : QualType) (hq : vArr.quals.volatile = b.quals.volatile)
    (ht : tyCompatIn (fun _ _ => true) anyE vArr.ty b.ty = true) : hasVolatile b = true :=
  hasVolatile_of_compat hq ht (by decide)

/-- `volatile int[]`. -/
def vInc : QualType := ⟨.array vInt .incomplete, {}, none⟩

/-- `volatile int[]` is compatible with `volatile int[3]`, so it has a volatile part. -/
theorem compat_vInc : tyCompatIn (fun _ _ => true) anyE vArr.ty vInc.ty = true ∧ hasVolatile vInc = true :=
  have ht : tyCompatIn (fun _ _ => true) anyE vArr.ty vInc.ty = true := by decide
  ⟨ht, compat_vArr vInc rfl ht⟩

/-- `int[3]` is not compatible with `volatile int[3]`. -/
theorem compat_pArr : tyCompatIn (fun _ _ => true) anyE vArr.ty pArr.ty = false := by decide

/-- A fixture of `tests/lean/VolsTests.lean`'s dependency check: a
declaration of an imported module that uses `Proof.Iface.vols_of` in an
`opaque` body only, so that the check's walk is shown to read the bodies
of imported opaque declarations. -/
opaque hidesVolsOf : Nat := let _h := @Proof.Iface.vols_of; 0

end VerifiedCC.Proof.Lower.VolWholeTests
