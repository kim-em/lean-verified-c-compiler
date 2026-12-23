/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.PBody
import TrackerTheorems.Logic.Params
import TrackerTheorems.Common

/-!
# Facts about `hanoi`'s definition

The x86-64 layout of `int` and `unsigned long long`, and the integer
conversions `hanoi`'s expressions use. Its parameters are in `Body.lean`,
its activation and entry memory in `Frame.lean`.
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem intTy_tInt : intTy tInt = true := rfl
theorem intTy_tULL : intTy tULL = true := rfl

/-! ### The x86-64 layout -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_int {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tInt = some (.int 4 true, 4) := by rw [hT]; rfl
theorem size_int {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .int) = some 4 := by rw [hT]; rfl
theorem signed_int : L.target.isSigned .int = true := by rw [hT]; rfl
theorem width_int : L.target.intWidth .int = 32 := by rw [hT]; rfl

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x :=
  convInt_signed (by decide) (signed_int hT) (by rw [width_int hT]; decide) (by rw [width_int hT]; simpa using h0)
    (by rw [width_int hT]; simpa using h1)

end

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_ull {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tULL = some (.int 8 false, 8) := by rw [hT]; rfl
theorem size_ull {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .ullong) = some 8 := by rw [hT]; rfl
theorem signed_ull : L.target.isSigned .ullong = false := by rw [hT]; rfl
theorem width_ull : L.target.intWidth .ullong = 64 := by rw [hT]; rfl
theorem scalar_int {es : Array LeanCFrontend.Ast.EnumInfo} : scalarSize L.target es (.int .int) = some 4 := by rw [hT]; rfl

theorem convInt_ull {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ullong x = x :=
  convInt_unsigned (by decide) (signed_ull hT) h0 (by rw [width_ull hT]; exact h1)
end

end TrackerTheorems.Hanoi
