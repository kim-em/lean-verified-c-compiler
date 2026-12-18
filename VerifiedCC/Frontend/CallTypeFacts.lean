/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# Facts about `Slice.callType`

The type a call passes its arguments as (the varargs calls slice): its
result, prototype and named parameters are the call's type's, and it is
the call's type when that is not variadic.
-/

namespace VerifiedCC.Frontend

section
open LeanCFrontend LeanCFrontend.Ast

/-! ### The type a call passes its arguments as (`Slice.callType`) -/

@[simp] theorem Slice.callType_ret (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).ret = fty.ret := by
  unfold Slice.callType; split <;> rfl

@[simp] theorem Slice.callType_prototyped (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).prototyped = fty.prototyped := by
  unfold Slice.callType; split <;> rfl

theorem Slice.callType_of_not_variadic {fty : FunType} (h : fty.variadic = false) (args : Array Expr) :
    Slice.callType fty args = fty := by
  simp [Slice.callType, h]

/-- The named parameters come first. -/
theorem Slice.callType_params (fty : FunType) (args : Array Expr) :
    fty.params <+: (Slice.callType fty args).params := by
  unfold Slice.callType; split
  · exact List.prefix_append _ _
  · exact List.prefix_refl _
end


end VerifiedCC.Frontend
