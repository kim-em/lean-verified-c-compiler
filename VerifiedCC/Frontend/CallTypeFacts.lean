/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# Facts about `Slice.callType`

The type a call passes its arguments as (the varargs calls slice): its
result, prototype and named parameters are the call's type's, and it is
the call's type when that is prototyped and not variadic; it is always
prototyped.
-/

namespace VerifiedCC.Frontend

section
open LeanCFrontend LeanCFrontend.Ast

/-! ### The type a call passes its arguments as (`Slice.callType`) -/

@[simp] theorem Slice.callType_ret (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).ret = fty.ret := by
  unfold Slice.callType; split <;> rfl

@[simp] theorem Slice.callType_prototyped (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).prototyped = true := by
  unfold Slice.callType; split
  · rfl
  · rename_i h; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h; exact h.2

theorem Slice.callType_of_not_variadic {fty : FunType} (h : fty.variadic = false) (hp : fty.prototyped = true)
    (args : Array Expr) : Slice.callType fty args = fty := by
  simp [Slice.callType, h, hp]

/-! ### The type a definition is entered at (`Slice.defType`) -/

@[simp] theorem Slice.defType_variadic (f : FunctionDecl) (b : FunctionBody) :
    (Slice.defType f b).variadic = f.type.variadic := by
  unfold Slice.defType; split <;> rfl

@[simp] theorem Slice.defType_ret (f : FunctionDecl) (b : FunctionBody) :
    (Slice.defType f b).ret = f.type.ret := by
  unfold Slice.defType; split <;> rfl

@[simp] theorem Slice.defType_prototyped (f : FunctionDecl) (b : FunctionBody) :
    (Slice.defType f b).prototyped = true := by
  unfold Slice.defType; split
  · assumption
  · rfl

theorem Slice.defType_of_prototyped {f : FunctionDecl} (h : f.type.prototyped = true) (b : FunctionBody) :
    Slice.defType f b = f.type := by
  simp [Slice.defType, h]
end


end VerifiedCC.Frontend
