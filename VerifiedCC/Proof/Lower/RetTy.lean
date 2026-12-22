/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.LowRTy
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.Rel

/-!
# The lowered result of `return e` has the function's result type

`FullR.ret` asks the lowered result `r` of `return e` to have the
function's lowered result type (`RetR`), which `MS.ret` needs of the
returned value (`RetVal`). It holds when the expression starts
(`retR_start`): `Typed`'s check of `return e`, kept by the typing
invariant (`TypedC`) while `e` is unevaluated, gives `RetR` of the
lowered `e` and the lowered function's result type, by the result type
of a lowered expression (`lowR_valOk`, `LowRTy.lean`) and of a lowered
function type (`sigOf?_ret`). With the floats slice, `Typed` asks `e`
for the function's slice or floating type (`sameVal`), and the result
type is that of `lowR_valOkT` and `sigOf?_ret_of`. The signature of the
definition's source type (`sigOf?` of `Slice.defType`, from `func_inv`;
`sigOf?_notComp`) first rules out a structure result,
so the other disjunct of `Typed`'s check, `Typed.retMem`, is not met.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- **`return e` as it starts**, at the flag `fl`: the lowered result of
`e` is one (the function's result type is not `void`), of the lowered
function's result type. Without the floats slice,
`Typed` asks the result's slice type to be the function's; with it, the
result's slice and floating types (`sameVal`), so the lowered result is
the scalar or floating type of the function's result (`lowR_valOkT`). -/
-- vol := false: generalised by c-2a-iii-2 M3
theorem retR_start {ps : List Program} {us : List Lc.Unit} {P : Program} {a : C.Act} {a' : Lc.Act} {X : SCtx}
    {fl : Bool} {e : Ast.Expr} {k : C.Cont} {stk : List C.Frame} {m : C.Mem} {n : Nat} {code : List St}
    {r : Option AExpr} {n₁ : Nat} (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hinv : TInvAt ps fl false (.expr (.src e) .ret k a stk m)) (hl : LowRAt X.E fl e n code r n₁) :
    RetR r a'.fn.sig.ret ∧ r.isSome := by
  have hinv' : ExprTAt ps fl false (.src e) .ret k a := by
    rcases hinv.1 with h | ⟨h, -⟩
    · exact h
    · cases h
  obtain ⟨_, _, _, hc, -⟩ := hinv'
  have h := hc e rfl
  have hT : X.E.T = Target.x86_64_linux := by rw [hX]; rfl
  have hRet : ∀ k, a.fn.type.ret.ty ≠ .composite k := by
    have := sigOf?_notComp (func_inv hA.fn).2.1; rwa [Frontend.Slice.defType_ret] at this
  cases fl with
  | false =>
    simp only [Typed.stmt, C.typed_retMem_of_notComp hRet, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨he, hs⟩, hty⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    have hsig := sigOf?_ret (func_inv hA.fn).2.1 (by rw [Frontend.Slice.defType_ret]; exact hτ)
    obtain ⟨v, rfl, hv⟩ := lowR_valOk hT e hl he τ (hty.trans hτ)
    rw [hsig]; exact ⟨congrArg some hv, rfl⟩
  | true =>
    simp only [Typed.stmt, C.typed_retMem_of_notComp hRet, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
      Typed.sameVal, beq_iff_eq, fltKind_beq] at h
    obtain ⟨⟨he, hs⟩, hsl, hfl⟩ := h
    have hok := valOkT_congr hsl.symm hfl.symm (lowR_valOkT hT e hl he)
    have hsig := sigOf?_ret_of (func_inv hA.fn).2.1
    rcases hs with hs | hs
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      have hv : a.fn.type.ret.ty ≠ .void := fun hv => by rw [slice_voidTy hv] at hτ; cases hτ
      obtain ⟨v, rfl, hv1⟩ := hok.1 τ hτ
      rw [hsig (by rw [Frontend.Slice.defType_ret]; exact hv), Frontend.Slice.defType_ret, styOf?_sliceFl hτ, ← hv1]; exact ⟨rfl, rfl⟩
    · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hs
      have hv : a.fn.type.ret.ty ≠ .void := by rw [flt?_ty hκ]; simp
      obtain ⟨v, rfl, hv1⟩ := hok.2 κ hκ
      rw [hsig (by rw [Frontend.Slice.defType_ret]; exact hv), Frontend.Slice.defType_ret, hv1]; exact ⟨rfl, rfl⟩

end VerifiedCC.Proof.Lower
