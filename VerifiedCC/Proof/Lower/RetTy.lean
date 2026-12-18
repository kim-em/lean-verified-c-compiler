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
type is that of `lowR_valOkT` and `sigOf?_ret_of`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- The lowered result type of a function type of a result other than
`void`, at either flag: the lowered type of its result type. -/
theorem sigOf?_ret_of {T : Target} {f : FunType} {sig : Sig} {fl : Bool} (h : sigOf? T f fl = some sig)
    (hv : f.ret.ty ≠ .void) : sig.ret = styOf? T f.ret.ty fl := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    cases hs : styOf? T f.ret.ty fl with
    | none => rw [hs] at h; cases h
    | some t => rw [hs] at h; cases h; rfl

/-- **`return e` as it starts**, at the flag `fl`: the lowered result of
`e` has the lowered function's result type. Without the floats slice,
`Typed` asks the result's slice type to be the function's; with it, the
result's slice and floating types (`sameVal`), so the lowered result is
the scalar or floating type of the function's result (`lowR_valOkT`). -/
theorem retR_start {ps : List Program} {us : List Lc.Unit} {P : Program} {a : C.Act} {a' : Lc.Act} {X : SCtx}
    {fl : Bool} {e : Ast.Expr} {k : C.Cont} {stk : List C.Frame} {m : C.Mem} {n : Nat} {code : List St}
    {r : Option AExpr} {n₁ : Nat} (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hinv : TInvAt ps fl (.expr (.src e) .ret k a stk m)) (hl : LowRAt X.E fl e n code r n₁) :
    RetR r a'.fn.sig.ret := by
  obtain ⟨⟨_, _, _, hc, -⟩, -⟩ := hinv
  have h := hc e rfl
  have hT : X.E.T = Target.x86_64_linux := by rw [hX]; rfl
  cases fl with
  | false =>
    simp only [Typed.stmt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨he, hs⟩, hty⟩ := h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    have hsig := sigOf?_ret (func_inv hA.fn).2.1 hτ
    obtain ⟨v, rfl, hv⟩ := lowR_valOk hT e hl he τ (hty.trans hτ)
    rw [hsig]; exact congrArg some hv
  | true =>
    simp only [Typed.stmt, Bool.and_eq_true, Bool.or_eq_true, Typed.sameVal, beq_iff_eq, fltKind_beq] at h
    obtain ⟨⟨he, hs⟩, hsl, hfl⟩ := h
    have hok := valOkT_congr hsl.symm hfl.symm (lowR_valOkT hT e hl he)
    have hsig := sigOf?_ret_of (func_inv hA.fn).2.1
    rcases hs with hs | hs
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      have hv : a.fn.type.ret.ty ≠ .void := fun hv => by rw [slice_voidTy hv] at hτ; cases hτ
      obtain ⟨v, rfl, hv1⟩ := hok.1 τ hτ
      rw [hsig hv, styOf?_sliceFl hτ, ← hv1]; rfl
    · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hs
      have hv : a.fn.type.ret.ty ≠ .void := by rw [flt?_ty hκ]; simp
      obtain ⟨v, rfl, hv1⟩ := hok.2 κ hκ
      rw [hsig hv, hv1]; rfl

end VerifiedCC.Proof.Lower
