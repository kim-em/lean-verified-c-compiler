/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.LowRTy
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.Rel
import VerifiedCC.Proof.Lower.Stmt

/-!
# The lowered result of `return e` has the function's result type

`FullR.ret` asks the lowered result `r` of `return e` to have the
function's lowered result type (`RetR`), which `MS.ret` needs of the
returned value (`RetVal`). It holds when the expression starts
(`retR_start`): `Typed`'s check of `return e`, kept by the typing
invariant (`TypedC`) while `e` is unevaluated, gives `RetR` of the
lowered `e` and the lowered function's result type, by the result type
of a lowered expression (`lowR_valOkAt`, `LowRTy.lean`) and of a lowered
function type (`sigOf?_retAt`). With the floats slice, `Typed` asks `e`
for the function's slice or floating type (`sameVal`), and the result
type is that of `lowR_valOkTAt` and `sigOf?_ret_of`. The signature of the
definition's source type (`sigOf?` of `Slice.defType`, from `func_inv`;
`sigOf?_notComp`) first rules out a structure result,
so the other disjunct of `Typed`'s check, `Typed.retMem`, is not met.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- A typed `return e;` whose value is no structure or union is of a
function whose result is none either: for a `.composite` result,
`Typed.retMem` (`typed_retMem_of_comp`) asks the value of the result's
type (`retMem_shape`). So the lowering of `return e` by
`LowSAt.retSome` is of a function whose result is not returned in
memory. -/
theorem ret_notComp_of_val {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vo am mem : Bool}
    (h : Typed.stmt Y ret (.ret (some e)) fl false vo am false mem = true) (he : ∀ k, e.ty.ty ≠ .composite k) :
    ∀ k, ret.ty ≠ .composite k := by
  intro k hk
  obtain ⟨_, _, _, _, _, _, _, ty, _, _, rfl, -, -, hty⟩ := retMem_shape (typed_retMem_of_comp h hk)
  exact he k (hty.trans hk)

/-- **`return e` as it starts**, at the flag `fl`: the lowered result of
`e` is one (the function's result type is not `void`), of the lowered
function's result type. Without the floats slice,
`Typed` asks the result's slice type to be the function's; with it, the
result's slice and floating types (`sameVal`), so the lowered result is
the scalar or floating type of the function's result (`lowR_valOkTAt`). -/
theorem retR_start {am : Bool} {vo : Bool} {ps : List Program} {us : List Lc.Unit} {P : Program} {a : C.Act} {a' : Lc.Act} {X : SCtx}
    {fl : Bool} {e : Ast.Expr} {k : C.Cont} {stk : List C.Frame} {m : C.Mem} {n : Nat} {code : List St}
    {r : Option AExpr} {n₁ : Nat} {mem : Bool} (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hinv : TInvAt ps ⟨fl, vo, false, am, mem⟩ (.expr (.src e) .ret k a stk m)) (hnc : ∀ k, e.ty.ty ≠ .composite k)
    (hl : LowRAt X.E fl e n code r n₁) :
    RetR r a'.fn.sig.ret ∧ r.isSome := by
  have hinv' : ExprTAt ps ⟨fl, vo, false, am, mem⟩ (.src e) .ret k a := by
    cases mem with
    | false =>
      rcases hinv.1 with h | ⟨h, -⟩
      · exact h
      · cases h
    | true =>
      rcases hinv.1 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · cases h
      · rcases h with h | ⟨_, h⟩ <;> cases h
  obtain ⟨P₀, hP₀, _, hc, -⟩ := hinv'
  have hPP : P = P₀ := Option.some.inj (hA.prog.symm.trans hP₀)
  subst hPP
  have h := hc e rfl
  have hT : X.E.T = Target.x86_64_linux := by rw [hX]; rfl
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hX]; rfl
  have hRet : ∀ k, a.fn.type.ret.ty ≠ .composite k := ret_notComp_of_val h hnc
  have hrm : C.retInMem Target.x86_64_linux P.composites P.enums a.fn.type.ret.ty = false := C.retInMem_of_notComp hRet
  cases fl with
  | false =>
    -- `Typed.stmt`'s equations unfold at a constructor flag only.
    have h' : Typed.expr (actY P a) e false false vo am = true ∧
        (Slice.QualType.sliceAt? P.enums vo a.fn.type.ret).isSome = true ∧
        Typed.tyOf P.enums e vo = Slice.QualType.sliceAt? P.enums vo a.fn.type.ret := by
      cases vo <;> cases mem <;> (simp only [Typed.stmt, C.typed_retMem_of_notComp hRet, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1.1, h.1.2, h.2⟩)
    obtain ⟨he, hs, hty⟩ := h'
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
    have hsig := sigOf?_retAt (vo := vo) (func_inv hA.fn hrm).2.1 (by rw [Frontend.Slice.defType_ret]; exact hτ)
    have hty' : Slice.QualType.sliceAt? P.enums vo e.ty = some τ := (tyOf_eq (es := P.enums) e vo).symm.trans (hty.trans hτ)
    obtain ⟨v, rfl, hv⟩ := lowR_valOkAt hT hE e hl he τ hty'
    rw [hsig]; exact ⟨congrArg some hv, rfl⟩
  | true =>
    have h' : Typed.expr (actY P a) e true false vo am = true ∧
        ((Slice.QualType.sliceAt? P.enums vo a.fn.type.ret).isSome = true ∨ (Slice.QualType.flt? a.fn.type.ret).isSome = true) ∧
        Slice.QualType.sliceAt? P.enums vo e.ty = Slice.QualType.sliceAt? P.enums vo a.fn.type.ret ∧
        Slice.QualType.flt? e.ty = Slice.QualType.flt? a.fn.type.ret := by
      cases vo <;> cases mem <;>
        (simp only [Typed.stmt, C.typed_retMem_of_notComp hRet, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true,
          Typed.sameVal, beq_iff_eq, fltKind_beq] at h; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩)
    obtain ⟨he, hs, hsl, hfl⟩ := h'
    have hsl' : Slice.QualType.sliceAt? P.enums vo a.fn.type.ret = Slice.QualType.sliceAt? P.enums vo e.ty := hsl.symm
    have hok := valOkTAt_congr hsl' hfl.symm (lowR_valOkTAt hT hE e hl he)
    have hsig := sigOf?_ret_of (func_inv hA.fn hrm).2.1
    rcases hs with hs | hs
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      have hτ' : Slice.QualType.sliceAt? P.enums vo a.fn.type.ret = some τ := hτ
      have hv : a.fn.type.ret.ty ≠ .void := fun hv => by rw [sliceAt_voidTy hv] at hτ'; cases hτ'
      obtain ⟨v, rfl, hv1⟩ := hok.1 τ hτ'
      rw [hsig (by rw [Frontend.Slice.defType_ret]; exact hv), Frontend.Slice.defType_ret, styOf?_sliceAtFl hτ', ← hv1]
      exact ⟨rfl, rfl⟩
    · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hs
      have hv : a.fn.type.ret.ty ≠ .void := by rw [flt?_ty hκ]; simp
      obtain ⟨v, rfl, hv1⟩ := hok.2 κ hκ
      rw [hsig (by rw [Frontend.Slice.defType_ret]; exact hv), Frontend.Slice.defType_ret, hv1]; exact ⟨rfl, rfl⟩

end VerifiedCC.Proof.Lower
