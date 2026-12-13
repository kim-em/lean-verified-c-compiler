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
(`retR_start`): `Typed1`'s check of `return e`, kept by the typing
invariant (`TypedC`) while `e` is unevaluated, gives `RetR` of the
lowered `e` and the lowered function's result type, by the result type
of a lowered expression (`lowR_valOk`, `LowRTy.lean`) and of a lowered
function type (`sigOf?_ret`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice1 (Ty)

/-- **`return e` as it starts**: the lowered result of `e` has the
lowered function's result type. -/
theorem retR_start {ps : List Program} {us : List Lc.Unit} {P : Program} {a : C.Act} {a' : Lc.Act} {X : SCtx}
    {e : Ast.Expr} {k : C.Cont} {stk : List C.Frame} {m : C.Mem} {n : Nat} {code : List St} {r : Option AExpr}
    {n₁ : Nat} (hA : ActR ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hinv : TInv ps (.expr (.src e) .ret k a stk m)) (hl : LowR X.E e n code r n₁) : RetR r a'.fn.sig.ret := by
  obtain ⟨⟨_, _, _, hc, -⟩, -⟩ := hinv
  have h := hc e rfl
  simp only [Typed1.stmt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨he, hs⟩, hty⟩ := h
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
  have hsig := sigOf?_ret (func_inv hA.fn).2.1 hτ
  have hT : X.E.T = Target.x86_64_linux := by rw [hX]; rfl
  obtain ⟨v, rfl, hv⟩ := lowR_valOk hT e hl he τ (hty.trans hτ)
  rw [hsig]; exact congrArg some hv

end VerifiedCC.Proof.Lower
