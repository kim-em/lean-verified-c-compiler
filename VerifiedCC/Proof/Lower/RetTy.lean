/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rvalue
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.Rel

/-!
# The lowered result of `return e` has the function's result type

`FullR.ret` asks the lowered result `r` of `return e` to have the
function's lowered result type (`RetR`), which `MS.ret` needs of the
returned value (`RetVal`). It holds when the expression starts:

* `lowR_valOk`: a lowered expression with the typing facts of `Typed1`
  has a result of the lowered type of its slice type (`ValOk`), by
  induction over `LowR` (on the expression: only `-`/`~`, arithmetic and
  the comma pass on an operand's result);
* `sigOf?_ret`: a function type's lowered result type is that of its
  slice result type;
* `retR_start`: `Typed1`'s check of `return e`, kept by the typing
  invariant (`TypedC`) while `e` is unevaluated, gives `RetR` of the
  lowered `e` and the lowered function's result type.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice1 (Ty)

/-- A result of the lowering's scalar type of `ty`. -/
theorem valOk_styOf {ty : QualType} {t : Sty} (h : styOf? Target.x86_64_linux ty.ty = some t) (x : Expr t) :
    ValOk ty (some ⟨t, x⟩) :=
  valOk_some fun τ hτ => by rw [styOf?_slice hτ] at h; cases h; rfl

theorem slice_voidTy {q : QualType} (h : q.ty = .void) : Slice1.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h
  simp [Slice1.QualType.slice?, Slice1.CType.slice?]

/-- The lowered result type of a function type, from its slice result
type. -/
theorem sigOf?_ret {f : FunType} {sig : Sig} {τ : Ty} (h : sigOf? Target.x86_64_linux f = some sig)
    (hτ : Slice1.QualType.slice? f.ret = some τ) : sig.ret = some (sty τ) := by
  have hs := styOf?_slice hτ
  obtain ⟨t, qs, w, hq, -, ht⟩ := slice_ty hτ
  have hv : f.ret.ty ≠ .void := by
    rw [hq]; rcases ctype_slice ht with ⟨rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [QualType.ty]
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? Target.x86_64_linux q.ty) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hvoid; exact absurd hvoid hv
    · rw [hs] at h; cases h; rfl

theorem valOk_int_of {ty : QualType} {e : Ast.Expr} {w s} {v : Expr (.int w s)} (hi : Typed1.isInt e = true)
    (h : ValOk e.ty (some ⟨.int w s, v⟩)) : w = .b32 ∧ s = true := by
  obtain ⟨_, hv, ht⟩ := h _ (int_of hi)
  cases hv; cases ht; exact ⟨rfl, rfl⟩

/-- **The result type of a lowered expression** of `Typed1` is the
lowered type of its slice type. -/
theorem lowR_valOk {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed1.Ctx} :
    ∀ (e : Ast.Expr) {n code r n'}, LowR X e n code r n' → Typed1.expr Y e = true → ValOk e.ty r
  | .mk node ty c l, n, code, r, n', h, ht => by
    simp only [Typed1.expr] at ht
    rw [hT] at h
    cases h with
    | intConst hs => exact valOk_styOf hs _
    | load _ hs _ => exact valOk_styOf hs _
    | arrayDecay _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | funDecay _ => simp [Typed1.node', Typed1.intConv] at ht
    | toVoid _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_none (slice_void ht.2)
    | nullPtr _ _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | nullKeep _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | ptrPtr _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | ptrToInt _ hs => exact valOk_styOf hs _
    | intToPtr _ => simp [Typed1.node', Typed1.intConv] at ht
    | convInt _ _ hs => exact valOk_styOf hs _
    | convPtr hk _ hs =>
      exact valOk_styOf hs _
    | @unary op k e _ _ _ _ _ w s v _ he _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht
      obtain ⟨rfl, rfl⟩ := valOk_int_of ht.1.2 (lowR_valOk hT e (hT ▸ he) ht.1.1.2)
      exact valOk_int ht.2 _
    | logNot _ _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | @arith op k a b _ _ _ _ _ va _ _ _ _ _ ha _ _ har =>
      simp only [Typed1.node', Bool.and_eq_true] at ht
      cases har with
      | shift => simp [shiftOf_none_of ?_] at *
      | bin =>
        obtain ⟨rfl, rfl⟩ := valOk_int_of ht.1.1.2 (lowR_valOk hT a (hT ▸ ha) ht.1.1.1.1.2)
        exact valOk_int ht.2 _
    | cmpPtr _ _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | cmpInt hk _ _ =>
      rename_i k _ _ _ _ _ _ _ _ _ _ _ _ _ _
      cases k <;> first | exact absurd rfl hk |
        (simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _)
    | ptrAdd _ _ _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | ptrDiff _ _ hs => exact valOk_styOf hs _
    | logAnd _ _ _ _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | logOr _ _ _ _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | condVoid hv _ _ _ _ => exact valOk_none (slice_voidTy hv)
    | condVal _ _ _ hs _ _ => exact valOk_styOf hs _
    | @comma a b _ _ _ _ _ _ _ _ _ _ _ hb =>
      simp only [Typed1.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with hv | ⟨_, hs⟩
      · exact valOk_none (slice_void hv.1)
      · exact valOk_congr hs.symm (lowR_valOk hT b (hT ▸ hb) ht.1.2)
    | addrOf _ =>
      simp only [Typed1.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | @assign lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
      simp only [Typed1.node', Bool.and_eq_true, beq_iff_eq] at ht
      exact valOk_congr ht.2 (valOk_styOf hs _)
    | compound _ _ hs =>
      simp only [Typed1.node', Bool.and_eq_true] at ht
      exact valOk_congr ((slice_int ht.1.1.2).trans (int_of ht.1.1.1.1.1.2).symm) (valOk_styOf hs _)
    | ptrCompound _ _ _ _ =>
      simp only [Typed1.node', Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨τ, hτ⟩ := ptr_of ht.1.1.1.2
      exact valOk_congr (ht.2.trans hτ.symm ▸ rfl) (valOk_sty hτ _)
    | incDec _ hs =>
      rename_i pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Typed1.node', Bool.and_eq_true] at ht
      have hc := (slice_int ht.2).trans (int_of ht.1.1.1.2).symm
      cases pre <;> exact valOk_congr hc (valOk_styOf hs _)
    | ptrIncDec _ _ =>
      simp only [Typed1.node', Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨τ, hτ⟩ := ptr_of ht.1.2
      exact valOk_congr (ht.2.trans hτ.symm ▸ rfl) (valOk_sty hτ _)
    | callVoid _ _ hsig hr =>
      simp only [Typed1.node', Typed1.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
      intro τ hτ
      rw [sigOf?_ret hsig (ht.1.1.1.1.2.1.trans hτ)] at hr; cases hr
    | callVal _ _ hsig hr =>
      simp only [Typed1.node', Typed1.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
      intro τ hτ
      rw [sigOf?_ret hsig (ht.1.1.1.1.2.1.trans hτ)] at hr; cases hr
      exact ⟨_, rfl, rfl⟩

end VerifiedCC.Proof.Lower
