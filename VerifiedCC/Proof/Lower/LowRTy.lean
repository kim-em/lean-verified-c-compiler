/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rvalue
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.Proof.Lower.BitOps

/-!
# The result type of a lowered expression

`lowR_valOk`: a lowered expression (`LowR`) with the typing facts of
`Typed` has a result of the lowered type of its slice type (`ValOk`:
`styOf?` of the expression's type), by induction over `LowR` (on the
expression: only `-`/`~`, arithmetic and the comma pass on an operand's
result). `sigOf?_ret`: a function type's lowered result type is that of
its slice result type.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-- A result of the lowering's scalar type of `ty`. -/
theorem valOk_styOf {ty : QualType} {t : Sty} (h : styOf? Target.x86_64_linux ty.ty = some t) (x : Expr t) :
    ValOk ty (some ⟨t, x⟩) :=
  valOk_some fun τ hτ => by rw [styOf?_slice hτ] at h; cases h; rfl

theorem slice_voidTy {q : QualType} (h : q.ty = .void) : Slice.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  cases h
  simp [Slice.QualType.slice?, Slice.CType.slice?]

/-- The lowered result type of a function type, from its slice result
type. -/
theorem sigOf?_ret {f : FunType} {sig : Sig} {τ : Ty} (h : sigOf? Target.x86_64_linux f = some sig)
    (hτ : Slice.QualType.slice? f.ret = some τ) : sig.ret = some (sty τ) := by
  have hs := styOf?_slice hτ
  obtain ⟨t, qs, w, hq, -, ht⟩ := slice_ty hτ
  have hv : f.ret.ty ≠ .void := by
    rw [hq]; rcases ctype_slice ht with ⟨_, -, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> simp [QualType.ty]
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? Target.x86_64_linux q.ty) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    first
      | (rw [hs] at h; cases h; rfl)
      | (split at h
         · rename_i hvoid; exact absurd hvoid hv
         · rw [hs] at h; cases h; rfl)

theorem valOk_int_of {e : Ast.Expr} {w s} {v : Expr (.int w s)} (hi : Typed.isInt e = true)
    (h : ValOk e.ty (some ⟨.int w s, v⟩)) : w = .b32 ∧ s = true := by
  obtain ⟨_, hv, ht⟩ := h _ (int_of hi)
  cases hv; cases ht; exact ⟨rfl, rfl⟩

/-- `ValOk` is about the type of the result only. -/
theorem valOk_retag {ty : QualType} {t : Sty} {x y : Expr t} (h : ValOk ty (some ⟨t, x⟩)) :
    ValOk ty (some ⟨t, y⟩) :=
  valOk_some fun τ hτ => by obtain ⟨_, hv, ht⟩ := h τ hτ; cases hv; exact ht

/-- **The result type of a lowered expression** of `Typed` is the
lowered type of its slice type. -/
theorem lowR_valOk {X : ECtx} (hT : X.T = Target.x86_64_linux) {Y : Typed.Ctx} :
    ∀ (e : Ast.Expr) {n code r n'}, LowR X e n code r n' → Typed.expr Y e = true → ValOk e.ty r
  | .mk node ty c l, n, code, r, n', h, ht => by
    simp only [Typed.expr] at ht
    change ValOk ty r
    cases h with
    | intConst hs => exact valOk_styOf (hT ▸ hs) _
    | sizeofType hs => exact valOk_styOf (hT ▸ hs) _
    | alignofType hs => exact valOk_styOf (hT ▸ hs) _
    | load _ hs _ => exact valOk_styOf (hT ▸ hs) _
    | arrayDecay _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | funDecay _ => simp [Typed.node', Typed.intConv] at ht
    | toVoid _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_none (slice_void ht.2)
    | nullPtr _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | nullKeep _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | ptrPtr _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      rcases Bool.or_eq_true_iff.1 ht.2 with h' | h'
      · exact valOk_ptr h' _
      · exact fun τ hτ => by rw [voidPtr_slice h'] at hτ; cases hτ
    | memcpyLen hv => exact valOk_sty (τ := .int .ulong) (memcpyLen_spec hv).1 _
    | memcpy _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      exact fun τ hτ => by rw [voidPtr_slice ht.2] at hτ; cases hτ
    | ptrToInt _ hs => exact valOk_styOf (hT ▸ hs) _
    | intToPtr _ => simp [Typed.node', Typed.intConv] at ht
    | convInt _ _ hs => exact valOk_styOf (hT ▸ hs) _
    | convPtr hk _ hs =>
      exact valOk_styOf (hT ▸ hs) _
    | @unary _ op k e _ _ _ _ _ w s v _ he _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      exact valOk_retag (valOk_congr ht.2 (lowR_valOk hT e he ht.1.1.2))
    | @builtin _ b e _ _ _ _ _ w s v _ r _ _ he hr =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      obtain ⟨k, hk⟩ := bitBuiltin_arg ht.2
      have hv := lowR_valOk hT e he ht.1
      have hb := ht.2
      rw [hk] at hb
      obtain ⟨-, -, hres⟩ := bitBuiltinOk_spec hb
      obtain ⟨h1, -, -⟩ := BitOps.bitExpr?_ty hr
      obtain ⟨_, hv', hs⟩ := hv _ hk
      cases hv'
      simp only [sty, Sty.int.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact valOk_some fun τ hτ => by rw [h1, hres τ hτ]
    | unreachable =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      obtain ⟨hb, hv⟩ := ht
      exact valOk_none (slice_void hv)
    | trap =>
      simp only [Typed.node', Bool.and_eq_true] at ht
      obtain ⟨hb, hv⟩ := ht
      exact valOk_none (slice_void hv)
    | overflow =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_bool ht.2 _
    | logNot _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | toBool _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_bool ht.2 _
    | @arith _ op k a b _ _ _ _ _ va _ _ _ _ _ _ ha _ _ har =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      cases har <;>
      · exact valOk_retag (valOk_congr ht.2 (lowR_valOk hT a ha ht.1.1.1.1.2))
    | cmpPtr _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | @cmpInt _ _ k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk _ _ =>
      cases k with
      | pointer => exact absurd rfl hk
      | _ => simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | ptrAdd _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.1.2 _
    | ptrDiff _ _ hs => exact valOk_styOf (hT ▸ hs) _
    | logAnd _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | logOr _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_int ht.2 _
    | condVoid hv _ _ _ _ => exact valOk_none (slice_voidTy hv)
    | condVal _ _ _ hs _ _ => exact valOk_styOf (hT ▸ hs) _
    | @comma _ a b _ _ _ _ _ _ _ _ _ _ _ hb =>
      simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with hv | ⟨_, hs⟩
      · exact fun τ hτ => by rw [slice_void hv.1] at hτ; cases hτ
      · exact valOk_congr hs.symm (lowR_valOk hT b hb ht.1.2)
    | addrOf _ =>
      simp only [Typed.node', Bool.and_eq_true] at ht; exact valOk_ptr ht.2 _
    | @assign _ lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      exact valOk_congr ht.2 (valOk_styOf (hT ▸ hs) _)
    | compound _ _ hs =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      exact valOk_congr ht.1.2 (valOk_styOf (hT ▸ hs) _)
    | ptrCompound _ _ _ _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨τ, hτ⟩ := ptr_of ht.1.1.1.1.2
      exact valOk_sty (ht.1.2.trans hτ) _
    | incDec _ hs =>
      rename_i pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      have hc := ht.2.1
      cases pre <;> exact valOk_congr hc (valOk_styOf (hT ▸ hs) _)
    | ptrIncDec _ _ =>
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨τ, hτ⟩ := ptr_of ht.1.2
      exact valOk_sty (ht.2.trans hτ) _
    | callVoid _ _ hsig hr =>
      simp only [Typed.node', Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
      intro τ hτ
      rw [sigOf?_ret (hT ▸ hsig) (by rw [Frontend.Slice.callType_ret]; exact ht.1.1.1.2.1.trans hτ)] at hr; cases hr
    | callVal _ _ hsig hr =>
      simp only [Typed.node', Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at ht
      intro τ hτ
      rw [sigOf?_ret (hT ▸ hsig) (by rw [Frontend.Slice.callType_ret]; exact ht.1.1.1.2.1.trans hτ)] at hr; cases hr
      exact ⟨_, rfl, rfl⟩

end VerifiedCC.Proof.Lower
