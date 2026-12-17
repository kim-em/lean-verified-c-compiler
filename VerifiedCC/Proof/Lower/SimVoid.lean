/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp

/-!
# A `void` expression has no lowered result

`Typed` gives a `void` expression no value: a `void` `?:` has `void`
operands, a `void` comma a `void` right operand, and every other node
whose typing facts hold at type `void` is a cast to `void` or a call of
a `void` function. Its lowering has no result (`lowR_void`). This
discharges the premise of `MR.condVoidRight` (the chosen operand of a
`void` `?:` has no lowered result, `condVoid_branch`) and gives the same
for the right operand of a `void` comma (`commaVoid_right`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

theorem slice_none_of_void {q : QualType} (h : q.ty = .void) : Slice.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  change t = .void at h; subst h
  simp [Slice.QualType.slice?, Slice.CType.slice?]

theorem isVoidTy_ty {q : QualType} (h : Slice.isVoidTy q = true) : q.ty = .void := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp_all [Slice.isVoidTy] <;> rfl

/-- A `void` call has no result: the lowered signature of a function type
with a `void` result has none. -/
theorem sigOf?_voidTy {T : Target} {f : FunType} {sig : Sig} (h : sigOf? T f = some sig) (hv : f.ret.ty = .void) :
    sig.ret = none := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · rename_i hne; exact absurd hv hne

set_option linter.unusedSimpArgs false in
/-- **A `void` expression with the typing facts of `Typed` has no
lowered result.** -/
theorem lowR_void {X : ECtx} {Y : Typed.Ctx} :
    ∀ {e n code r n'}, LowR X e n code r n' → Typed.expr Y e = true → e.ty.ty = .void → r = none
  | _, _, _, _, _, .toVoid _, _, _ => rfl
  | _, _, _, _, _, .condVoid .., _, _ => rfl
  | _, _, _, _, _, .callVoid .., _, _ => rfl
  | _, _, _, _, _, .unreachable, _, _ => rfl
  | _, _, _, _, _, .trap, _, _ => rfl
  | _, _, _, _, _, .builtin (b := b) .., ht, hv => by
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    simp only [Typed.expr, Typed.node', Bool.and_eq_true, hs] at ht
    obtain ⟨k, hk⟩ := bitBuiltin_arg ht.2
    rw [hk] at ht
    cases b <;> simp [Typed.bitBuiltinOk] at ht
  | _, _, _, _, _, .overflow .., ht, hv => by
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    simp [Typed.expr, Typed.node', Typed.qIsBool, hs] at ht
  | _, _, _, _, _, .memcpyLen hl, _, hv => by
    have := (memcpyLen_spec hl).1
    rw [slice_none_of_void hv] at this; cases this
  | _, _, _, _, _, .memcpy (ty := ty) .., ht, hv => by
    simp only [Ast.Expr.ty] at hv
    obtain ⟨t, qs, w⟩ := ty
    change t = .void at hv; subst hv
    simp [Typed.expr, Typed.node', Typed.qIsVoidPtr, QualType.ty, VerifiedCC.C.fromVoidPtr] at ht
  | _, _, _, _, _, .comma (b := b) _ hb, ht, hv => by
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.expr, Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.2.elim (fun h3 => lowR_void hb ht.1.2 (isVoidTy_ty h3.2))
      (fun h3 => by have hs := h3.1; rw [slice_none_of_void hv] at hs; cases hs)
  | _, _, _, _, _, .callVal (fty := fty) (args := args) (ty := ty) _ _ hs hr, ht, hv => by
    simp only [Ast.Expr.ty] at hv
    have hf : Typed.funTypeOk (Frontend.Slice.callType fty args) = true ∧
        Typed.retMatches (Frontend.Slice.callType fty args) ty = true := by
      simp only [Typed.expr, Typed.node', Bool.and_eq_true] at ht
      exact ⟨ht.1.1.1.1.2, by simpa [Typed.retMatches] using ht.1.1.1.2⟩
    obtain ⟨hf₁, hf₂⟩ := hf
    simp only [Typed.funTypeOk, Typed.retMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      slice_none_of_void hv] at hf₁ hf₂
    have hfv : (Frontend.Slice.callType fty args).ret.ty = .void := by
      rcases hf₁.2 with h | h
      · rw [hf₂.1] at h; cases h
      · exact isVoidTy_ty h
    rw [sigOf?_voidTy hs hfv] at hr; cases hr
  | _, _, _, _, _, .convInt hk .., ht, hv | _, _, _, _, _, .convPtr hk .., ht, hv => by
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])
  | _, _, _, _, _, .cmpInt (k := k) hk .., ht, hv => by
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    cases k <;> (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])
  | _, _, _, _, _, .intConst .., ht, hv | _, _, _, _, _, .sizeofType .., ht, hv
  | _, _, _, _, _, .alignofType .., ht, hv | _, _, _, _, _, .load .., ht, hv
  | _, _, _, _, _, .arrayDecay .., ht, hv | _, _, _, _, _, .funDecay .., ht, hv
  | _, _, _, _, _, .nullPtr .., ht, hv | _, _, _, _, _, .nullKeep .., ht, hv
  | _, _, _, _, _, .ptrPtr .., ht, hv | _, _, _, _, _, .ptrToInt .., ht, hv
  | _, _, _, _, _, .intToPtr .., ht, hv | _, _, _, _, _, .unary .., ht, hv
  | _, _, _, _, _, .logNot .., ht, hv | _, _, _, _, _, .arith .., ht, hv
  | _, _, _, _, _, .toBool .., ht, hv
  | _, _, _, _, _, .cmpPtr .., ht, hv
  | _, _, _, _, _, .ptrAdd .., ht, hv | _, _, _, _, _, .ptrDiff .., ht, hv
  | _, _, _, _, _, .logAnd .., ht, hv | _, _, _, _, _, .logOr .., ht, hv
  | _, _, _, _, _, .condVal .., ht, hv | _, _, _, _, _, .addrOf .., ht, hv
  | _, _, _, _, _, .assign .., ht, hv | _, _, _, _, _, .compound .., ht, hv
  | _, _, _, _, _, .ptrCompound .., ht, hv | _, _, _, _, _, .incDec .., ht, hv
  | _, _, _, _, _, .ptrIncDec .., ht, hv => by
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsVoidPtr, hv, VerifiedCC.C.fromVoidPtr, Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])

/-- The operands of a typed `void` `?:` are typed `void` expressions. -/
theorem condVoid_kids {Y : Typed.Ctx} {c a b ty cc l} (h : SrcT Y (.mk (.cond c a b) ty cc l)) (hv : ty.ty = .void) :
    Typed.expr Y a = true ∧ a.ty.ty = .void ∧ Typed.expr Y b = true ∧ b.ty.ty = .void := by
  rcases h with h | h | h
  · simp only [Typed.expr, Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨-, -⟩, ha⟩, hb⟩, h⟩ := h
    refine h.elim (fun h => ⟨ha, isVoidTy_ty h.1.2, hb, isVoidTy_ty h.2⟩) (fun h => ?_)
    have := h.1.1; rw [slice_none_of_void hv] at this; cases this
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h

/-- **The premise of `MR.condVoidRight`**: the chosen operand of a typed
`void` `?:` has no lowered result. -/
theorem condVoid_branch {X : ECtx} {Y : Typed.Ctx} {c a b ty cc l} (h : SrcT Y (.mk (.cond c a b) ty cc l))
    (hv : ty.ty = .void) (br : Bool) {n code r n'} (hl : LowR X (if br then a else b) n code r n') : r = none := by
  obtain ⟨ha, hav, hb, hbv⟩ := condVoid_kids h hv
  cases br
  · exact lowR_void hl hb hbv
  · exact lowR_void hl ha hav

/-- The right operand of a typed `void` comma is a typed `void`
expression, so it has no lowered result. -/
theorem commaVoid_right {X : ECtx} {Y : Typed.Ctx} {a b ty cc l} (h : SrcT Y (.mk (.comma a b) ty cc l))
    (hv : ty.ty = .void) {n code r n'} (hl : LowR X b n code r n') : r = none := by
  rcases h with h | h | h
  · simp only [Typed.expr, Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨-, hb⟩, h⟩ := h
    refine h.elim (fun h => lowR_void hl hb (isVoidTy_ty h.2)) (fun h => ?_)
    have := h.1; rw [slice_none_of_void hv] at this; cases this
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h

end VerifiedCC.Proof.Lower
