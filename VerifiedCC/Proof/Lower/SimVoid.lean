/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Frontend.IdentityCastFacts

/-!
# A `void` expression has no lowered result

`Typed` gives a `void` expression no value: a `void` `?:` has `void`
operands, a `void` comma a `void` right operand, and every other node
whose typing facts hold at type `void` is a cast to `void` or a call of
a `void` function. Its lowering has no result (`lowR_void`), at either
flag: with `floats`, a `void` node other than `?:` has no `nodeF` facts
(`nodeF_void`), so its facts are `node'`'s (`expr_void`). This
discharges the premise of `MRAt.condVoidRight` (the chosen operand of a
`void` `?:` has no lowered result, `condVoid_branch`) and gives the same
for the right operand of a `void` comma (`commaVoid_right`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

theorem slice_none_of_void {q : QualType} (h : q.ty = .void) : Slice.QualType.slice? q = none := by
  obtain ⟨t, qs, w⟩ := q
  change t = .void at h; subst h
  simp [Slice.QualType.slice?, Slice.CType.slice?]

theorem isVoidTy_ty {q : QualType} (h : Slice.isVoidTy q = true) : q.ty = .void := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp_all [Slice.isVoidTy] <;> rfl

theorem flt?_none_of_void {q : QualType} (h : q.ty = .void) : Slice.QualType.flt? q = none := by
  obtain ⟨t, qs, w⟩ := q
  change t = .void at h; subst h
  rfl

/-- A `void` node other than a `?:` has none of the floats slice's typing
facts. -/
theorem nodeF_void {Y : Typed.Ctx} {node : ExprNode} {ty : QualType} (h : Typed.nodeF Y ty node = true)
    (hv : ty.ty = .void) (hnc : ∀ x y z, node ≠ .cond x y z) : False := by
  have hs := slice_none_of_void hv
  have hf := flt?_none_of_void hv
  cases node with
  | cond x y z => exact hnc x y z rfl
  | conv k e _ _ =>
    cases k <;> simp [Typed.nodeF, hs, hf, Typed.qIsBool, Slice.fltConvOk] at h <;>
      cases hx : Slice.QualType.flt? e.ty <;> simp_all [Typed.isFlt, Typed.fltOf]
  | unary op k e =>
    cases op <;> simp [Typed.nodeF, hf] at h
    cases hx : Typed.fltOf e <;> simp_all [Typed.isFlt]
  | arith _ _ l _ _ =>
    simp [Typed.nodeF, hf] at h
    cases hx : Typed.fltOf l <;> simp_all [Typed.isFlt]
  | assign l _ =>
    simp [Typed.nodeF, hf] at h
    cases hx : Typed.fltOf l <;> simp_all [Typed.isFlt]
  | incDec _ _ l _ _ _ =>
    simp [Typed.nodeF, hf] at h
    cases hx : Typed.fltOf l <;> simp_all [Typed.isFlt]
  | compoundAssign _ _ l _ _ _ _ _ =>
    simp [Typed.nodeF, hs, hf, Typed.sameVal, Typed.isIntTy, Typed.qIsIntTy] at h
    have h1 := h.1.1.1.1.1.2
    have h2 := h.1.1.2
    rw [← h2.1] at h1
    cases hx : Slice.QualType.flt? l.ty <;> simp_all [Typed.isFlt, Typed.fltOf]
  | floatConst v => cases v <;> simp [Typed.nodeF, Typed.fltConstOk, hf] at h
  | _ => simp (config := { failIfUnchanged := false }) [Typed.nodeF, hs, hf, Typed.qIsInt] at h

/-- The typing facts of a `void` node other than a `?:`, at either
flag, are `node'`'s. -/
theorem expr_void {fl : Bool} {Y : Typed.Ctx} {node : ExprNode} {ty : QualType} {c l}
    (h : Typed.expr Y (.mk node ty c l) fl = true) (hv : ty.ty = .void) (hnc : ∀ x y z, node ≠ .cond x y z) :
    Typed.node' Y ty node fl = true := by
  cases fl
  · exact h
  · simp only [Typed.expr] at h
    split at h
    · exact (nodeF_void h hv hnc).elim
    · exact h

/-- A `void` call has no result: the lowered signature of a function type
with a `void` result has none. -/
theorem sigOf?_voidTy {fl : Bool} {T : Target} {f : FunType} {sig : Sig} (h : sigOf? T f fl = some sig)
    (hv : f.ret.ty = .void) : sig.ret = none := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => styOf? T q.ty fl) with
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
    ∀ {fl e n code r n'}, LowRAt X fl e n code r n' → Typed.expr Y e fl = true → e.ty.ty = .void → r = none
  | _, _, _, _, _, _, .toVoid _, _, _ => rfl
  | _, _, _, _, _, _, .vload _ _ _ hw _, ht, _ | _, _, _, _, _, _, .vassign _ _ _ _ hw _, ht, _
  | _, _, _, _, _, _, .vcompound _ _ _ _ _ _ _ hw, ht, _ | _, _, _, _, _, _, .vptrCompound _ _ _ _ hw _, ht, _
  | _, _, _, _, _, _, .vincDec _ _ _ _ _ hw, ht, _ | _, _, _, _, _, _, .vptrIncDec _ _ hw _, ht, _ =>
    (typed_not_volNode ht hw).elim
  | _, _, _, _, _, _, .condVal hvt .., _, hv => absurd hv hvt
  | _, _, _, _, _, _, .fconst32 hs, _, hv | _, _, _, _, _, _, .fconst64 hs, _, hv => by
    simp only [Ast.Expr.ty] at hv; rw [hv] at hs; simp [styOf?] at hs
  | _, _, _, _, _, _, .condVoid .., _, _ => rfl
  | _, _, _, _, _, _, .callVoid .., _, _ => rfl
  | _, _, _, _, _, _, .unreachable, _, _ => rfl
  | _, _, _, _, _, _, .trap, _, _ => rfl
  | _, _, _, _, _, _, .assignAgg .., _, _ => rfl
  | _, _, _, _, _, _, .assign .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    simp only [Typed.expr, Typed.node', Bool.and_eq_true, Bool.or_eq_true, Typed.isScalar, Typed.tyOf,
      beq_iff_eq, hs] at ht
    rcases ht.2 with h | h
    · obtain ⟨⟨⟨h₁, -⟩, -⟩, h₂⟩ := h
      rw [← h₂] at h₁; cases h₁
    · obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec h
      rw [hv] at hty; cases hty
  | _, _, _, _, _, _, .builtin (b := b) .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    simp only [Typed.expr, Typed.node', Bool.and_eq_true, hs] at ht
    obtain ⟨k, hk⟩ := bitBuiltin_arg ht.2
    rw [hk] at ht
    cases b <;> simp [Typed.bitBuiltinOk] at ht
  | _, _, _, _, _, _, .overflow .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    simp [Typed.expr, Typed.node', Typed.qIsBool, hs] at ht
  | _, _, _, _, _, _, .memcpyLen hl, _, hv => by
    have := (memcpyLen_spec hl).1
    rw [slice_none_of_void hv] at this; cases this
  | _, _, _, _, _, _, .memcpy (ty := ty) .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    obtain ⟨t, qs, w⟩ := ty
    change t = .void at hv; subst hv
    simp [Typed.expr, Typed.node', Typed.qIsVoidPtr, QualType.ty, VerifiedCC.C.fromVoidPtr] at ht
  | _, _, _, _, _, _, .comma (b := b) _ hb, ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.expr, Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    exact ht.2.elim (fun h3 => lowR_void hb ht.1.2 (isVoidTy_ty h3.2))
      (fun h3 => by have hs := h3.1; rw [slice_none_of_void hv] at hs; cases hs)
  | fl, _, _, _, _, _, .callVal (fty := fty) (args := args) (ty := ty) _ _ hs hr, ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hf : Typed.funTypeOk (Frontend.Slice.callType fty args) fl = true ∧ Typed.retMatches fty ty fl = true := by
      simp only [Typed.node', Bool.and_eq_true] at ht
      exact ⟨ht.1.1.1.1.2, ht.1.1.1.2⟩
    obtain ⟨hf₁, hf₂⟩ := hf
    have hfv : fty.ret.ty = .void := by
      cases fl <;> simp only [Typed.funTypeOk, Typed.retMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        slice_none_of_void hv, flt?_none_of_void hv, Frontend.Slice.callType_ret] at hf₁ hf₂
      · rcases hf₁.2 with h | h
        · have h := Typed.sigTyOk_slice h; rw [hf₂.1] at h; cases h
        · exact isVoidTy_ty h
      · rcases hf₁.2 with (h | h) | h
        · have h := Typed.sigTyOk_slice h; rw [hf₂.1.1] at h; cases h
        · have h2 := hf₂.1.2
          revert h h2; cases Slice.QualType.flt? fty.ret <;> simp
        · exact isVoidTy_ty h
    rw [sigOf?_voidTy hs (by rw [Frontend.Slice.callType_ret]; exact hfv)] at hr; cases hr
  | _, _, _, _, _, _, .convInt hk .., ht, hv | _, _, _, _, _, _, .convPtr hk .., ht, hv
  | _, _, _, _, _, _, .fltConv hk .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.qIsFnPtr, Typed.isFnPtrE, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs, identityPtrCast_none hs]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])
  | _, _, _, _, _, _, .cmpInt (k := k) hk .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    cases k <;> (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.qIsFnPtr, Typed.isFnPtrE, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs, identityPtrCast_none hs]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])
  | _, _, _, _, _, _, .intConst .., ht, hv | _, _, _, _, _, _, .sizeofType .., ht, hv
  | _, _, _, _, _, _, .alignofType .., ht, hv | _, _, _, _, _, _, .load .., ht, hv
  | _, _, _, _, _, _, .arrayDecay .., ht, hv | _, _, _, _, _, _, .funDecay .., ht, hv
  | _, _, _, _, _, _, .nullPtr .., ht, hv | _, _, _, _, _, _, .nullKeep .., ht, hv
  | _, _, _, _, _, _, .ptrPtr .., ht, hv | _, _, _, _, _, _, .ptrToInt .., ht, hv
  | _, _, _, _, _, _, .intToPtr .., ht, hv | _, _, _, _, _, _, .unary .., ht, hv
  | _, _, _, _, _, _, .logNot .., ht, hv | _, _, _, _, _, _, .arith .., ht, hv
  | _, _, _, _, _, _, .toBool .., ht, hv
  | _, _, _, _, _, _, .cmpPtr .., ht, hv
  | _, _, _, _, _, _, .ptrAdd .., ht, hv | _, _, _, _, _, _, .ptrDiff .., ht, hv
  | _, _, _, _, _, _, .logAnd .., ht, hv | _, _, _, _, _, _, .logOr .., ht, hv
  | _, _, _, _, _, _, .addrOf .., ht, hv
  | _, _, _, _, _, _, .compound .., ht, hv
  | _, _, _, _, _, _, .ptrCompound .., ht, hv | _, _, _, _, _, _, .incDec .., ht, hv
  | _, _, _, _, _, _, .ptrIncDec .., ht, hv | _, _, _, _, _, _, .fneg .., ht, hv
  | _, _, _, _, _, _, .farith .., ht, hv | _, _, _, _, _, _, .fcmp .., ht, hv
  | _, _, _, _, _, _, .fcompound .., ht, hv | _, _, _, _, _, _, .fincDec .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hs := slice_none_of_void hv
    (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsVoidPtr, hv, VerifiedCC.C.fromVoidPtr, Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.qIsFnPtr, Typed.isFnPtrE, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs, identityPtrCast_none hs]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])

/-- The operands of a typed `void` `?:` are typed `void` expressions. -/
theorem condVoid_kids {fl : Bool} {Y : Typed.Ctx} {c a b ty cc l} (h : SrcTAt Y fl false (.mk (.cond c a b) ty cc l))
    (hv : ty.ty = .void) :
    Typed.expr Y a fl = true ∧ a.ty.ty = .void ∧ Typed.expr Y b fl = true ∧ b.ty.ty = .void := by
  have hn : ∀ (h : Typed.node' Y ty (.cond c a b) fl = true),
      Typed.expr Y a fl = true ∧ a.ty.ty = .void ∧ Typed.expr Y b fl = true ∧ b.ty.ty = .void := by
    intro h
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨-, -⟩, ha⟩, hb⟩, h⟩ := h
    refine h.elim (fun h => ⟨ha, isVoidTy_ty h.1.2, hb, isVoidTy_ty h.2⟩) (fun h => ?_)
    have := h.1.1; rw [slice_none_of_void hv] at this; cases this
  rcases h with h | h | h | h
  · cases fl
    · exact hn h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨⟨⟨-, -⟩, ha⟩, hb⟩, h⟩ := h
        rcases h with (h | h) | h
        · exact ⟨ha, isVoidTy_ty h.1.2, hb, isVoidTy_ty h.2⟩
        · have := h.1.1; rw [slice_none_of_void hv] at this; cases this
        · have := h.1.1; rw [flt?_none_of_void hv] at this; cases this
      · exact hn h
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h

/-- **The premise of `MRAt.condVoidRight`**: the chosen operand of a typed
`void` `?:` has no lowered result. -/
theorem condVoid_branch {fl : Bool} {X : ECtx} {Y : Typed.Ctx} {c a b ty cc l}
    (h : SrcTAt Y fl false (.mk (.cond c a b) ty cc l)) (hv : ty.ty = .void) (br : Bool) {n code r n'}
    (hl : LowRAt X fl (if br then a else b) n code r n') : r = none := by
  obtain ⟨ha, hav, hb, hbv⟩ := condVoid_kids h hv
  cases br
  · exact lowR_void hl hb hbv
  · exact lowR_void hl ha hav

/-- The right operand of a typed `void` comma is a typed `void`
expression, so it has no lowered result. -/
theorem commaVoid_right {fl : Bool} {X : ECtx} {Y : Typed.Ctx} {a b ty cc l}
    (h : SrcTAt Y fl false (.mk (.comma a b) ty cc l)) (hv : ty.ty = .void) {n code r n'} (hl : LowRAt X fl b n code r n') :
    r = none := by
  rcases h with h | h | h | h
  · replace h := expr_void h hv (fun _ _ _ h => by cases h)
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨-, hb⟩, h⟩ := h
    refine h.elim (fun h => lowR_void hl hb (isVoidTy_ty h.2)) (fun h => ?_)
    have := h.1; rw [slice_none_of_void hv] at this; cases this
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h

end VerifiedCC.Proof.Lower
