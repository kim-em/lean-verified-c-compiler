/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.BfPins
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.VlaTyped
import VerifiedCC.Proof.Lower.VlaViews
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

theorem slice_none_of_void {es : Array EnumInfo} {q : QualType} (h : q.ty = .void) : Slice.QualType.slice? es q = none := by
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
theorem nodeF_void {Y : Typed.Ctx} {node : ExprNode} {ty : QualType} {vl vo am : Bool}
    (h : Typed.nodeF Y ty node vl vo am = true)
    (hv : ty.ty = .void) (hnc : ∀ x y z, node ≠ .cond x y z) : False := by
  have hs := slice_none_of_void (es := Y.P.enums) hv
  have hsV : Slice.QualType.sliceV? Y.P.enums ty = none := sliceAt_voidTy (vo := true) hv
  have hf := flt?_none_of_void hv
  cases node with
  | cond x y z => exact hnc x y z rfl
  | conv k e _ _ =>
    cases vo <;> cases k <;> simp [Typed.nodeF, hs, hsV, hf, Typed.qIsBool, Slice.fltConvOk] at h <;>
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
    simp only [Typed.nodeF, Bool.and_eq_true] at h
    have hd := h.1.1.1.1.1.2
    have hg : Slice.QualType.sliceAt? Y.P.enums vo ty = Slice.QualType.sliceAt? Y.P.enums vo l.ty ∧
        Slice.QualType.flt? ty = Slice.QualType.flt? l.ty := by
      have := h.1.1.2
      cases vo <;> simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq] at this <;> exact ⟨this.1, fltKind_beq.1 this.2⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
    rcases hd with ⟨hi, -⟩ | hfl
    · obtain ⟨_, hk⟩ := intTy_of hi
      have h' := hg.1.trans (sliceAt_of_slice hk)
      rw [sliceAt_voidTy hv] at h'; cases h'
    · obtain ⟨_, hk⟩ := Option.isSome_iff_exists.mp hfl
      have h' := hg.2.trans hk
      rw [hf] at h'; cases h'
  | floatConst v => cases v <;> simp [Typed.nodeF, Typed.fltConstOk, hf] at h
  | _ => cases vo <;> simp (config := { failIfUnchanged := false }) [Typed.nodeF, hs, hsV, hf, Typed.qIsInt] at h

/-- The typing facts of a `void` node other than a `?:`, at either
flag, are `node'`'s. -/
theorem expr_void {fl vl vo am : Bool} {Y : Typed.Ctx} {node : ExprNode} {ty : QualType} {c l}
    (h : Typed.expr Y (.mk node ty c l) fl vl vo am = true) (hv : ty.ty = .void) (hnc : ∀ x y z, node ≠ .cond x y z) :
    Typed.node' Y ty node fl vl vo am = true := by
  cases fl
  · exact h
  · simp only [Typed.expr] at h
    split at h
    · exact (nodeF_void h hv hnc).elim
    · exact h

/-- A `void` call has no result: the lowered signature of a function type
with a `void` result has none. -/
theorem sigOf?_voidTy {es : Array EnumInfo} {fl : Bool} {T : Target} {f : FunType} {sig : Sig} (h : sigOf? es T f fl = some sig)
    (hv : f.ret.ty = .void) : sig.ret = none := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · rename_i hne; exact absurd hv hne

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- **A `void` expression with the typing facts of `Typed` has no
lowered result.** -/
theorem lowR_void {X : ECtx} {Y : Typed.Ctx} {va vo am : Bool} :
    ∀ {fl e n code r n'}, LowRAt X fl e n code r n' → Typed.expr Y e fl va vo am = true → e.ty.ty = .void → r = none
  | _, _, _, _, _, _, .toVoid _, _, _ => rfl
  | _, _, _, _, _, _, .vlaSizeof .., ht, hv => by
    cases va
    · exact (typed_not_vlaNode ht trivial).elim
    · replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      simp only [Typed.node', Bool.and_eq_true] at ht
      exact (sliceAt_voidTy_ne (vo := false) hv (qIsSizeT_slice ht.2)).elim
  | _, _, _, _, _, _, .vlaBoundExpr (rest := rest) _ _ _ hr, ht, hv => by
    cases va
    · exact (typed_not_vlaNode ht trivial).elim
    · replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with ((hv' | hv') | hv') | hv'
      · exact lowR_void hr ht.1.2 (isVoidTy_ty hv'.2)
      · simp [vmSlice_void hv] at hv'
      · simp [flt?_none_of_void hv] at hv'
      · simp [compObject_void hv] at hv'
  | _, _, _, _, _, _, .vmPtrAdd .., ht, hv | _, _, _, _, _, _, .vmPtrCompound .., ht, hv
  | _, _, _, _, _, _, .vmPtrIncDec .., ht, hv => by
    cases va
    · exact (typed_not_vlaNode ht trivial).elim
    · replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      have := ht.2; rw [vmSlice_void hv] at this
      first
        | exact absurd this.symm (vptr_vty ht.1.1.1.2)
        | exact absurd this.symm (vptr_vty ht.1.1.1.1.1.2)
  | _, _, _, _, _, _, .vmPtrDiff _ _ _ hs, ht, hv => by
    cases va
    · exact (typed_not_vlaNode ht trivial).elim
    · simp only [Ast.Expr.ty] at hv; rw [hv] at hs; cases ‹Bool› <;> simp [styOf?] at hs
  | fl, _, _, _, _, _, .vload _ hs _ _ _, _, hv => by
    simp only [Ast.Expr.ty] at hv; rw [hv] at hs; cases fl <;> simp [styOf?] at hs
  | _, _, _, _, _, _, .vassign _ hs _ _ _ _, ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    cases va
    · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with h | h
      · obtain ⟨τ, hτ⟩ := scalarAt_of h.1.1.1
        exact (sliceAt_voidTy_ne (vo := vo) hv (h.2.trans hτ)).elim
      · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec h
        rw [hk, styOf?_comp] at hs; cases hs
    · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with h | h
      · have h1 := h.1.1.1; rw [← h.2, vmSlice_void hv] at h1; cases h1
      · obtain ⟨_, _, _, _, _, _, _, _, -, hk, -⟩ := aggAssignOk_spec h
        rw [hk, styOf?_comp] at hs; cases hs
  | _, _, _, _, _, _, .vcompound .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
    replace ht := ht.1
    obtain ⟨_, hk⟩ := intTyAt_of ht.1.1.1.1.1.1.2
    exact (sliceAt_voidTy_ne (vo := vo) hv (ht.1.2.trans hk)).elim
  | _, _, _, _, _, _, .vptrCompound .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
    replace ht := ht.1
    obtain ⟨_, hk⟩ := ptrAt_of ht.1.1.1.1.2
    exact (sliceAt_voidTy_ne (vo := vo) hv (ht.1.2.trans hk)).elim
  | _, _, _, _, _, _, .vincDec .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
    replace ht := ht.1
    obtain ⟨_, hk⟩ := intTyAt_of ht.1.1.1.2
    exact (sliceAt_voidTy_ne (vo := vo) hv (ht.2.1.trans hk)).elim
  | _, _, _, _, _, _, .vptrIncDec .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
    replace ht := ht.1
    obtain ⟨_, hk⟩ := ptrAt_of ht.1.2
    exact (sliceAt_voidTy_ne (vo := vo) hv (ht.2.trans hk)).elim
  | _, _, _, _, _, _, .condVal hvt .., _, hv => absurd hv hvt
  | _, _, _, _, _, _, .fconst32 hs, _, hv | _, _, _, _, _, _, .fconst64 hs, _, hv => by
    simp only [Ast.Expr.ty] at hv; rw [hv] at hs; simp [styOf?] at hs
  | _, _, _, _, _, _, .condVoid .., _, _ => rfl
  | _, _, _, _, _, _, .callVoid .., _, _ => rfl
  | _, _, _, _, _, _, .unreachable, _, _ => rfl
  | _, _, _, _, _, _, .vaStart _, _, _ | _, _, _, _, _, _, .vaEnd _, _, _ | _, _, _, _, _, _, .vaCopy _, _, _ => rfl
  | fl, _, _, _, _, _, .vaArg hs _ _, _, hv => by
    simp only [Ast.Expr.ty] at hv; rw [hv] at hs; cases fl <;> simp [styOf?] at hs
  | _, _, _, _, _, _, .trap, _, _ => rfl
  | _, _, _, _, _, _, .assignAgg .., _, _ => rfl
  | _, _, _, _, _, _, .afence, _, _ | _, _, _, _, _, _, .asfence, _, _ => rfl
  | _, _, _, _, _, _, .astore .., _, hv => by
    simp only [Ast.Expr.ty] at hv; simp [storeRes, hv]
  -- The atomic nodes with a value (A5-4): of the object's slice type,
  -- which is no `void` type.
  | _, _, _, _, _, _, .aload .., ht, hv | _, _, _, _, _, _, .axchg .., ht, hv
  | _, _, _, _, _, _, .armwOld .., ht, hv | _, _, _, _, _, _, .armwNew .., ht, hv => by
    cases am
    · atom_untyped ht
    · replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      simp only [Typed.node', Bool.and_eq_true, beq_iff_eq] at ht
      have hs : Slice.QualType.sliceAt? Y.P.enums vo _ = _ := ht.2
      rw [sliceAt_voidTy hv] at hs
      rw [← hs] at ht
      simp at ht
  -- bf: generalised by BF-4b
  | _, _, _, _, _, _, .bfload .., ht, _ | _, _, _, _, _, _, .bfassign .., ht, _
  | _, _, _, _, _, _, .bfcompound .., ht, _ | _, _, _, _, _, _, .bfincDec .., ht, _ => by bf_untyped ht
  | _, _, _, _, _, _, .assign .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    cases va
    · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with h | h
      · obtain ⟨τ, hτ⟩ := scalarAt_of h.1.1.1
        exact (sliceAt_voidTy_ne (vo := vo) hv (h.2.trans hτ)).elim
      · obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec h
        rw [hv] at hty; cases hty
    · simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht.2 with h | h
      · have h1 := h.1.1.1; rw [← h.2, vmSlice_void hv] at h1; cases h1
      · obtain ⟨_, _, _, _, _, _, _, _, -, -, hty, -⟩ := aggAssignOk_spec h
        rw [hv] at hty; cases hty
  | _, _, _, _, _, _, .builtin (b := b) _ hr, ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    have hnv : b ≠ .vaStart ∧ b ≠ .vaEnd := by
      constructor <;> rintro rfl <;> simp [Compile.BitOps.bitExpr?, Compile.BitOps.widthOf] at hr
    rw [node'_bit hnv] at ht
    simp only [Bool.and_eq_true] at ht
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (bitBuiltin_res ht.2)
    exact (sliceAt_voidTy_ne (vo := vo) hv hτ).elim
  | _, _, _, _, _, _, .overflow .., ht, hv => by
    replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
    simp only [Ast.Expr.ty] at hv
    simp only [Typed.node', Bool.and_eq_true] at ht
    exact (sliceAt_voidTy_ne (vo := vo) hv (sliceAt_bool ht.2)).elim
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
      (fun h3 => by
        obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h3.1
        exact (sliceAt_voidTy_ne (vo := vo) hv hτ).elim)
  | fl, _, _, _, _, _, .callVal (fty := fty) (args := args) (ty := ty) _ _ hs hr, ht, hv => by
    cases va
    · replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      have hf : Typed.funTypeOk Y.P.enums (Frontend.Slice.callType fty args) fl vo = true ∧ Typed.retMatches Y.P.enums fty ty fl vo = true := by
        simp only [Typed.node', Bool.and_eq_true] at ht
        exact ⟨ht.1.1.1.1.2, ht.1.1.1.2⟩
      obtain ⟨hf₁, hf₂⟩ := hf
      have hfv : fty.ret.ty = .void := by
        have hsl : Slice.QualType.sliceAt? Y.P.enums vo ty = none := sliceAt_voidTy hv
        have hr : Slice.QualType.sliceAt? Y.P.enums vo fty.ret = none := by
          have h := hf₂
          cases fl <;> simp only [Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at h
          · exact h.1.trans hsl
          · exact h.1.1.trans hsl
        have hsig : Typed.sigTyOk Y.P.enums fty.ret vo = false := by
          unfold Typed.sigTyOk
          cases vo <;> simp only [Slice.QualType.sliceAt?] at hr <;> simp [hr]
        cases fl <;> simp only [Typed.funTypeOk, Typed.retMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          Frontend.Slice.callType_ret, hsig, Bool.false_eq_true, false_or, flt?_none_of_void hv] at hf₁ hf₂
        · exact isVoidTy_ty hf₁.2
        · rcases hf₁.2 with h | h
          · have h2 := hf₂.1.2
            revert h h2; cases Slice.QualType.flt? fty.ret <;> simp
          · exact isVoidTy_ty h
      rw [sigOf?_voidTy hs (by rw [Frontend.Slice.callType_ret]; exact hfv)] at hr; cases hr
    · replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      simp only [Typed.node', Bool.and_eq_true] at ht
      have hf₁ := ht.1.1.1.1.2
      have hf₂ := ht.1.1.1.2
      have hsl : Slice.QualType.sliceAt? Y.P.enums vo ty = none := sliceAt_voidTy hv
      have hfv : fty.ret.ty = .void := by
        have hr' : Slice.QualType.sliceAt? Y.P.enums vo fty.ret = none := by
          have h := hf₂
          cases fl <;> simp only [Typed.retMatches, Bool.and_eq_true, beq_iff_eq] at h
          · exact h.1.trans hsl
          · exact h.1.1.trans hsl
        simp only [Typed.funTypeOkV, Bool.and_eq_true, Bool.or_eq_true, Frontend.Slice.callType_ret] at hf₁
        rcases hf₁.2 with (h | ⟨rfl, h⟩) | h
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
          rw [sliceAt_of_slice hτ] at hr'; cases hr'
        · simp only [Typed.retMatches, Bool.and_eq_true, beq_iff_eq, fltKind_beq,
            Frontend.Slice.callType_ret, flt?_none_of_void hv] at hf₂
          rw [hf₂.1.2] at h; cases h
        · exact isVoidTy_ty h
      rw [sigOf?_voidTy hs (by rw [Frontend.Slice.callType_ret]; exact hfv)] at hr; cases hr
  | _, _, _, _, _, _, .convInt hk .., ht, hv | _, _, _, _, _, _, .convPtr hk .., ht, hv
  | _, _, _, _, _, _, .fltConv hk .., ht, hv => by
    cases va <;> (
      replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      have hs := slice_none_of_void (es := Y.P.enums) hv
      have hsV : Slice.QualType.sliceV? Y.P.enums _ = none := sliceAt_voidTy (vo := true) hv
      rcases hk with rfl | rfl | rfl | rfl | rfl <;>
        cases vo <;> (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.qIsFnPtr, Typed.isFnPtrE, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs, hsV, identityPtrCast_none hsV]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))]))
  | _, _, _, _, _, _, .cmpInt (k := k) hk .., ht, hv => by
    cases va <;> (
      replace ht := expr_void ht hv (fun _ _ _ h => by cases h)
      simp only [Ast.Expr.ty] at hv
      have hs := slice_none_of_void (es := Y.P.enums) hv
      have hsV : Slice.QualType.sliceV? Y.P.enums _ = none := sliceAt_voidTy (vo := true) hv
      cases k <;> cases vo <;> (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.qIsFnPtr, Typed.isFnPtrE, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs, hsV, identityPtrCast_none hsV]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))]))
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
    have hs := slice_none_of_void (es := Y.P.enums) hv
    have hsV : Slice.QualType.sliceV? Y.P.enums _ = none := sliceAt_voidTy (vo := true) hv
    cases va <;> cases vo <;> (revert ht; simp only [Typed.expr, Typed.node', Typed.qIsVoidPtr, Typed.qIsVPtr, vmSlice_void hv, hv, VerifiedCC.C.fromVoidPtr, Typed.qIsInt, Typed.qIsIntTy, Typed.isIntTy, Typed.constOk, Typed.qIsPtr, Typed.qIsFnPtr, Typed.isFnPtrE, Typed.isScalar, Typed.isPtr, Typed.isInt, Typed.tyOf, Typed.qIsBool, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, and_imp, hs, hsV, identityPtrCast_none hsV]; intros; simp_all [eq_comm (a := (none : Option Slice.Ty))])

/-- The operands of a typed `void` `?:` are typed `void` expressions. -/
theorem condVoid_kids {am mem : Bool} {vo : Bool} {fl : Bool} {Y : Typed.Ctx} {c a b ty cc l} (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.cond c a b) ty cc l))
    (hv : ty.ty = .void) :
    Typed.expr Y a fl false vo am = true ∧ a.ty.ty = .void ∧ Typed.expr Y b fl false vo am = true ∧ b.ty.ty = .void := by
  have hn : ∀ (h : Typed.node' Y ty (.cond c a b) fl false vo am = true),
      Typed.expr Y a fl false vo am = true ∧ a.ty.ty = .void ∧ Typed.expr Y b fl false vo am = true ∧ b.ty.ty = .void := by
    intro h
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨-, -⟩, ha⟩, hb⟩, h⟩ := h
    refine h.elim (fun h => ⟨ha, isVoidTy_ty h.1.2, hb, isVoidTy_ty h.2⟩) (fun h => ?_)
    have : (Slice.QualType.sliceAt? Y.P.enums vo ty).isSome = true := h.1.1
    rw [sliceAt_voidTy hv] at this; cases this
  rcases h with h | h | h | h
  · cases fl
    · exact hn h
    · simp only [Typed.expr] at h
      split at h
      · simp only [Typed.nodeF, Bool.and_eq_true, Bool.or_eq_true] at h
        obtain ⟨⟨⟨⟨-, -⟩, ha⟩, hb⟩, h⟩ := h
        rcases h with (h | h) | h
        · exact ⟨ha, isVoidTy_ty h.1.2, hb, isVoidTy_ty h.2⟩
        · have : (Slice.QualType.sliceAt? Y.P.enums vo ty).isSome = true := h.1.1
          rw [sliceAt_voidTy hv] at this; cases this
        · have := h.1.1; rw [flt?_none_of_void hv] at this; cases this
      · exact hn h
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h

/-- **The premise of `MRAt.condVoidRight`**: the chosen operand of a typed
`void` `?:` has no lowered result. -/
theorem condVoid_branch {am mem : Bool} {vo : Bool} {fl : Bool} {X : ECtx} {Y : Typed.Ctx} {c a b ty cc l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.cond c a b) ty cc l)) (hv : ty.ty = .void) (br : Bool) {n code r n'}
    (hl : LowRAt X fl (if br then a else b) n code r n') : r = none := by
  obtain ⟨ha, hav, hb, hbv⟩ := condVoid_kids h hv
  cases br
  · exact lowR_void hl hb hbv
  · exact lowR_void hl ha hav

/-- The right operand of a typed `void` comma is a typed `void`
expression, so it has no lowered result. -/
theorem commaVoid_right {am mem : Bool} {vo : Bool} {fl : Bool} {X : ECtx} {Y : Typed.Ctx} {a b ty cc l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.comma a b) ty cc l)) (hv : ty.ty = .void) {n code r n'} (hl : LowRAt X fl b n code r n') :
    r = none := by
  rcases h with h | h | h | h
  · replace h := expr_void h hv (fun _ _ _ h => by cases h)
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨-, hb⟩, h⟩ := h
    refine h.elim (fun h => lowR_void hl hb (isVoidTy_ty h.2)) (fun h => ?_)
    have : (Slice.QualType.sliceAt? Y.P.enums vo ty).isSome = true := h.1
    rw [sliceAt_voidTy hv] at this; cases this
  · simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · simp [AggSrcT] at h

end VerifiedCC.Proof.Lower
