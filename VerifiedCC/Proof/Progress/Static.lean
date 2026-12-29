/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Frontend.CallTypeFacts
import VerifiedCC.Frontend.CopyFacts
import VerifiedCC.Frontend.IdentityCastFacts

/-!
# From the source predicates to the expression invariant

An expression with the typing facts of `Typed`, whose locals are in
scope (`scE`) and bound, and whose globals the unit uses, is `GE`
(`ge_expr`): every node of it has a rule. An expression `Typed` types
as a value is not a designator (`notLv_of_expr`).

The same at the flag `vla` (`ge_exprAt`, VLA PR 2b-p-2a,
docs/design/VLA.md section 10), with the same premises (the context
`SCtx`: the target, the names in scope bound, the used globals resolved
in `L`, the string literals' blocks, the unit's tables; `scE`; the
references used): at `vla := true`, of an expression without the forms
the progress invariant excludes at `va` (`Expr.hasVlaStore`), some of
whose values may be of variably modified types (`int (*)[n]`).
`ge_expr`, `ge_nodeF`, `ge_node`, `ge_lvalue`, `ge_args` and `ge_list`
are the instances at `vla := false`.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {bf : Bool}

/-! ### Slice types -/

theorem slice_ty {es : Array EnumInfo} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? es q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ qs.volatile = false ∧ Slice.CType.slice? es t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.slice?] at h
  split at h
  · rename_i hq
    simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨t, qs, w, rfl, hq.1.1, h⟩
  · cases h

theorem ctype_slice {es : Array EnumInfo} {t : CType} {τ : Slice.Ty} (h : Slice.CType.slice? es t = some τ) :
    (∃ k, Slice.intKindOk k = true ∧ (t = .int k ∨ ∃ e, t = .enum e ∧ Slice.enumSliceKind? es e = some k) ∧ τ = .int k) ∨
      ∃ q τ', t = .pointer q ∧ τ = .ptr τ' :=
  Lower.ctype_slice h

/-! ### The shapes of `sliceV?` (volatile part (c), c-2a-iii)

`Slice.QualType.sliceV?` has the shapes `slice?` has: an integer kind of
the slice or a pointer (as `Lower.sliceV_ty` and `Lower.ctype_sliceV`,
which `Proof/Lower/SliceV.lean` states without this file's imports). -/

theorem sliceV_tyP {es : Array EnumInfo} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.sliceV? es q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ Slice.CType.sliceV? es t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.sliceV?] at h
  split at h
  · exact ⟨t, qs, w, rfl, h⟩
  · cases h

theorem ctype_sliceVP {es : Array EnumInfo} {t : CType} {τ : Slice.Ty} (h : Slice.CType.sliceV? es t = some τ) :
    (∃ k, Slice.intKindOk k = true ∧ (t = .int k ∨ ∃ e, t = .enum e ∧ Slice.enumSliceKind? es e = some k) ∧ τ = .int k) ∨
      ∃ q τ', t = .pointer q ∧ τ = .ptr τ' :=
  Lower.ctype_sliceV h

theorem scalar_access {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    q.quals.volatile = false ∧ (accessOf Target.x86_64_linux es q).isSome = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, hn, ht⟩ := slice_ty hτ
  refine ⟨?_, ?_⟩
  · exact hn
  · rcases ctype_slice ht with ⟨k, hk, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
    · cases k <;> first | rfl | simp [Slice.intKindOk] at hk
    · rw [Slice.accessOf_enum_slice hes]; cases k <;> first | rfl | simp [Slice.intKindOk] at hk
    · obtain ⟨t', _, _⟩ := q'
      cases t' <;> rfl

/-- A slice type is a scalar type (`C.IsScalar`): an integer or a
pointer. -/
theorem slice_isScalar {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType}
    (h : (Slice.QualType.slice? es q).isSome = true) : IsScalar T es q.ty := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩
  · trivial
  · simp [IsScalar, QualType.ty, Slice.enumSliceKind?_enumKind hes]
  · trivial

/-- A type with an integer kind that is not enumerated is an integer type. -/
theorem int_of_intKindIn {es : Array LeanCFrontend.Ast.EnumInfo} {t : CType} (h : ∃ k, intKindIn es t = some k)
    (hne : ∀ e, t ≠ .enum e) : ∃ k, t = .int k := by
  obtain ⟨k, hk⟩ := h
  cases t with
  | int k' => exact ⟨k', rfl⟩
  | enum e => exact absurd rfl (hne e)
  | _ => simp [intKindIn] at hk

/-- An integer type has its own kind in any enum table (`intKindIn`). -/
theorem intKindIn_of {es : Array LeanCFrontend.Ast.EnumInfo} {t : CType} (h : ∃ k, t = .int k) :
    ∃ k, intKindIn es t = some k := by
  obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩

/-- A slice type is not floating. -/
theorem slice_notFlt {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) : isFltTy q.ty = false := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> rfl

/-- The arguments of a typed call have slice types, none floating. -/
theorem argList_notFlt {X : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList X es qs = true → ∀ x ∈ es, isFltTy x.ty.ty = false
  | [], [], _, x, hx => by cases hx
  | e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · apply slice_notFlt; show (Typed.tyOf X.P.enums x).isSome = true; rw [h.1.1.2]; exact h.1.2
    · exact argList_notFlt h.2 x hx
  | [], _ :: _, h, _, _ => by simp [Typed.argList] at h
  | _ :: _, [], h, _, _ => by simp [Typed.argList] at h

/-- A slice type is no structure or union. -/
theorem slice_notComp {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) : ∀ c, q.ty ≠ .composite c := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro c hc <;> cases hc

/-- Nor is a slice type at the flag `vo` (`Slice.QualType.sliceV?` at
`true`, which admits `volatile`). -/
theorem sliceAt_notComp {es : Array EnumInfo} {vo : Bool} {q : QualType}
    (h : ((match vo with | false => Slice.QualType.slice? es q | true => Slice.QualType.sliceV? es q)).isSome = true) :
    ∀ c, q.ty ≠ .composite c := by
  cases vo
  · exact slice_notComp h
  · obtain ⟨t, qs, w⟩ := q
    intro c hc
    change t = .composite c at hc
    subst hc
    simp [Slice.QualType.sliceV?, Slice.CType.sliceV?] at h

/-- Nor floating, atomic or not. -/
theorem slice_notFltKind {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    ∀ fk, q.ty.nonAtomic ≠ .float fk := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro fk he <;> cases he

/-- Nor of atomic complex type. -/
theorem slice_notAtomicCplx {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    ∀ fk sz al, q.ty ≠ .atomic (.complex fk) sz al := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro fk sz al he <;> cases he

/-- Nor are the arguments of a typed call. -/
theorem argList_notComp {X : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList X es qs = true → ∀ x ∈ es, ∀ c, x.ty.ty ≠ .composite c
  | [], [], _, x, hx => by cases hx
  | e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · apply slice_notComp; show (Typed.tyOf X.P.enums x).isSome = true; rw [h.1.1.2]; exact h.1.2
    · exact argList_notComp h.2 x hx
  | [], _ :: _, h, _, _ => by simp [Typed.argList] at h
  | _ :: _, [], h, _, _ => by simp [Typed.argList] at h

/-- The result type of a well-formed function type is a slice type or
`void`, not floating. -/
theorem funType_notFlt {es : Array EnumInfo} {f : FunType} (hf : Typed.funTypeOk es f = true) : isFltTy f.ret.ty = false := by
  simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hf
  rcases hf.2 with h | h
  · exact slice_notFlt (Typed.sigTyOk_slice h)
  · generalize f.ret = q at h ⊢
    obtain ⟨t, _, _⟩ := q
    cases t <;> first | rfl | simp [Slice.isVoidTy] at h

/-- Nor a structure or union. -/
theorem funType_notComp {es : Array EnumInfo} {f : FunType} (hf : Typed.funTypeOk es f = true) : ∀ c, f.ret.ty ≠ .composite c := by
  simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hf
  rcases hf.2 with h | h
  · exact slice_notComp (Typed.sigTyOk_slice h)
  · generalize f.ret = q at h ⊢
    obtain ⟨t, _, _⟩ := q
    intro c hc; subst hc; simp [Slice.isVoidTy] at h

/-! ### Floating types (the floats slice) -/

/-- A floating type of the floats slice is `float` or `double`, with no
qualifier. -/
theorem flt?_inv {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    q.ty = .float k ∧ (k = .float ∨ k = .double) ∧ q.quals.volatile = false := by
  have hv := flt_notVolatile (t := q) (by rw [h]; rfl)
  obtain ⟨t, qs, w⟩ := q
  refine ⟨?_, ?_, hv⟩ <;> unfold Slice.QualType.flt? at h <;> split at h <;> (try split at h) <;> simp_all [QualType.ty]

theorem isFlt_inv {e : Ast.Expr} (h : Typed.isFlt e = true) :
    ∃ k, Slice.QualType.flt? e.ty = some k ∧ e.ty.ty = .float k ∧ (k = .float ∨ k = .double) ∧
      e.ty.quals.volatile = false := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  exact ⟨k, hk, flt?_inv hk⟩

/-- A floating type of the slice has an access, on x86-64. -/
theorem flt_access {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    (accessOf Target.x86_64_linux es q).isSome = true := by
  obtain ⟨ht, hk, -⟩ := flt?_inv h
  unfold accessOf; rw [ht]; rcases hk with rfl | rfl <;> rfl

theorem flt_isFlt {k : FloatKind} (hk : k = .float ∨ k = .double) : IsFlt Target.x86_64_linux (.float k) := by
  rcases hk with rfl | rfl <;> rfl

/-- An integer type of the slice has at most 64 bits on x86-64. -/
theorem sliceInt_inv {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {k : IntKind}
    (h : Slice.QualType.slice? es q = some (.int k)) : intKindIn es q.ty = some k ∧ IsInt64 Target.x86_64_linux es q.ty := by
  obtain ⟨t, qs, w, rfl, -, hs⟩ := slice_ty h
  rcases ctype_slice hs with ⟨k', hk, rfl | ⟨eId, rfl, hes⟩, he⟩ | ⟨q', τ', -, he⟩
  · cases he
    refine ⟨rfl, ?_⟩
    simp only [QualType.ty, IsInt64, intKindIn]
    cases k <;> simp_all [Slice.intKindOk] <;> decide
  · cases he
    have hi := Slice.intKindIn_enum_slice hes
    refine ⟨hi, ?_⟩
    simp only [QualType.ty, IsInt64, hi]
    cases k <;> simp_all [Slice.intKindOk] <;> decide
  · cases he

theorem fltArithOk_some {k : ArithKind} {o : Option FloatKind} (h : Typed.fltArithOk k o = true) :
    ∃ fk f, o = some fk ∧ fltFmt Target.x86_64_linux fk = some f ∧ arithFltOf Target.x86_64_linux k = some f := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> cases k <;> simp only [Typed.fltArithOk] at h <;>
    first | exact ⟨_, _, rfl, rfl, rfl⟩ | cases h

theorem fltCmpOk_some {k : CmpKind} {o : Option FloatKind} (h : Typed.fltCmpOk k o = true) :
    (cmpFltOf Target.x86_64_linux k).isSome = true := by
  rcases o with _ | ⟨_ | _ | _⟩ <;> cases k <;> simp only [Typed.fltCmpOk] at h <;> first | rfl | cases h

theorem fltOp_some {o : ArithOp} (h : Slice.fltOp o = true) : (fltBinOp o).isSome = true := by
  cases o <;> simp_all [Slice.fltOp, fltBinOp]

theorem fltQ_isFlt {q : QualType} (h : (Slice.QualType.flt? q).isSome = true) : IsFlt Target.x86_64_linux q.ty := by
  cases hq : Slice.QualType.flt? q with
  | none => rw [hq] at h; cases h
  | some fk => obtain ⟨ht, hk, -⟩ := flt?_inv hq; rw [ht]; exact flt_isFlt hk

theorem srcInt_int64 {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType}
    (h : (match Slice.QualType.slice? es q with | some (.int _) => true | _ => false) = true) :
    IsInt64 Target.x86_64_linux es q.ty := by
  cases hq : Slice.QualType.slice? es q with
  | none => rw [hq] at h; cases h
  | some τ =>
    cases τ with
    | int k => exact (sliceInt_inv hq).2
    | _ => rw [hq] at h; cases h

theorem dstInt_int64 {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType}
    (h : (match Slice.QualType.slice? es q with | some (.int kd) => kd != .bool | _ => false) = true) :
    IsInt64 Target.x86_64_linux es q.ty ∧ intKindIn es q.ty ≠ some .bool := by
  cases hq : Slice.QualType.slice? es q with
  | none => rw [hq] at h; cases h
  | some τ =>
    cases τ with
    | int k =>
      rw [hq] at h
      obtain ⟨ht, h64⟩ := sliceInt_inv hq
      refine ⟨h64, ?_⟩
      rw [ht]; intro he; simp only [Option.some.injEq] at he; subst he; exact absurd h (by decide)
    | _ => rw [hq] at h; cases h

/-- The conversions of the floats slice are the semantics'. -/
theorem fltConvOk_inSlice {es : Array LeanCFrontend.Ast.EnumInfo} {k : ConvKind} {src dst : QualType} (h : Slice.fltConvOk es k src dst = true) :
    ConvInSlice Target.x86_64_linux es k src.ty dst.ty := by
  have hb : ∀ a b : ConvKind, (a == b) = true ↔ a = b := by intro a b; cases a <;> cases b <;> decide
  unfold Slice.fltConvOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, hb] at h
  rcases h with (h | h) | h
  · have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have a := srcInt_int64 (es := es) h₁; have b := fltQ_isFlt h₂
    rcases h₃ with (rfl | rfl) | rfl <;> exact .inr (.inl ⟨by simp, a, b⟩)
  · have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have a := fltQ_isFlt h₁; have b := dstInt_int64 (es := es) h₂
    rcases h₃ with rfl | rfl <;> exact .inr (.inr (.inl ⟨by simp, a, b.1, b.2⟩))
  · have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have a := fltQ_isFlt h₁; have b := fltQ_isFlt h₂
    rcases h₃ with ((rfl | rfl) | rfl) | rfl <;> exact .inr (.inr (.inr (.inl ⟨by simp, a, b⟩)))

theorem optFk_beq : ∀ a b : Option FloatKind, (a == b) = true ↔ a = b := by
  intro a b; rcases a with _ | ⟨_ | _ | _⟩ <;> rcases b with _ | ⟨_ | _ | _⟩ <;> decide

theorem slice_noAbi {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    noAbiTy Target.x86_64_linux q.ty = false :=
  noAbiTy_false (slice_notFlt h)

theorem fltQ_noAbi {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    noAbiTy Target.x86_64_linux q.ty = false := by
  obtain ⟨ht, hk, -⟩ := flt?_inv h; rw [ht]; rcases hk with rfl | rfl <;> rfl

theorem fltQ_notComp {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    ∀ c, q.ty ≠ .composite c := by
  obtain ⟨ht, -, -⟩ := flt?_inv h; rw [ht]; intro c hc; cases hc

/-- A slice type has a `va_list` class and a chunk (`vaClass`,
`chunkOf`): an integer type of the slice is at most 8 bytes, a pointer
is 8. -/
theorem slice_va {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true)
    (hne : ∀ e, q.ty ≠ .enum e) :
    (vaClass Target.x86_64_linux q.ty).isSome = true ∧ (chunkOf Target.x86_64_linux #[] q.ty).isSome = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, hk, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩
  · cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨rfl, rfl⟩
  · exact absurd rfl (hne eId)
  · obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> exact ⟨rfl, rfl⟩

/-- So does a floating type of the slice (`float`, `double`). -/
theorem fltQ_va {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    (vaClass Target.x86_64_linux q.ty).isSome = true ∧ (chunkOf Target.x86_64_linux #[] q.ty).isSome = true := by
  obtain ⟨ht, hk, -⟩ := flt?_inv h; rw [ht]; rcases hk with rfl | rfl <;> exact ⟨rfl, rfl⟩


/-! ### Slice types at the flag `vo` of volatile lvalues

`Slice.QualType.sliceAt? vo`: `slice?`, or at `true`, `sliceV?`, which
admits `volatile` at every level; both are integer kinds of the slice
or pointers (`sliceAt_tyCases`). -/

theorem sliceAt_tyCases {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    (∃ k, Slice.intKindOk k = true ∧ (q.ty = .int k ∨ ∃ e, q.ty = .enum e ∧ Slice.enumSliceKind? es e = some k)) ∨
      ∃ q', q.ty = .pointer q' := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  cases vo
  · obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨k, hk, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩
    · exact .inl ⟨k, hk, .inl rfl⟩
    · exact .inl ⟨k, hk, .inr ⟨eId, rfl, hes⟩⟩
    · exact .inr ⟨q', rfl⟩
  · obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_tyP hτ
    rcases ctype_sliceVP ht with ⟨k, hk, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, -⟩
    · exact .inl ⟨k, hk, .inl rfl⟩
    · exact .inl ⟨k, hk, .inr ⟨eId, rfl, hes⟩⟩
    · exact .inr ⟨q', rfl⟩

theorem sliceAt_notFlt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    isFltTy q.ty = false := by
  rcases sliceAt_tyCases h with ⟨k, -, ht | ⟨_, ht, -⟩⟩ | ⟨q', ht⟩ <;> rw [ht] <;> rfl

theorem sliceAt_noAbi {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    noAbiTy Target.x86_64_linux q.ty = false :=
  noAbiTy_false (sliceAt_notFlt h)

theorem sliceAt_notCompNA {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    ∀ c, q.ty.nonAtomic ≠ .composite c := by
  rcases sliceAt_tyCases h with ⟨k, -, ht | ⟨_, ht, -⟩⟩ | ⟨q', ht⟩ <;> rw [ht] <;> intro c hc <;> cases hc

theorem sliceAt_notEnum {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true)
    (hne : ∀ e, q.ty ≠ .enum e) :
    ∀ e, q.ty.nonAtomic ≠ .enum e := by
  rcases sliceAt_tyCases h with ⟨k, -, ht | ⟨e', ht, -⟩⟩ | ⟨q', ht⟩
  · rw [ht]; intro e he; cases he
  · exact absurd ht (hne e')
  · rw [ht]; intro e he; cases he

theorem sliceAt_notAtomicCplx {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    ∀ fk sz al, q.ty ≠ .atomic (.complex fk) sz al := by
  rcases sliceAt_tyCases h with ⟨k, -, ht | ⟨_, ht, -⟩⟩ | ⟨q', ht⟩ <;> rw [ht] <;> intro fk sz al he <;> cases he

/-- A slice type at the flag `vo` has an access (`accessOf`). -/
theorem sliceAt_access {es : Array LeanCFrontend.Ast.EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    (accessOf Target.x86_64_linux es q).isSome = true := by
  obtain ⟨t, qs, w⟩ := q
  rcases sliceAt_tyCases h with ⟨k, hk, ht | ⟨e, ht, hes⟩⟩ | ⟨q', ht⟩ <;> simp only [QualType.ty] at ht <;> subst ht
  · cases k <;> first | rfl | simp [Slice.intKindOk] at hk
  · rw [Slice.accessOf_enum_slice hes]; cases k <;> first | rfl | simp [Slice.intKindOk] at hk
  · obtain ⟨t', _, _⟩ := q'
    cases t' <;> rfl

/-- A slice type at the flag `vo` has a `va_list` class and a chunk, as
`slice_va`. -/
theorem sliceAt_va {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true)
    (hne : ∀ e, q.ty ≠ .enum e) :
    (vaClass Target.x86_64_linux q.ty).isSome = true ∧ (chunkOf Target.x86_64_linux #[] q.ty).isSome = true := by
  rcases sliceAt_tyCases h with ⟨k, hk, ht | ⟨e, ht, -⟩⟩ | ⟨q', ht⟩
  · rw [ht]; cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨rfl, rfl⟩
  · exact absurd ht (hne e)
  · rw [ht]
    obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> exact ⟨rfl, rfl⟩

/-- The result type of a well-formed function type, at the flags `fl`
and `vo`: a slice type at `vo`, floating (at `fl := true`) or `void`. -/
theorem funType_ret {es : Array EnumInfo} {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk es f fl vo = true) :
    (Slice.QualType.sliceAt? es vo f.ret).isSome = true ∨ (Slice.QualType.flt? f.ret).isSome = true ∨
      Slice.isVoidTy f.ret = true := by
  cases fl with
  | false =>
    simp only [Typed.funTypeOk, Typed.sigTyOk, Bool.and_eq_true, Bool.or_eq_true] at hf
    rcases hf.2 with h | h
    · exact .inl h
    · exact .inr (.inr h)
  | true =>
    simp only [Typed.funTypeOk, Typed.sigTyOk, Bool.and_eq_true, Bool.or_eq_true] at hf
    rcases hf.2 with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- The result type of a well-formed function type, at either flag, is
not excluded by `noAbiTy`, and is no structure or union. -/
theorem funType_noAbiAt {es : Array EnumInfo} {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk es f fl vo = true) :
    noAbiTy Target.x86_64_linux f.ret.ty = false ∧ ∀ c, f.ret.ty ≠ .composite c := by
  rcases funType_ret hf with h | h | h
  · exact ⟨sliceAt_noAbi h, sliceAt_notComp h⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    exact ⟨fltQ_noAbi hk, fltQ_notComp hk⟩
  · generalize f.ret = q at h ⊢
    obtain ⟨t, _, _⟩ := q
    cases t <;> first | (simp [Slice.isVoidTy] at h; done) | exact ⟨rfl, fun c hc => by cases hc⟩

/-- Nor an atomic structure or union: a well-formed function type's
result is of the slice, floating or `void`, so not atomic. -/
theorem funType_retNotCompNA {es : Array EnumInfo} {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk es f fl vo = true) :
    ∀ c, f.ret.ty.nonAtomic ≠ .composite c := by
  intro c hc
  rcases funType_ret hf with h | h | h
  · exact sliceAt_notCompNA h c hc
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    rw [(flt?_inv hk).1] at hc; cases hc
  · generalize f.ret = q at h hc
    obtain ⟨t, _, _⟩ := q
    cases t <;> simp_all [Slice.isVoidTy, QualType.ty, CType.nonAtomic]

/-- A type that `Typed` checks is not enumerated (`t matches .enum _`
is false) is of no enumerated type. -/
theorem notEnum_of_match {t : CType} (h : (!(match t with | .enum _ => true | _ => false)) = true) :
    ∀ e, t ≠ .enum e := by
  rintro e rfl; simp at h

/-- The arguments of a typed call, at either flag, that are not of an
enumerated type have a `va_list` class and a chunk: their types are of
the slice, or floating at `true`. -/
theorem argList_vaAt {X : Typed.Ctx} {vo am : Bool} : ∀ {fl : Bool} {es : List Ast.Expr} {qs : List QualType},
    Typed.argList X es qs fl false vo am bf = true → ∀ x ∈ es, (∀ e, x.ty.ty ≠ .enum e) →
      (vaClass Target.x86_64_linux x.ty.ty).isSome = true ∧ (chunkOf Target.x86_64_linux #[] x.ty.ty).isSome = true
  | _, [], [], _, x, hx, _ => by cases hx
  | false, e :: es, q :: qs, h, x, hx, hne => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · have hs : (Slice.QualType.sliceAt? X.P.enums vo x.ty).isSome = true := by
        show (Typed.tyOf X.P.enums x vo).isSome = true; rw [h.1.1.2]; exact h.1.2
      exact sliceAt_va hs hne
    · exact argList_vaAt h.2 x hx hne
  | true, e :: es, q :: qs, h, x, hx, hne => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨⟨-, hsv⟩, hq⟩, -⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq, optFk_beq] at hsv
      rcases hq with hq | hq
      · have hs : (Slice.QualType.sliceAt? X.P.enums vo x.ty).isSome = true := by
          have h₁ := hsv.1; cases vo <;> simp only [Slice.QualType.sliceAt?] at h₁ hq ⊢ <;> rw [h₁] <;> exact hq
        exact sliceAt_va hs hne
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hk' : Slice.QualType.flt? x.ty = some k := by rw [hsv.2]; exact hk
        exact fltQ_va hk'
    · exact argList_vaAt h.2 x hx hne
  | fl, [], _ :: _, h, _, _, _ => by cases fl <;> simp [Typed.argList] at h
  | fl, _ :: _, [], h, _, _, _ => by cases fl <;> simp [Typed.argList] at h

/-- No argument of a typed call past its type's parameters is of an
enumerated type (`Typed.callArity`). -/
theorem callArity_notEnum {fty : FunType} {args : Array Ast.Expr} (h : Typed.callArity fty args = true) :
    ∀ x ∈ args.toList.drop fty.params.length, ∀ e, x.ty.ty ≠ .enum e := by
  intro x hx e he
  simp only [Typed.callArity, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 x hx
  simp [he, Slice.CType.enumVal] at this

/-- The arguments of a typed call past its type's parameters (a variadic
call's trailing ones) have a `va_list` class and a chunk. -/
theorem argList_vaTrail {X : Typed.Ctx} {vo fl am : Bool} {fty : FunType} {args : Array Ast.Expr} {qs : List QualType}
    (h : Typed.argList X args.toList qs fl false vo am bf = true) (ha : Typed.callArity fty args = true) :
    ∀ x ∈ args.toList.drop fty.params.length,
      (vaClass Target.x86_64_linux x.ty.ty).isSome = true ∧ (chunkOf Target.x86_64_linux #[] x.ty.ty).isSome = true :=
  fun x hx => argList_vaAt h x (List.mem_of_mem_drop hx) (callArity_notEnum ha x hx)

/-- The arguments of a typed call, at either flag, have types `noAbiTy`
does not exclude, and none is a structure or union. -/
theorem argList_noAbiAt {X : Typed.Ctx} {vo am : Bool} : ∀ {fl : Bool} {es : List Ast.Expr} {qs : List QualType},
    Typed.argList X es qs fl false vo am bf = true → ∀ x ∈ es, noAbiTy Target.x86_64_linux x.ty.ty = false ∧ ∀ c, x.ty.ty ≠ .composite c
  | _, [], [], _, x, hx => by cases hx
  | false, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · have hs : (Slice.QualType.sliceAt? X.P.enums vo x.ty).isSome = true := by
        show (Typed.tyOf X.P.enums x vo).isSome = true; rw [h.1.1.2]; exact h.1.2
      exact ⟨sliceAt_noAbi hs, sliceAt_notComp hs⟩
    · exact argList_noAbiAt h.2 x hx
  | true, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨⟨-, hsv⟩, hq⟩, -⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq, optFk_beq] at hsv
      rcases hq with hq | hq
      · have hs : (Slice.QualType.sliceAt? X.P.enums vo x.ty).isSome = true := by
          have h₁ := hsv.1; cases vo <;> simp only [Slice.QualType.sliceAt?] at h₁ hq ⊢ <;> rw [h₁] <;> exact hq
        exact ⟨sliceAt_noAbi hs, sliceAt_notComp hs⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hk' : Slice.QualType.flt? x.ty = some k := by rw [hsv.2]; exact hk
        exact ⟨fltQ_noAbi hk', fltQ_notComp hk'⟩
    · exact argList_noAbiAt h.2 x hx
  | fl, [], _ :: _, h, _, _ => by cases fl <;> simp [Typed.argList] at h
  | fl, _ :: _, [], h, _, _ => by cases fl <;> simp [Typed.argList] at h

theorem int_ty {es : Array EnumInfo} {q : QualType} (h : Typed.qIsInt es q = true) : ∃ k, intKindIn es q.ty = some k := by
  simp only [Typed.qIsInt, beq_iff_eq] at h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, h'⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, Slice.intKindIn_enum_slice hes⟩
  · cases h'

theorem intTy_ty {es : Array EnumInfo} {q : QualType} (h : Typed.qIsIntTy es q = true) : ∃ k, intKindIn es q.ty = some k := by
  unfold Typed.qIsIntTy at h
  split at h
  · rename_i τ hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, h'⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, Slice.intKindIn_enum_slice hes⟩
    · cases h'
  · cases h

theorem isIntTy_scalar {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isIntTy es e = true) : (Slice.QualType.slice? es e.ty).isSome = true := by
  unfold Typed.isIntTy Typed.qIsIntTy at h
  split at h
  · rename_i h'; simp [h']
  · cases h

theorem isIntTy_q {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isIntTy es e = true) : Typed.qIsIntTy es e.ty = true := h

theorem ptrTy_ty {es : Array EnumInfo} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? es q = some (.ptr τ)) :
    ∃ p, q.ty = .pointer p := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, h'⟩ | ⟨q', τ', rfl, -⟩
  · cases h'
  · cases h'
  · exact ⟨_, rfl⟩

theorem arithOk_isSome {k : ArithKind} {τ : Option Slice.Ty} (h : Typed.arithOk k τ = true) :
    (arithIntOf k).isSome = true := by
  unfold Typed.arithOk at h
  split at h
  · rename_i ik
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2]
    unfold Typed.kindOf; split <;> rfl
  · cases h

theorem cmpOk_int {k : CmpKind} {τ : Option Slice.Ty} (h : Typed.cmpOk k τ = true) : cmpIsInt k = true := by
  unfold Typed.cmpOk at h
  split at h
  · rename_i ik
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2]
    split <;> rfl
  · cases h

theorem ptr_ty {es : Array EnumInfo} {q : QualType} (h : Typed.qIsPtr es q = true) : ∃ q', q.ty = .pointer q' := by
  unfold Typed.qIsPtr at h
  split at h
  · cases h
  · rename_i τ hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, h'⟩ | ⟨q', τ', rfl, -⟩
    · cases h'
    · cases h'
    · exact ⟨_, rfl⟩
  · cases h

theorem fnPtr_ty {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsFnPtr es q vo = true) : ∃ q', q.ty = .pointer q' := by
  have h' : (Slice.QualType.sliceAt? es vo q).any Slice.Ty.isFnPtr = true := by cases vo <;> exact h
  obtain ⟨τ, hτ⟩ := Proof.Lower.fnPtrTy_ptr h'
  obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_tyP (Proof.Lower.sliceV_of_sliceAt hτ)
  rcases ctype_sliceVP ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, hx⟩ | ⟨q', τ', rfl, -⟩
  · cases hx
  · cases hx
  · exact ⟨_, rfl⟩

theorem voidPtr_ty {q : QualType} (h : Typed.qIsVoidPtr q = true) : ∃ q', q.ty = .pointer q' := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | pointer q' => exact ⟨q', rfl⟩
  | _ => simp [Typed.qIsVoidPtr, fromVoidPtr, QualType.ty] at h

/-- The type of a pointer conversion `Typed` admits is a pointer. -/
theorem ptrConv_ty {es : Array EnumInfo} {q : QualType} (h : (Typed.qIsPtr es q || Typed.qIsVoidPtr q) = true) :
    ∃ q', q.ty = .pointer q' := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ptr_ty h
  · exact voidPtr_ty h

theorem isInt_scalar {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isInt es e = true) : (Slice.QualType.slice? es e.ty).isSome = true := by
  simp only [Typed.isInt, Typed.tyOf, beq_iff_eq] at h; simp [h]

theorem isPtr_scalar {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isPtr es e = true) : (Slice.QualType.slice? es e.ty).isSome = true := by
  unfold Typed.isPtr Typed.tyOf at h
  split at h
  · cases h
  · rename_i h'; simp [h']
  · cases h

theorem isPtr_q {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isPtr es e = true) : Typed.qIsPtr es e.ty = true := h

theorem isInt_q {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isInt es e = true) : Typed.qIsInt es e.ty = true := h

/-! ### The typing facts at the flag `vo`

`Typed`'s type tests at `vo` (`sliceAt? vo`: `slice?`, or `sliceV?`,
which admits `volatile` at every level) have the shapes they have at
`false`; only a top-level `volatile` differs, which `NodeInSlice` asks
of an access's lvalue and `VolOK` of a volatile one. -/

theorem intTyAt_ty {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsIntTy es q vo = true) : ∃ k, intKindIn es q.ty = some k := by
  cases vo with
  | false => exact intTy_ty h
  | true =>
    unfold Typed.qIsIntTy at h
    split at h
    · rename_i τ hτ
      obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_tyP hτ
      rcases ctype_sliceVP ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q', τ', rfl, h'⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, Slice.intKindIn_enum_slice hes⟩
      · cases h'
    · cases h

theorem intTyAt_scalar {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsIntTy es q vo = true) :
    (Slice.QualType.sliceAt? es vo q).isSome = true := by
  unfold Typed.qIsIntTy at h
  split at h
  · rename_i h'; exact Option.isSome_iff_exists.2 ⟨_, h'⟩
  · cases h

theorem ptrAt_ty {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsPtr es q vo = true) : ∃ q', q.ty = .pointer q' := by
  cases vo with
  | false => exact ptr_ty h
  | true =>
    unfold Typed.qIsPtr at h
    split at h
    · cases h
    · rename_i τ _ hτ
      obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_tyP hτ
      rcases ctype_sliceVP ht with ⟨_, -, rfl | ⟨eId, rfl, hes⟩, h'⟩ | ⟨q', τ', rfl, -⟩
      · cases h'
      · cases h'
      · exact ⟨_, rfl⟩
    · cases h

theorem ptrAt_scalar {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsPtr es q vo = true) :
    (Slice.QualType.sliceAt? es vo q).isSome = true := by
  unfold Typed.qIsPtr at h
  split at h
  · cases h
  · rename_i _ h'; exact Option.isSome_iff_exists.2 ⟨_, h'⟩
  · cases h

theorem ptrConvAt_ty {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Typed.qIsPtr es q vo || Typed.qIsVoidPtr q) = true) :
    ∃ q', q.ty = .pointer q' := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ptrAt_ty h
  · exact voidPtr_ty h

/-- A slice type at the flag `vo` is a scalar type, not complex. -/
theorem sliceAt_isScalar {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    IsScalar T es q.ty := by
  rcases sliceAt_tyCases h with ⟨k, -, ht | ⟨_, ht, hes⟩⟩ | ⟨q', ht⟩ <;> rw [ht]
  · trivial
  · simp [IsScalar, Slice.enumSliceKind?_enumKind hes]
  · trivial

theorem sliceAt_notCplx {es : Array EnumInfo} {T : Target} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    ¬ IsCplx T q.ty := by
  rcases sliceAt_tyCases h with ⟨k, -, ht | ⟨_, ht, -⟩⟩ | ⟨q', ht⟩ <;> rw [ht] <;> exact id

/-- **An access at `vo` of a volatile lvalue is a volatile access**
(`VolOK`'s facts): at `vo := false` none is typed (`slice?` refuses a
volatile type); at `true` the node's type and the lvalue's have one
slice type, as `VolOK` asks. -/
theorem volOK_facts {es : Array LeanCFrontend.Ast.EnumInfo} {vo : Bool} {ty q : QualType} (hs : (Slice.QualType.sliceAt? es vo q).isSome = true)
    (he : Slice.QualType.sliceAt? es vo ty = Slice.QualType.sliceAt? es vo q) (hv : q.quals.volatile = true) :
    q.quals.volatile = true ∧ (∃ τ, Slice.QualType.sliceV? es ty = some τ ∧ Slice.QualType.sliceV? es q = some τ) ∧
      (accessOf Target.x86_64_linux es q).isSome = true ∧ ¬ IsCplx Target.x86_64_linux q.ty := by
  cases vo with
  | false => rw [(scalar_access hs).1] at hv; cases hv
  | true =>
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨hv, ⟨τ, he.trans hτ, hτ⟩, sliceAt_access hs, sliceAt_notCplx hs⟩

/-! ### The variably modified views (`vla := true`)

At `vla := true`, the arms of `Typed.node'` that consult it (the lvalue
conversion, the assignment of a scalar, the pointer conversions and
comparisons) give a value its variably modified view
(`Slice.QualType.vmSlice?`): an integer or enumerated type of the slice,
or a pointer, to a variable length array too (`int (*)[n]`). -/

/-- A variably modified view is of a non-volatile integer type of the
slice, an enumerated type of the slice, or a pointer. -/
theorem vm_tyCases {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.vmSlice? es q).isSome = true) :
    q.quals.volatile = false ∧ ((∃ k, Slice.intKindOk k = true ∧ (q.ty = .int k ∨
      ∃ e, q.ty = .enum e ∧ Slice.enumSliceKind? es e = some k)) ∨ ∃ q', q.ty = .pointer q') := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.vmSlice?] at h
  split at h
  · rename_i hq
    refine ⟨by simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1.1, ?_⟩
    cases t with
    | int k =>
      simp only [Slice.CType.vmSlice?] at h
      split at h
      · rename_i hk; exact .inl ⟨k, hk, .inl rfl⟩
      · cases h
    | enum e =>
      simp only [Slice.CType.vmSlice?, Option.isSome_map] at h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
      exact .inl ⟨k, (Slice.enumSliceKind?_ok hk), .inr ⟨e, rfl, hk⟩⟩
    | pointer q' => exact .inr ⟨q', rfl⟩
    | _ => simp [Slice.CType.vmSlice?] at h
  · cases h

theorem vm_access {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.vmSlice? es q).isSome = true) :
    q.quals.volatile = false ∧ (accessOf Target.x86_64_linux es q).isSome = true := by
  refine ⟨(vm_tyCases h).1, ?_⟩
  obtain ⟨t, qs, w⟩ := q
  rcases (vm_tyCases h).2 with ⟨k, hk, ht | ⟨e, ht, hes⟩⟩ | ⟨q', ht⟩ <;> simp only [QualType.ty] at ht <;> subst ht
  · cases k <;> first | rfl | simp [Slice.intKindOk] at hk
  · rw [Slice.accessOf_enum_slice hes]; cases k <;> first | rfl | simp [Slice.intKindOk] at hk
  · obtain ⟨t', _, _⟩ := q'
    cases t' <;> rfl

theorem vptr_ty {es : Array EnumInfo} {q : QualType} (h : Typed.qIsVPtr es q = true) : ∃ q', q.ty = .pointer q' := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | pointer q' => exact ⟨q', rfl⟩
  | int k =>
    simp only [Typed.qIsVPtr, Slice.QualType.vmSlice?, Slice.CType.vmSlice?] at h
    split at h <;> (try split at h) <;> simp_all
  | enum e =>
    simp only [Typed.qIsVPtr, Slice.QualType.vmSlice?, Slice.CType.vmSlice?] at h
    split at h <;> simp_all
  | _ => simp [Typed.qIsVPtr, Slice.QualType.vmSlice?, Slice.CType.vmSlice?] at h

theorem isVPtr_ty {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isVPtr es e = true) : ∃ q', e.ty.ty = .pointer q' :=
  vptr_ty (q := e.ty) h

/-- An operand `Typed.isVPtr` accepts has a variably modified view
(`vmSlice?` succeeds on its type). -/
theorem isVPtr_vm {es : Array EnumInfo} {e : Ast.Expr} (h : Typed.isVPtr es e = true) :
    (Slice.QualType.vmSlice? es e.ty).isSome = true := by
  unfold Typed.isVPtr Typed.vtyOf at h
  split at h <;> simp_all

/-- The arguments of a call typed at `vla := true` have types `noAbiTy`
does not exclude, none a structure or union, and those not of an
enumerated type a `va_list` class and a chunk: their variably modified
views are integer or enumerated types of the slice or pointers, or at
`floats`, floating. -/
theorem argList_factsV {X : Typed.Ctx} {fl vo am : Bool} : ∀ {es : List Ast.Expr} {qs : List QualType},
    Typed.argList X es qs fl true vo am bf = true → ∀ x ∈ es,
      noAbiTy Target.x86_64_linux x.ty.ty = false ∧ (∀ c, x.ty.ty ≠ .composite c) ∧
        ((∀ e, x.ty.ty ≠ .enum e) →
          (vaClass Target.x86_64_linux x.ty.ty).isSome = true ∧ (chunkOf Target.x86_64_linux #[] x.ty.ty).isSome = true)
  | [], [], _, x, hx => by cases hx
  | e :: es, q :: qs, h, x, hx => by
    have h' := h
    simp only [Typed.argList, Bool.and_eq_true] at h'
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨-, hsv⟩, hq⟩ := h'.1
      simp only [Typed.sameValV, Bool.and_eq_true, beq_iff_eq, optFk_beq] at hsv
      rcases Bool.or_eq_true_iff.1 hq with hq | hq
      · rcases (vm_tyCases (q := x.ty) (by rw [hsv.1]; exact hq)).2 with ⟨k, hk, ht | ⟨e', ht, -⟩⟩ | ⟨q', ht⟩
        · rw [ht]; cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
        · rw [ht]; exact ⟨rfl, by simp, fun hne => absurd rfl (hne e')⟩
        · rw [ht]
          obtain ⟨t', qs', w'⟩ := q'
          cases t' <;> exact ⟨rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
      · simp only [Bool.and_eq_true] at hq
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq.2
        have hk' : Slice.QualType.flt? x.ty = some k := by rw [hsv.2]; exact hk
        exact ⟨fltQ_noAbi hk', fltQ_notComp hk', fun _ => fltQ_va hk'⟩
    · exact argList_factsV h'.2 x hx
  | [], _ :: _, h, _, _ => by cases fl <;> simp [Typed.argList] at h
  | _ :: _, [], h, _, _ => by cases fl <;> simp [Typed.argList] at h

/-- A function type of `funTypeOkV` returns a type `noAbiTy` does not
exclude, no structure or union. -/
theorem funTypeV_noAbi {es : Array EnumInfo} {f : FunType} {fl : Bool} (hf : Typed.funTypeOkV es f fl = true) :
    noAbiTy Target.x86_64_linux f.ret.ty = false ∧ ∀ c, f.ret.ty ≠ .composite c := by
  simp only [Typed.funTypeOkV, Bool.and_eq_true, Bool.or_eq_true] at hf
  rcases hf.2 with (h | ⟨-, h⟩) | h
  · exact ⟨sliceAt_noAbi (vo := false) h, sliceAt_notComp (vo := false) h⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    exact ⟨fltQ_noAbi hk, fltQ_notComp hk⟩
  · generalize f.ret = q at h ⊢
    obtain ⟨t, _, _⟩ := q
    cases t <;> first | (simp [Slice.isVoidTy] at h; done) | exact ⟨rfl, fun c hc => by cases hc⟩

/-! ### Expressions -/

variable {L : Linked} {a : Act} {P : Program} {B : List String}

/-- What the induction needs of the context: the target, the names in
scope bound, and the globals the unit uses resolved. -/
structure SCtx (L : Linked) (a : Act) (P : Program) (B : List String) : Prop where
  target : L.target = Target.x86_64_linux
  bound : ∀ x ∈ B, (a.locals x).isSome
  resolve : ∀ s, (declLinkage P s).isSome → s ∈ usedSyms P → (L.resolve a.unit s).isSome
  /-- A string literal of the unit has its block. -/
  str : ∀ s, P.strings.any (·.symbol == s) = true → (L.strBlock a.unit s).isSome
  /-- The unit's composite table is the program's. -/
  comps : L.comps a.unit = P.composites
  /-- And its enum table. -/
  enums : L.enums a.unit = P.enums

/-- `GEAt` of an expression that is not itself a bit-field designator:
the static facts' conclusion of an expression `Typed` types as a value
or a designator (`Typed.expr`, `Typed.lvalue`; neither types a
`.bitField`, which only `Typed.bfLvalue` types, as the operand of an
access). An operand of this kind never needs its parent's `BfKids`. -/
def GEN (L : Linked) (a : Act) (bf : Bool) (e : Ast.Expr) : Prop := GEAt L a bf e ∧ ¬ IsBfD (.src e)

/-- A node `NodeOK` admits is no bit-field designator. -/
theorem nodeOK_nob {T : Target} {cs : Array Composite} {es : Array EnumInfo} {n : ExprNode} {ty ty' : QualType}
    {c : ValueCat} {l : SrcPos} (h : NodeOK T cs es n ty) : ¬ IsBfD (.src (.mk n ty' c l)) := by
  cases n
  case bitField =>
    rcases h with h | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h⟩ | h | h | h <;> simp_all [NodeInSlice, AggOK, VolOK, AtomOK]
  all_goals simp [IsBfD]

theorem GEN.localVar {x ty cat loc} (h : (a.locals x).isSome) : GEN L a bf (.mk (.var (.local x)) ty cat loc) :=
  ⟨.localVar h, by simp [IsBfD]⟩
theorem GEN.globalVar {s ty cat loc} (h : (L.resolve a.unit s).isSome) : GEN L a bf (.mk (.var (.global s)) ty cat loc) :=
  ⟨.globalVar h, by simp [IsBfD]⟩
theorem GEN.stringLit {s ty cat loc} (h : (L.strBlock a.unit s).isSome) : GEN L a bf (.mk (.stringLit s) ty cat loc) :=
  ⟨.stringLit h, by simp [IsBfD]⟩
theorem GEN.intConst {v ty cat loc} : GEN L a bf (.mk (.intConst v) ty cat loc) := ⟨.intConst, by simp [IsBfD]⟩
theorem GEN.floatConst {n ty cat loc fk f v} (h₁ : ty.ty = .float fk) (h₂ : fltFmt L.target fk = some f)
    (h₃ : fltConst f n = some v) : GEN L a bf (.mk (.floatConst n) ty cat loc) := ⟨.floatConst h₁ h₂ h₃, by simp [IsBfD]⟩
theorem GEN.sizeofType {t v e ty cat loc} : GEN L a bf (.mk (.sizeofType t v e) ty cat loc) := ⟨.sizeofType, by simp [IsBfD]⟩
theorem GEN.alignofType {t v e ty cat loc} : GEN L a bf (.mk (.alignofType t v e) ty cat loc) := ⟨.alignofType, by simp [IsBfD]⟩

/-- `GE.node'` at every `bf`, of operands none of which is a bit-field
designator (`GEN`). -/
theorem GEN.node' {n ty cat loc es} (hk : kidsOf n = some es)
    (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty) (hes : ∀ e ∈ es, GEN L a bf e)
    (hseq : ∀ e ∈ seqRest n, GEN L a bf e)
    (hv : VolOK L.target (L.enums a.unit) n ty → VolKids n (es.map .src) := by intro hv; simp [VolOK] at hv)
    (hat : AtomOK L.target (L.enums a.unit) n → AtomKids n (es.map .src) := by atom_kids_tac)
    (hvm : VmSzOK n := by vm_sz_tac) :
    GEN L a bf (.mk n ty cat loc) :=
  ⟨.node hk hn (fun e he => (hes e he).1) (fun e he => (hseq e he).1) hv hat hvm
    (fun _ => ⟨BfKids.of_none (nob_map_src fun e he => (hes e he).2), fun e he => (hseq e he).2⟩), nodeOK_nob hn⟩

/-- `GEAt.vm` of operands none of which is a bit-field designator. -/
theorem GEN.vm {n ty cat loc es} (hk : vmKids n = some es) (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty)
    (hes : ∀ e ∈ es, GEN L a bf e) (hseq : ∀ e ∈ seqRest n, GEN L a bf e) (hvm : VmSzOK n) :
    GEN L a bf (.mk n ty cat loc) :=
  ⟨.vm hk hn (fun e he => (hes e he).1) (fun e he => (hseq e he).1) hvm
    (fun _ => ⟨fun e he => (hes e he).2, fun e he => (hseq e he).2⟩), nodeOK_nob hn⟩

/-- An access of a bit-field at `bf := true` (`BfAcc`): its first
operand `k` may be a bit-field designator, of an access of the shape
`BfShape`; its other operands are not (`GEN`). -/
theorem GEN.bfAcc {n ty cat loc} {k : Ast.Expr} {ks : List Ast.Expr} (hk : kidsOf n = some (k :: ks))
    (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty) (hkd : GEAt L a true k) (hks : ∀ e ∈ ks, GEN L a true e)
    (hseq : seqRest n = []) (hacc : BfAcc L.target (L.enums a.unit) n) (hsh : BfShape n ((k :: ks).map .src))
    (hv : VolOK L.target (L.enums a.unit) n ty → VolKids n ((k :: ks).map .src) := by intro hv; simp [VolOK] at hv)
    (hat : AtomOK L.target (L.enums a.unit) n → AtomKids n ((k :: ks).map .src) := by atom_kids_tac)
    (hvm : VmSzOK n := by vm_sz_tac) :
    GEN L a true (.mk n ty cat loc) :=
  ⟨.node hk hn (by simpa using ⟨hkd, fun e he => (hks e he).1⟩) (by simp [hseq]) hv hat hvm
    (fun _ => ⟨⟨fun _ => ⟨hacc, hsh⟩, by simpa using fun e he => (hks e he).2⟩, by simp [BfSeq, hseq]⟩), nodeOK_nob hn⟩

/-- The member a bit-field designator `Typed.bfLvalue` types is a
non-volatile integer field (`BfDOK`) of a designator (`LvSrc`). -/
theorem bfLvalue_facts {X : Typed.Ctx} {x : Ast.Expr} {c i : Nat} {bty : QualType} {c₀ l₀} {fl vl vo am : Bool}
    (h : Typed.bfLvalue X (.mk (.bitField x c i) bty c₀ l₀) fl vl vo am = true) :
    Typed.lvalue X x fl vl vo am true = true ∧ BfDOK bty := by
  simp only [Typed.bfLvalue, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hx, -⟩, -⟩, -⟩, hv⟩, hm⟩ := h
  refine ⟨hx, hv, ?_⟩
  unfold Typed.bfMemberOk at hm
  split at hm
  · split at hm
    · rename_i k _
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨_, hm.1.1.1.1.1.1.1.1⟩
    · cases hm
  · cases hm

abbrev IHE (L : Linked) (a : Act) (P : Program) (B : List String) (fl vo : Bool) (e : Ast.Expr) : Prop :=
  Typed.expr (ctxOf P a) e fl false vo = true → scE P.enums B e = true → (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GE L a e

abbrev IHL (L : Linked) (a : Act) (P : Program) (B : List String) (fl vo : Bool) (e : Ast.Expr) : Prop :=
  Typed.lvalue (ctxOf P a) e fl false vo = true → scE P.enums B e = true → (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GE L a e

/-- `IHE` at the flag `vla` (`vl`): at `true`, of an expression without
the forms the progress invariant excludes at `va` (`Expr.hasVlaStore`,
the guard of `GoodSAt`). -/
abbrev IHEV (L : Linked) (a : Act) (P : Program) (B : List String) (fl vl vo am bf : Bool) (e : Ast.Expr) : Prop :=
  Typed.expr (ctxOf P a) e fl vl vo am bf = true → (vl = true → Expr.hasVlaStore e = false) → scE P.enums B e = true →
    (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GEN L a bf e

/-- `IHL` at the flag `vla`, as `IHEV`. -/
abbrev IHLV (L : Linked) (a : Act) (P : Program) (B : List String) (fl vl vo am bf : Bool) (e : Ast.Expr) : Prop :=
  Typed.lvalue (ctxOf P a) e fl vl vo am bf = true → (vl = true → Expr.hasVlaStore e = false) → scE P.enums B e = true →
    (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GEN L a bf e

set_option hygiene false in
/-- The guard (`Expr.hasVlaStore`) of an operand, from its node's `hg`. -/
local macro "vla_guard" : tactic => `(tactic| (
  intro hv; have hg' := hg hv
  simp only [Expr.hasVlaStore, ExprNode.kidsVlaStore, Expr.argsVlaStore, Expr.listVlaStore, excludedNode,
    Bool.false_or, Bool.or_false, Bool.or_eq_false_iff] at hg'
  first
    | exact hg'
    | simp only [hg', Expr.hasVlaStore, ExprNode.kidsVlaStore, Expr.argsVlaStore, Expr.listVlaStore, excludedNode,
        Bool.false_or, Bool.or_false]))

set_option hygiene false in
/-- The guard (`Expr.hasVlaStore`) of a bit-field designator's operand,
from its access's `hg`. -/
local macro "bf_guard" : tactic => `(tactic| (
  intro hv; have hg' := hg hv
  simp only [Expr.hasVlaStore, ExprNode.kidsVlaStore, Expr.argsVlaStore, Expr.listVlaStore, excludedNode,
    Bool.false_or, Bool.or_false, Bool.or_eq_false_iff] at hg'
  simp_all))

/-- `scE` of a bit-field designator's operand. -/
local macro "bf_sc " h:term : tactic => `(tactic| simpa [scE, scN] using $h)

/-- The references of a bit-field designator's operand. -/
local macro "bf_refs " h:term : tactic => `(tactic| simpa [exprRefs, nodeRefs] using $h)

theorem refs_sub {xs ys : List String} {P : Program} (h : ∀ s ∈ xs ++ ys, s ∈ usedSyms P) :
    (∀ s ∈ xs, s ∈ usedSyms P) ∧ ∀ s ∈ ys, s ∈ usedSyms P :=
  ⟨fun s hs => h s (List.mem_append_left _ hs), fun s hs => h s (List.mem_append_right _ hs)⟩

/-- A byte swap or bit count the typing accepts is a node of the slice. -/
theorem bit_nodeInSlice {nm : String} {fe : Bool} {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {b : Builtin} {args : Array Ast.Expr} {ty : QualType} {arg res}
    (h : Typed.bitBuiltinOk b arg res = true) : NodeInSlice T es (.builtin b args nm fe) ty := by
  cases b <;> simp_all [Typed.bitBuiltinOk, NodeInSlice, bitWidthOk]

/-- A designator `Typed.lvalue` accepts evaluates only to a designator
(`LvSrc`), at every flag: the operand shape of a volatile access
(`VolKids`) comes from the typing. -/
theorem lvSrc_of_lvalue {X : Typed.Ctx} {fl vl vo am : Bool} : ∀ (e : Ast.Expr), Typed.lvalue X e fl vl vo am bf = true → LvSrc e
  | ⟨n, ty, c, l⟩, h => by
    cases n with
    | var v => exact .var
    | stringLit s => exact .stringLit
    | deref e sb => exact .deref
    | member e ci i =>
      simp only [Typed.lvalue, Bool.and_eq_true] at h
      exact .member (lvSrc_of_lvalue e h.1.1)
    | _ => cases vl <;> cases am <;> simp [Typed.lvalue] at h

/-- An expression `Typed` types as a value is not a designator. -/
theorem notLv_of_expr {X : Typed.Ctx} {e : Ast.Expr} {fl vo am : Bool} (h : Typed.expr X e fl false vo am bf = true) :
    NotLv (.src e) := by
  obtain ⟨n, ty, c, l⟩ := e
  cases fl <;> cases vo <;> cases am <;> cases n <;> simp_all [NotLv, Typed.expr, Typed.node', Typed.fltNode, Typed.nodeF]

/-- At `vla := true`, of an expression that is not a type name's bound
(`vlaBoundExpr`): `NotLv` does not hold of that wrapper before its
`rest` is evaluated, whatever `rest` is; the guard `Expr.hasVlaStore`
excludes it. -/
theorem notLv_of_exprAt {X : Typed.Ctx} {e : Ast.Expr} {fl vl vo am : Bool} (h : Typed.expr X e fl vl vo am bf = true)
    (hg : vl = true → Expr.hasVlaStore e = false) : NotLv (.src e) := by
  cases vl
  · exact notLv_of_expr h
  · obtain ⟨n, ty, c, l⟩ := e
    have hg := hg rfl
    cases n
    case vlaBoundExpr => simp [Expr.hasVlaStore, excludedNode] at hg
    all_goals cases fl <;> cases vo <;> cases am <;> simp_all [NotLv, Typed.expr, Typed.node', Typed.fltNode, Typed.nodeF]

/-- A `va_arg` type the intake admits (`Slice.vaArgTyMsg?`) has a
class and a chunk on x86-64 Linux (`NodeInSlice` at `.vaArg`). -/
theorem vaArg_inSlice {es : Array EnumInfo} {t : CType} (h : (Slice.vaArgTyMsg? t).isNone = true) :
    Target.x86_64_linux.vaList = .sysvX86_64 ∧ (vaClass Target.x86_64_linux t).isSome ∧
      (chunkOf Target.x86_64_linux es t).isSome := by
  unfold Slice.vaArgTyMsg? at h
  split at h
  all_goals first | cases h | skip
  all_goals refine ⟨rfl, ?_, ?_⟩
  all_goals first | rfl | (rename_i q; obtain ⟨t, _, _⟩ := q; cases t <;> rfl)

/-- The object of an atomic operation `Typed` types at `atom := true`
(`Typed.atomTyOf`) has a lock-free access, and its lvalue type has no
`volatile` qualifier (`atomicAccessNV`; the bytes it designates may
still be marked volatile, a hit). -/
theorem atomTyOf_nv {X : Typed.Ctx} {obj : Ast.Expr} (h : (Typed.atomTyOf X obj).isSome = true) :
    (atomicAccessNV X.T X.P.enums obj.ty).isSome = true := by
  cases hc : (atomicAccessNV X.T X.P.enums obj.ty).isSome
  · simp [Typed.atomTyOf, hc] at h
  · rfl

theorem atomTyOf_access {X : Typed.Ctx} {obj : Ast.Expr} (h : (Typed.atomTyOf X obj).isSome = true) :
    (atomicAccessOf X.T X.P.enums obj.ty).isSome = true := by
  have h' := atomTyOf_nv h
  unfold atomicAccessNV at h'
  split at h' <;> simp_all

/-- A `va_arg` type the intake admits with the enum table `es`
(`Slice.vaArgTyMsgIn?`): an enumerated one has its compatible integer
type's class (`vaTy`) and chunk. -/
theorem vaArg_inSliceIn {es : Array EnumInfo} {t : CType} (h : (Slice.vaArgTyMsgIn? es t).isNone = true) :
    Target.x86_64_linux.vaList = .sysvX86_64 ∧ (vaClass Target.x86_64_linux (vaTy es t)).isSome ∧
      (chunkOf Target.x86_64_linux es t).isSome := by
  cases t with
  | enum e =>
    simp only [Slice.vaArgTyMsgIn?] at h
    cases hk : Frontend.Slice.enumSliceKind? es e with
    | none => simp [hk] at h
    | some k =>
      have hm : (Slice.vaArgTyMsg? (.int k)).isNone = true := by
        simp only [hk] at h; split at h <;> simp_all
      have hek := Frontend.Slice.enumSliceKind?_enumKind hk
      have hs := vaArg_inSlice (es := es) hm
      refine ⟨rfl, by simpa [vaTy, hek] using hs.2.1, ?_⟩
      rw [Frontend.Slice.chunkOf_enum_slice hk]; exact hs.2.2
  | _ => exact vaArg_inSlice (es := es) h

theorem ge_one {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {e : Ast.Expr}
    (hk : kidsOf n = some [e]) (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty) (hs : seqRest n = []) (he : GEN L a bf e)
    (hv : VolOK L.target (L.enums a.unit) n ty → VolKids n [.src e] := by intro hv; simp [VolOK] at hv)
    (hat : AtomOK L.target (L.enums a.unit) n → AtomKids n [.src e] := by atom_kids_tac)
    (hvm : VmSzOK n := by vm_sz_tac) :
    GEN L a bf (.mk n ty c l) :=
  GEN.node' hk hn (by simpa using he) (by simp [hs]) (by simpa using hv) (by simpa using hat) hvm

theorem ge_two {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {x y : Ast.Expr}
    (hk : kidsOf n = some [x, y]) (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty) (hs : seqRest n = []) (hx : GEN L a bf x)
    (hy : GEN L a bf y) (hv : VolOK L.target (L.enums a.unit) n ty → VolKids n [.src x, .src y] := by intro hv; simp [VolOK] at hv)
    (hat : AtomOK L.target (L.enums a.unit) n → AtomKids n [.src x, .src y] := by atom_kids_tac)
    (hvm : VmSzOK n := by vm_sz_tac) :
    GEN L a bf (.mk n ty c l) :=
  GEN.node' hk hn (by simp [hx, hy]) (by simp [hs]) (by simpa using hv) (by simpa using hat) hvm

theorem ge_callee (hc : SCtx L a P B) {fn : Ast.Expr} (h : Typed.callee (ctxOf P a) fn = true)
    (hr : ∀ s ∈ exprRefs fn, s ∈ usedSyms P) : GEN L a bf fn := by
  unfold Typed.callee at h
  split at h
  · rename_i f _ _ _ _ _ _ _ _ _
    have hf : f ∈ usedSyms P := hr f (by simp [exprRefs, nodeRefs])
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (.globalVar (hc.resolve f h hf))
  · cases h

/-- An integer conversion kind. `Scoped` refuses its kinds other than
`cast` on a pointer operand; `Typed` gives the operand and result types:
integers, or for a `cast` of a pointer the identity pointer cast
(`Slice.identityPtrCast`, `C.CastSame`). -/
theorem ge_convInt {fl vl vo am cf fe : Bool} {rp} {k : ConvKind} {e : Ast.Expr} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (hc : SCtx L a P B) (ih : IHEV L a P B fl vl vo am bf e) (hk : Typed.intConv k = true)
    (h₁ : Typed.node' (ctxOf P a) ty (.conv k e cf fe rp) fl vl vo am bf = true)
    (hg : vl = true → Expr.hasVlaStore (.mk (.conv k e cf fe rp) ty c l) = false) (h₂ : scN P.enums B (.conv k e cf fe rp) = true)
    (h₃ : ∀ s ∈ nodeRefs (.conv k e cf fe rp), s ∈ usedSyms P) : GEN L a bf (.mk (.conv k e cf fe rp) ty c l) := by
  have hn : Typed.intConv k = true ∧ Typed.expr (ctxOf P a) e fl vl vo am bf = true ∧
      ((Typed.isIntTy (ctxOf P a).P.enums e vo = true ∧ Typed.qIsIntTy (ctxOf P a).P.enums ty vo = true ∧ Typed.qIsBool (ctxOf P a).P.enums ty vo = false) ∨
        (Slice.identityPtrCast (ctxOf P a).P.enums k e.ty ty = true ∧ Typed.isPtr (ctxOf P a).P.enums e vo = true ∧ Typed.qIsPtr (ctxOf P a).P.enums ty vo = true)) := by
    cases vl <;> cases k <;> simp_all [Typed.node', Typed.intConv, and_assoc]
  simp only [scN, Bool.and_eq_true] at h₂
  have hn' : NodeInSlice L.target (L.enums a.unit) (.conv k e cf fe rp) ty := by
    rcases hn.2.2 with hc' | hid
    · have hint : (∃ k₁, intKindIn (L.enums a.unit) e.ty.ty = some k₁) ∧
          ∃ k₂, intKindIn (L.enums a.unit) ty.ty = some k₂ := by
        rw [hc.enums]; exact ⟨intTyAt_ty (q := e.ty) hc'.1, intTyAt_ty hc'.2.1⟩
      cases k <;> simp only [Typed.intConv] at hk <;> first | exact Or.inl hint | cases hk
    · obtain ⟨rfl, -, -, hcomp⟩ := identityPtrCast_spec hid.1
      obtain ⟨p, hp⟩ := ptrAt_ty (q := e.ty) hid.2.1
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨p, hp, hcomp⟩⟩)))))))
  exact ge_one rfl (.inl hn') rfl (ih hn.2.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
    fun hv => by cases k <;> simp [VolOK, Typed.intConv] at hv hk

mutual
theorem ge_exprAt (hc : SCtx L a P B) : ∀ {bf : Bool} (fl vl vo am : Bool) (e : Ast.Expr), IHEV L a P B fl vl vo am bf e
  | bf, false, vl, vo, am, .mk n ty c l, h₁, hg, h₂, h₃ => ge_nodeAt hc false vl vo am ty c l n (by simpa [Typed.expr] using h₁) hg
      (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃)
  | bf, true, vl, vo, am, .mk n ty c l, h₁, hg, h₂, h₃ => by
    simp only [Typed.expr] at h₁
    split at h₁
    · exact ge_nodeFAt hc vl vo am ty c l n h₁ hg (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃)
    · exact ge_nodeAt hc true vl vo am ty c l n h₁ hg (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃)

/-- The nodes of the floats slice (`Typed.nodeF`) have rules. -/
theorem ge_nodeFAt (hc : SCtx L a P B) : ∀ {bf : Bool} (vl vo am : Bool) (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode),
    Typed.nodeF (ctxOf P a) ty n vl vo am bf = true → (vl = true → Expr.hasVlaStore (.mk n ty c l) = false) →
      scN P.enums B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) → GEN L a bf (.mk n ty c l)
  | bf, vl, vo, am, ty, _, _, .floatConst v, h₁, _, _, _ => by
    simp only [Typed.nodeF] at h₁
    cases v with
    | binary32 b =>
      simp only [Typed.fltConstOk, optFk_beq] at h₁
      exact .floatConst (flt?_inv h₁).1 (by rw [hc.target]; rfl) rfl
    | binary64 b =>
      simp only [Typed.fltConstOk, optFk_beq] at h₁
      exact .floatConst (flt?_inv h₁).1 (by rw [hc.target]; rfl) rfl
    | _ => simp [Typed.fltConstOk] at h₁
  | bf, vl, vo, am, ty, _, _, .conv k e cf fe _, h₁, hg, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    have hr : ∀ s ∈ exprRefs e, s ∈ usedSyms P := by simpa [nodeRefs] using h₃
    cases k with
    | lvalue =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      obtain ⟨⟨hl, hf⟩, -⟩ := h₁
      obtain ⟨fk, hfk, -, -, hv⟩ := isFlt_inv hf
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hv, flt_access hfk⟩)) rfl
        (ge_lvalueAt hc true _ vo am e hl (by vla_guard) h₂.2 hr) fun _ => .src (lvSrc_of_lvalue e hl)
    | toBool =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      obtain ⟨⟨he, hf⟩, -⟩ := h₁
      obtain ⟨fk, -, ht, hk, -⟩ := isFlt_inv hf
      exact ge_one rfl (.inl (by
          simp only [NodeInSlice, ConvInSlice, hc.target, ht]
          exact .inl (by rcases hk with rfl | rfl <;> rfl))) rfl
        (ge_exprAt hc true _ vo am e he (by vla_guard) h₂.2 hr)
    | arrayDecay | functionDecay =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_exprAt hc true _ vo am e h₁.1 (by vla_guard) h₂.2 hr)
    | intPromotion | usualArith | nullToPointer | pointerToInt | intToPointer | pointerToPointer | toVoid
    | defaultArgPromotion | assign | cast | toTransparentUnion =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      have hs := fltConvOk_inSlice h₁.2
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact hs)) rfl (ge_exprAt hc true _ vo am e h₁.1 (by vla_guard) h₂.2 hr)
  | bf, vl, vo, am, _, _, _, .unary o k e, h₁, hg, h₂, h₃ => by
    cases o
    case neg =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      obtain ⟨⟨⟨he, -⟩, hk⟩, -⟩ := h₁
      obtain ⟨-, f, -, -, hf⟩ := fltArithOk_some hk
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hf]; exact .inr (.inl (by simp)))) rfl
        (ge_exprAt hc true _ vo am e he (by vla_guard) (by simpa [scN] using h₂) (by simpa [nodeRefs] using h₃))
    all_goals simp [Typed.nodeF] at h₁
  | bf, vl, vo, am, _, _, _, .logNot e, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_exprAt hc true _ vo am e h₁.1.1 (by vla_guard) (by simpa [scN] using h₂) (by simpa [nodeRefs] using h₃))
  | bf, vl, vo, am, _, _, _, .arith _ k x y _, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨hop, hk⟩, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    obtain ⟨-, f, -, -, hf⟩ := fltArithOk_some hk
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target, hf]; exact .inr (.inl ⟨fltOp_some hop, rfl⟩))) rfl
      (ge_exprAt hc true _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc true _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, vl, vo, am, _, _, _, .cmp _ k x y _, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hk, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target]; exact .inr (.inr (.inl (fltCmpOk_some hk))))) rfl
      (ge_exprAt hc true _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc true _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, vl, vo, am, _, _, _, .logAnd x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc true _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_exprAt hc true _ vo am y h₁.1.1.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, vl, vo, am, _, _, _, .logOr x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc true _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_exprAt hc true _ vo am y h₁.1.1.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, vl, vo, am, _, _, _, .comma x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc true _ vo am x h₁.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_exprAt hc true _ vo am y h₁.1.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, vl, vo, am, _, _, _, .cond x y z, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have r₁ := refs_sub h₃
    have r₂ := refs_sub r₁.1
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc true _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1.1 r₂.1)
      (by simpa [seqRest] using ⟨ge_exprAt hc true _ vo am y h₁.1.1.2 (by vla_guard) h₂.1.2 r₂.2, ge_exprAt hc true _ vo am z h₁.1.2 (by vla_guard) h₂.2 r₁.2⟩)
  | bf, vl, vo, am, _, _, _, .assign x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨hx, hf⟩, hy⟩, -⟩, -⟩ := h₁
    obtain ⟨fk, hfk, -, -, hv⟩ := isFlt_inv hf
    exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hv, flt_access hfk⟩)) rfl
      (ge_lvalueAt hc true _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc true _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
      fun _ => ⟨.src (lvSrc_of_lvalue x hx), notLv_of_exprAt hy (by vla_guard)⟩
  | bf, vl, vo, am, _, _, _, .compoundAssign _ k x y ct c₁ c₂ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hop, hk⟩, hx⟩, hlt⟩, hy⟩, -⟩, -⟩, hc₁⟩, hc₂⟩ := h₁
    have hcb : ∀ a b : ConvKind, (a == b) = true ↔ a = b := by intro a b; cases a <;> cases b <;> decide
    rw [hcb] at hc₁ hc₂; subst hc₁ hc₂
    obtain ⟨fk, f, hct, hfmt, hf⟩ := fltArithOk_some hk
    obtain ⟨hct', hfk, -⟩ := flt?_inv hct
    have hctF : IsFlt Target.x86_64_linux ct.ty := by rw [hct']; exact flt_isFlt hfk
    have hlv : x.ty.quals.volatile = false ∧ (accessOf Target.x86_64_linux (P.enums) x.ty).isSome = true ∧
        ConvInSlice Target.x86_64_linux (P.enums) .usualArith x.ty.ty ct.ty ∧
        ConvInSlice Target.x86_64_linux (P.enums) (fltBack .assign x.ty.ty) ct.ty x.ty.ty := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hlt
      rcases hlt with ⟨hix, hnb⟩ | hfx
      · have ha := scalar_access (es := P.enums) (isIntTy_scalar hix)
        have hint : IsInt64 Target.x86_64_linux (P.enums) x.ty.ty ∧
            intKindIn (P.enums) x.ty.ty ≠ some .bool := by
          unfold Typed.isIntTy Typed.qIsIntTy at hix
          split at hix
          · rename_i kx hq
            obtain ⟨ht, h64⟩ := sliceInt_inv hq
            refine ⟨h64, ?_⟩
            change intKindIn P.enums x.ty.ty = _ at ht
            rw [ht]; intro he; simp only [Option.some.injEq] at he; subst he
            simp [Typed.qIsBool, hq] at hnb
          · cases hix
        have hback : fltBack .assign x.ty.ty = .assign := by
          unfold fltBack; split
          · rename_i he; exact absurd (by rw [he]; rfl) hint.2
          · rfl
        rw [hback]
        exact ⟨ha.1, ha.2, .inr (.inl ⟨by simp, hint.1, hctF⟩), .inr (.inr (.inl ⟨by simp, hctF, hint.1, hint.2⟩))⟩
      · obtain ⟨fx, hfx', htx, hkx, hvx⟩ := isFlt_inv hfx
        have hxF : IsFlt Target.x86_64_linux x.ty.ty := by rw [htx]; exact flt_isFlt hkx
        have hback : fltBack .assign x.ty.ty = .assign := by rw [htx]; rfl
        rw [hback]
        exact ⟨hvx, flt_access hfx', .inr (.inr (.inr (.inl ⟨by simp, hxF, hctF⟩))),
          .inr (.inr (.inr (.inl ⟨by simp, hctF, hxF⟩)))⟩
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target, hc.enums]
        exact ⟨hlv.1, hlv.2.1, .inr ⟨fltOp_some hop, ⟨fk, f, hct', hfmt, hf⟩, hlv.2.2.1, hlv.2.2.2⟩⟩)) rfl
      (ge_lvalueAt hc true _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc true _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, vl, vo, am, _, _, _, .incDec _ _ x k ct _, h₁, hg, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨⟨hx, hf⟩, hct⟩, hk⟩, -⟩ := h₁
    obtain ⟨fx, hfx, htx, hkx, hvx⟩ := isFlt_inv hf
    simp only [Typed.fltOf, hfx, optFk_beq] at hct hk
    obtain ⟨fk, f, he, hfmt, harith⟩ := fltArithOk_some hk
    cases he
    have hctt := (flt?_inv hct).1
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice, hc.target, hc.enums]
        exact ⟨hvx, flt_access hfx, .inr ⟨fx, f, htx, by rw [hctt, htx], hfmt, harith⟩⟩)) rfl
      (ge_lvalueAt hc true _ vo am x hx (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, vl, vo, am, ty, _, _, .vaArg ap, h₁, hg, h₂, h₃ => by
    -- `va_arg(ap, double)` (`Red.vaArgSse`, `Red.vaArgSseOvf`).
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    have hd : Slice.QualType.flt? ty = some .double := by
      have h := h₁.2; revert h
      cases Slice.QualType.flt? ty with
      | none => intro h; exact absurd h (by decide)
      | some k => cases k <;> intro h <;> first | rfl | exact absurd h (by decide)
    have ht := (flt?_inv hd).1
    exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, ht]; exact ⟨rfl, rfl, rfl⟩)) rfl
      (ge_exprAt hc true _ vo am ap h₁.1.1 (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, vl, vo, am, _, _, _, .intConst _, h, _, _, _ | bf, vl, vo, am, _, _, _, .sizeofType .., h, _, _, _ | bf, vl, vo, am, _, _, _, .alignofType .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .var _, h, _, _, _ | bf, vl, vo, am, _, _, _, .stringLit _, h, _, _, _ | bf, vl, vo, am, _, _, _, .ptrAdd .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .ptrDiff .., h, _, _, _ | bf, vl, vo, am, _, _, _, .deref .., h, _, _, _ | bf, vl, vo, am, _, _, _, .member .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .bitField .., h, _, _, _ | bf, vl, vo, am, _, _, _, .addrOf _, h, _, _, _ | bf, vl, vo, am, _, _, _, .ptrCompoundAssign .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .ptrIncDec .., h, _, _, _ | bf, vl, vo, am, _, _, _, .call .., h, _, _, _ | bf, vl, vo, am, _, _, _, .builtin .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .compoundLit .., h, _, _, _ | bf, vl, vo, am, _, _, _, .stmtExpr .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .complexConst .., h, _, _, _ | bf, vl, vo, am, _, _, _, .vlaSizeof .., h, _, _, _ | bf, vl, vo, am, _, _, _, .vmPtrAdd .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .vmPtrDiff .., h, _, _, _ | bf, vl, vo, am, _, _, _, .complexPart .., h, _, _, _ | bf, vl, vo, am, _, _, _, .intPtrAddAssign .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .atomicLoad .., h, _, _, _ | bf, vl, vo, am, _, _, _, .atomicStore .., h, _, _, _ | bf, vl, vo, am, _, _, _, .atomicExchange .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .atomicRMW .., h, _, _, _ | bf, vl, vo, am, _, _, _, .atomicCompareExchange .., h, _, _, _
  | bf, vl, vo, am, _, _, _, .atomicFence .., h, _, _, _ | bf, vl, vo, am, _, _, _, .atomicSignalFence .., h, _, _, _ => by simp [Typed.nodeF] at h

theorem ge_nodeAt (hc : SCtx L a P B) : ∀ {bf : Bool} (fl vl vo am : Bool) (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode),
    Typed.node' (ctxOf P a) ty n fl vl vo am bf = true → (vl = true → Expr.hasVlaStore (.mk n ty c l) = false) →
      scN P.enums B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) → GEN L a bf (.mk n ty c l)
  | bf, fl, vl, vo, am, _, _, _, .intConst _, _, _, _, _ => .intConst
  | bf, fl, vl, vo, am, _, _, _, .sizeofType .., _, _, _, _ => .sizeofType
  | bf, fl, vl, vo, am, _, _, _, .alignofType .., _, _, _, _ => .alignofType
  | bf, fl, true, vo, am, _, _, _, .conv .lvalue e _ _ _, h₁, hg, h₂, h₃ => by
    -- With `vla`, of the variably modified view of a non-volatile lvalue
    -- (`vm_access`): a pointer to a variable length array is a value.
    simp only [scN, Bool.and_eq_true] at h₂
    cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h₁ <;> obtain ⟨⟨hx, hs⟩, -⟩ := h₁
    rotate_left
    rcases hx with hx | hb
    rotate_left
    · -- At `bf := true`, of a bit-field (`Typed.bfLvalue`): the access's
      -- operand is its designator (`GEAt.bitField`).
      obtain ⟨en, bty, c₀, l₀⟩ := e
      cases en <;> try (simp [Typed.bfLvalue] at hb; done)
      rename_i x c i
      obtain ⟨hlx, hbd⟩ := bfLvalue_facts hb
      have hgx := ge_lvalueAt hc fl true vo am x hlx (by bf_guard) (by bf_sc h₂.2) (by bf_refs h₃)
      exact GEN.bfAcc rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact vm_access hs))
        (.bitField rfl hbd (lvSrc_of_lvalue x hlx) hgx.1) (by simp) rfl trivial trivial (fun h => absurd h.1 (by change bty.quals.volatile ≠ true; simp [hbd.1]))
    all_goals
      have hge := ge_lvalueAt hc fl _ vo am e hx (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃)
      have hva := vm_access (q := e.ty) hs
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact hva)) rfl hge
        fun _ => .src (lvSrc_of_lvalue e hx)
  | bf, fl, false, vo, am, _, _, _, .conv .lvalue e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h₁ <;> obtain ⟨⟨hx, hs⟩, ht⟩ := h₁
    rotate_left
    rcases hx with hx | hb
    rotate_left
    · -- At `bf := true`, of a bit-field (`Typed.bfLvalue`): the access's
      -- operand is its designator (`GEAt.bitField`), not volatile.
      obtain ⟨en, bty, c₀, l₀⟩ := e
      cases en <;> try (simp [Typed.bfLvalue] at hb; done)
      rename_i x c i
      obtain ⟨hlx, hbd⟩ := bfLvalue_facts hb
      have hgx := ge_lvalueAt hc fl false vo am x hlx (by bf_guard) (by bf_sc h₂.2) (by bf_refs h₃)
      exact GEN.bfAcc rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hbd.1, sliceAt_access hs⟩))
        (.bitField rfl hbd (lvSrc_of_lvalue x hlx) hgx.1) (by simp) rfl trivial trivial (fun h => absurd h.1 (by change bty.quals.volatile ≠ true; simp [hbd.1]))
    all_goals
      have hge := ge_lvalueAt hc fl _ vo am e hx (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃)
      -- A non-volatile lvalue's access is of the slice; at `vol := true` a
      -- volatile one is a volatile access (`VolOK`).
      cases hv : e.ty.quals.volatile
      · exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hv, sliceAt_access hs⟩)) rfl hge
          fun _ => .src (lvSrc_of_lvalue e hx)
      · exact ge_one rfl (.inr (.inr (.inr (.inr (.inl (by
            simp only [VolOK, hc.target, hc.enums]; exact volOK_facts hs (beq_iff_eq.1 ht) hv)))))) rfl hge
          fun _ => .src (lvSrc_of_lvalue e hx)
  | bf, fl, vl, vo, am, _, _, _, .conv .arrayDecay e _ _ _, h₁, hg, h₂, h₃ => by
    cases vl <;> simp only [Typed.node', Bool.and_eq_true] at h₁ <;>
    · simp only [scN, Bool.and_eq_true] at h₂
      exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_lvalueAt hc fl _ vo am e h₁.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .conv .toVoid e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice, ConvInSlice])) rfl
      (ge_exprAt hc fl _ vo am e h₁.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, true, vo, am, ty, _, _, .conv .nullToPointer e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using Or.inl (vptr_ty h₁.2))) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, false, vo, am, ty, _, _, .conv .nullToPointer e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using Or.inl ((Bool.or_eq_true_iff.1 h₁.2).elim ptrAt_ty fnPtr_ty))) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, true, vo, am, ty, _, _, .conv .pointerToPointer e _ _ _, h₁, hg, h₂, h₃ => by
    -- With `vla`, of a pointer to a variable length array too (`isVPtr`).
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    have hpp : (∃ q, e.ty.ty = .pointer q) ∧ ∃ q', ty.ty = .pointer q' := by
      refine ⟨isVPtr_ty h₁.1.2, ?_⟩
      rcases Bool.or_eq_true_iff.1 h₁.2 with h | h
      · exact vptr_ty h
      · simp only [Bool.and_eq_true] at h; exact voidPtr_ty h.1
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using hpp)) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, false, vo, am, ty, _, _, .conv .pointerToPointer e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    replace h₁ := h₁.1.1
    simp only [scN, Bool.and_eq_true] at h₂
    have hpp : (∃ q, e.ty.ty = .pointer q) ∧ ∃ q', ty.ty = .pointer q' := by
      rcases Bool.or_eq_true_iff.1 h₁.2 with h | h <;> simp only [Bool.and_eq_true] at h
      · exact ⟨ptrAt_ty (q := e.ty) h.1, ptrConvAt_ty h.2⟩
      · -- Between two pointers to functions (fn-ptr F3b-i).
        exact ⟨fnPtr_ty (q := e.ty) h.1, fnPtr_ty h.2⟩
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using hpp)) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, ty, _, _, .conv .intPromotion e _ _ _, h₁, hg, h₂, h₃ => ge_convInt hc (ge_exprAt hc fl vl vo am e) rfl h₁ hg h₂ h₃
  | bf, fl, vl, vo, am, ty, _, _, .conv .usualArith e _ _ _, h₁, hg, h₂, h₃ => ge_convInt hc (ge_exprAt hc fl vl vo am e) rfl h₁ hg h₂ h₃
  | bf, fl, vl, vo, am, ty, _, _, .conv .defaultArgPromotion e _ _ _, h₁, hg, h₂, h₃ => ge_convInt hc (ge_exprAt hc fl vl vo am e) rfl h₁ hg h₂ h₃
  | bf, fl, vl, vo, am, ty, _, _, .conv .assign e _ _ _, h₁, hg, h₂, h₃ => ge_convInt hc (ge_exprAt hc fl vl vo am e) rfl h₁ hg h₂ h₃
  | bf, fl, vl, vo, am, ty, _, _, .conv .cast e _ _ _, h₁, hg, h₂, h₃ => ge_convInt hc (ge_exprAt hc fl vl vo am e) rfl h₁ hg h₂ h₃
  | bf, fl, vl, vo, am, _, _, _, .unary _ k e, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨hk, he⟩, -⟩, -⟩ := h₁
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice]; exact .inl (arithOk_isSome hk))) rfl
      (ge_exprAt hc fl _ vo am e he (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .logNot e, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .arith _ k x y _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hk, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice]; exact .inl (arithOk_isSome hk))) rfl
      (ge_exprAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .cmp _ k x y _, h₁, hg, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have : Typed.expr (ctxOf P a) x fl vl vo am bf = true ∧ Typed.expr (ctxOf P a) y fl vl vo am bf = true ∧ (cmpIsInt k ∨ k = .pointer) := by
      cases vl <;> cases k with
      | pointer =>
        simp only [Typed.node', Bool.and_eq_true] at h₁
        first | exact ⟨h₁.1.1.1, h₁.1.1.2, .inr rfl⟩ | exact ⟨h₁.1.1.1.1, h₁.1.1.1.2, .inr rfl⟩
      | signed w =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact ⟨h₁.1.1.1.1.2, h₁.1.1.1.2, .inl rfl⟩
      | unsigned w =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact ⟨h₁.1.1.1.1.2, h₁.1.1.1.2, .inl rfl⟩
      | float =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
      | double =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
      | longDouble =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
      | complexFloat =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
      | complexDouble =>
        simp only [Typed.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice]; rcases this.2.2 with h | h
        · exact .inl h
        · exact .inr (.inl h))) rfl
      (ge_exprAt hc fl _ vo am x this.1 (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y this.2.1 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .ptrAdd x y _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact ge_two rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_exprAt hc fl _ vo am x h₁.1.1.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y h₁.1.1.1.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .ptrDiff x y _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hx⟩, hy⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_exprAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .logAnd x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc fl _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am y h₁.1.1.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .logOr x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc fl _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am y h₁.1.1.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .comma x y, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc fl _ vo am x h₁.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am y h₁.1.2 (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .cond x y z, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have r₁ := refs_sub h₃
    have r₂ := refs_sub r₁.1
    exact GEN.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_exprAt hc fl _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1.1 r₂.1)
      (by simpa [seqRest] using ⟨ge_exprAt hc fl _ vo am y h₁.1.1.2 (by vla_guard) h₂.1.2 r₂.2, ge_exprAt hc fl _ vo am z h₁.1.2 (by vla_guard) h₂.2 r₁.2⟩)
  | bf, fl, vl, vo, am, _, _, _, .addrOf e, h₁, hg, h₂, h₃ => by
    have h₁ : Typed.lvalue (ctxOf P a) e fl vl vo am bf = true := by
      cases vl <;> simp only [Typed.node', Bool.and_eq_true] at h₁ <;> exact h₁.1.1
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_lvalueAt hc fl _ vo am e h₁ (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, fl, true, vo, am, _, _, _, .assign x y, h₁, hg, h₂, h₃ => by
    -- With `vla`, of the variably modified view of a non-volatile lvalue,
    -- as the lvalue conversion; or a structure assignment, as at `false`.
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h₁ <;> obtain ⟨hx, h₁⟩ := h₁
    rotate_left
    rcases hx with hx | hb
    rotate_left
    · -- At `bf := true`, to a bit-field (`Typed.bfLvalue`): of a scalar
      -- value only, as a structure assignment's lvalue is a structure.
      obtain ⟨en, bty, c₀, l₀⟩ := x
      cases en <;> try (simp [Typed.bfLvalue] at hb; done)
      rename_i x c i
      obtain ⟨hlx, hbd⟩ := bfLvalue_facts hb
      rcases h₁ with h₁ | h₁
      · obtain ⟨⟨⟨hsx, hy⟩, -⟩, -⟩ := h₁
        have hgx := ge_lvalueAt hc fl true vo am x hlx (by bf_guard) (by bf_sc h₂.1) (by bf_refs (refs_sub h₃).1)
        exact GEN.bfAcc rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact vm_access hsx))
          (.bitField rfl hbd (lvSrc_of_lvalue x hlx) hgx.1)
          (by simpa using ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2) rfl trivial
          (notLv_of_exprAt hy (by vla_guard)) (fun h => absurd h.1 (by change bty.quals.volatile ≠ true; simp [hbd.1]))
      · exact absurd (aggAssignOk_spec h₁).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
          (by obtain ⟨_, hi⟩ := hbd.2; change ¬ bty.ty = _; simp [hi])
    all_goals
      rcases h₁ with h₁ | h₁
      · obtain ⟨⟨⟨hsx, hy⟩, -⟩, -⟩ := h₁
        have hva := vm_access (q := x.ty) hsx
        exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact hva)) rfl
          (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
          fun _ => ⟨.src (lvSrc_of_lvalue x hx), notLv_of_exprAt hy (by vla_guard)⟩
      · -- A structure assignment: `y` is the lvalue conversion of `e`.
        obtain ⟨k, e₀, cf, fe, rp, rty, c', lc, hy, hk, -, hek, -, hvl, hve, he, hok⟩ := aggAssignOk_spec h₁
        -- Split `y` itself, so that `e` is its operand (for the recursion).
        cases y with | mk yn yty yc yl =>
        cases yn <;> try (simp at hy; done)
        rename_i ck e ycf yfe yrp
        cases ck <;> try (simp at hy; done)
        simp only [Expr.mk.injEq, ExprNode.conv.injEq, true_and] at hy
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hy
        have hok' : Slice.copyOk (L.comps a.unit) (L.enums a.unit) k = true := by rw [hc.comps, hc.enums]; exact hok
        obtain ⟨n, al, hn, -, -, -, hlo, -, hnv⟩ := copyOk_facts hok' hk hvl
        obtain ⟨n', al', hn', -, -, -, -, -, hnv'⟩ := copyOk_facts hok' hek hve
        have hge := ge_lvalueAt hc fl _ vo am e he (by vla_guard) (by simp only [scE, scN, Bool.and_eq_true] at h₂; exact h₂.2.2)
          (by simpa [exprRefs, nodeRefs] using (refs_sub h₃).2)
        exact ge_two rfl (.inr (.inr (.inr (.inl (by
            simp only [AggOK, hc.target]; exact ⟨⟨k, hk⟩, by rw [hn]; rfl, hvl, hnv, hlo⟩))))) rfl
          (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1)
          (GEN.node' rfl (.inr (.inr (.inr (.inl (by
            simp only [AggOK, hc.target]; exact ⟨hve, hnv', ⟨k, hek⟩, by rw [hn']; rfl⟩))))) (by simpa using hge)
            (by simp [seqRest]) fun _ => by simpa [VolKids] using IsLv.src (lvSrc_of_lvalue e he))
          fun _ => ⟨.src (lvSrc_of_lvalue x hx), by simp [NotLv]⟩
  | bf, fl, false, vo, am, _, _, _, .assign x y, h₁, hg, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h₁ <;> obtain ⟨hx, h₁⟩ := h₁
    rotate_left
    rcases hx with hx | hb
    rotate_left
    · -- At `bf := true`, to a bit-field (`Typed.bfLvalue`): of a scalar
      -- value only, as a structure assignment's lvalue is a structure.
      obtain ⟨en, bty, c₀, l₀⟩ := x
      cases en <;> try (simp [Typed.bfLvalue] at hb; done)
      rename_i x c i
      obtain ⟨hlx, hbd⟩ := bfLvalue_facts hb
      rcases h₁ with h₁ | h₁
      · obtain ⟨⟨⟨hsx, hy⟩, -⟩, -⟩ := h₁
        have hgx := ge_lvalueAt hc fl false vo am x hlx (by bf_guard) (by bf_sc h₂.1) (by bf_refs (refs_sub h₃).1)
        exact GEN.bfAcc rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hbd.1, sliceAt_access hsx⟩))
          (.bitField rfl hbd (lvSrc_of_lvalue x hlx) hgx.1)
          (by simpa using ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2) rfl trivial
          (notLv_of_expr hy) (fun h => absurd h.1 (by change bty.quals.volatile ≠ true; simp [hbd.1]))
      · exact absurd (aggAssignOk_spec h₁).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
          (by obtain ⟨_, hi⟩ := hbd.2; change ¬ bty.ty = _; simp [hi])
    all_goals
      rcases h₁ with h₁ | h₁
      · obtain ⟨⟨⟨hsx, hy⟩, -⟩, hty⟩ := h₁
        have hgx := ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1
        have hgy := ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2
        -- A volatile scalar assignment at `vol := true` (`VolOK`).
        cases hv : x.ty.quals.volatile
        · exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hv, sliceAt_access hsx⟩)) rfl hgx hgy
            fun _ => ⟨.src (lvSrc_of_lvalue x hx), notLv_of_expr hy⟩
        · exact ge_two rfl (.inr (.inr (.inr (.inr (.inl (by
              simp only [VolOK, hc.target, hc.enums]; exact volOK_facts hsx (beq_iff_eq.1 hty) hv)))))) rfl hgx hgy
            fun _ => ⟨.src (lvSrc_of_lvalue x hx), notLv_of_expr hy⟩
      · -- A structure assignment: `y` is the lvalue conversion of `e`.
        obtain ⟨k, e₀, cf, fe, rp, rty, c', lc, hy, hk, -, hek, -, hvl, hve, he, hok⟩ := aggAssignOk_spec h₁
        -- Split `y` itself, so that `e` is its operand (for the recursion).
        cases y with | mk yn yty yc yl =>
        cases yn <;> try (simp at hy; done)
        rename_i ck e ycf yfe yrp
        cases ck <;> try (simp at hy; done)
        simp only [Expr.mk.injEq, ExprNode.conv.injEq, true_and] at hy
        obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hy
        have hok' : Slice.copyOk (L.comps a.unit) (L.enums a.unit) k = true := by rw [hc.comps, hc.enums]; exact hok
        obtain ⟨n, al, hn, -, -, -, hlo, -, hnv⟩ := copyOk_facts hok' hk hvl
        obtain ⟨n', al', hn', -, -, -, -, -, hnv'⟩ := copyOk_facts hok' hek hve
        have hge := ge_lvalueAt hc fl _ vo am e he (by vla_guard) (by simp only [scE, scN, Bool.and_eq_true] at h₂; exact h₂.2.2)
          (by simpa [exprRefs, nodeRefs] using (refs_sub h₃).2)
        exact ge_two rfl (.inr (.inr (.inr (.inl (by
            simp only [AggOK, hc.target]; exact ⟨⟨k, hk⟩, by rw [hn]; rfl, hvl, hnv, hlo⟩))))) rfl
          (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1)
          (GEN.node' rfl (.inr (.inr (.inr (.inl (by
            simp only [AggOK, hc.target]; exact ⟨hve, hnv', ⟨k, hek⟩, by rw [hn']; rfl⟩))))) (by simpa using hge)
            (by simp [seqRest]) fun _ => by simpa [VolKids] using IsLv.src (lvSrc_of_lvalue e he))
          fun _ => ⟨.src (lvSrc_of_lvalue x hx), by simp [NotLv]⟩
  | bf, fl, vl, vo, am, _, _, _, .compoundAssign _ k x y ct _ _ _, h₁, hg, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    cases bf <;> simp only [Typed.node', Bool.and_eq_true] at h₁ <;>
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hx⟩, hix⟩, hcte⟩, hy⟩, -⟩, hct⟩, -⟩, -, -⟩, hnv⟩ := h₁
    rotate_left
    rcases Bool.or_eq_true_iff.1 hx with hx | hb
    rotate_left
    · -- At `bf := true`, of a bit-field (`Typed.bfLvalue`, `BfAcc`).
      obtain ⟨en, bty, c₀, l₀⟩ := x
      cases en <;> try (simp [Typed.bfLvalue] at hb; done)
      rename_i x c i
      obtain ⟨hlx, hbd⟩ := bfLvalue_facts hb
      have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
      have hgx := ge_lvalueAt hc fl vl vo am x hlx (by bf_guard) (by bf_sc h₂.1) (by bf_refs (refs_sub h₃).1)
      exact GEN.bfAcc rfl (.inl (by
          simp only [NodeInSlice, hc.target, hc.enums]
          exact ⟨hbd.1, sliceAt_access (intTyAt_scalar hix),
            .inl ⟨hk', intTyAt_ty hix, int_of_intKindIn (intTyAt_ty hct) (notEnum_of_match hcte)⟩⟩))
        (.bitField rfl hbd (lvSrc_of_lvalue x hlx) hgx.1)
        (by simpa using ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2) rfl
        (.inl ⟨hk', hbd.2, int_of_intKindIn (intTyAt_ty hct) (notEnum_of_match hcte)⟩)
        (notLv_of_exprAt hy (by vla_guard))
    all_goals
      -- Of a non-volatile lvalue only, at every `vol` (`Typed.node'`).
      have hnv : x.ty.quals.volatile = false := by simpa using hnv
      have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
      exact ge_two rfl (.inl (by
          simp only [NodeInSlice, hc.target, hc.enums]
          exact ⟨hnv, sliceAt_access (intTyAt_scalar (q := x.ty) hix),
            .inl ⟨hk', intTyAt_ty (q := x.ty) hix, int_of_intKindIn (intTyAt_ty hct) (notEnum_of_match hcte)⟩⟩)) rfl
        (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .ptrCompoundAssign x y _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨hx, hpx⟩, hy⟩, -⟩, -⟩, -⟩, hnv⟩ := h₁
    have hnv : x.ty.quals.volatile = false := by simpa using hnv
    exact ge_two rfl (.inl (by
      simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hnv, sliceAt_access (ptrAt_scalar (q := x.ty) hpx)⟩)) rfl
      (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1) (ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2 (refs_sub h₃).2)
  | bf, fl, vl, vo, am, _, _, _, .incDec _ _ x k ct _, h₁, hg, h₂, h₃ => by
    simp only [scN] at h₂
    cases bf <;> simp only [Typed.node', Bool.and_eq_true] at h₁ <;>
      obtain ⟨⟨⟨⟨⟨⟨hk, hx⟩, hix⟩, hct⟩, hcte⟩, -, -⟩, hnv⟩ := h₁
    rotate_left
    rcases Bool.or_eq_true_iff.1 hx with hx | hb
    rotate_left
    · -- At `bf := true`, of a bit-field (`Typed.bfLvalue`, `BfAcc`).
      obtain ⟨en, bty, c₀, l₀⟩ := x
      cases en <;> try (simp [Typed.bfLvalue] at hb; done)
      rename_i x c i
      obtain ⟨hlx, hbd⟩ := bfLvalue_facts hb
      have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
      have hgx := ge_lvalueAt hc fl vl vo am x hlx (by bf_guard) (by bf_sc h₂) (by bf_refs h₃)
      exact GEN.bfAcc rfl (.inl (by
          simp only [NodeInSlice, hc.target, hc.enums]
          exact ⟨hbd.1, sliceAt_access (intTyAt_scalar hix),
            .inl ⟨hk', intTyAt_ty hix, int_of_intKindIn (intTyAt_ty hct) (notEnum_of_match hcte)⟩⟩))
        (.bitField rfl hbd (lvSrc_of_lvalue x hlx) hgx.1) (by simp) rfl
        ⟨hk', hbd.2, int_of_intKindIn (intTyAt_ty hct) (notEnum_of_match hcte)⟩ trivial
    all_goals
      have hnv : x.ty.quals.volatile = false := by simpa using hnv
      have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
      exact ge_one rfl (.inl (by
          simp only [NodeInSlice, hc.target, hc.enums]
          exact ⟨hnv, sliceAt_access (intTyAt_scalar (q := x.ty) hix),
            .inl ⟨hk', intTyAt_ty (q := x.ty) hix, int_of_intKindIn (intTyAt_ty hct) (notEnum_of_match hcte)⟩⟩)) rfl
        (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .ptrIncDec _ _ x _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨hx, hpx⟩, -⟩, hnv⟩ := h₁
    have hnv : x.ty.quals.volatile = false := by simpa using hnv
    exact ge_one rfl (.inl (by
      simp only [NodeInSlice, hc.target, hc.enums]; exact ⟨hnv, sliceAt_access (ptrAt_scalar (q := x.ty) hpx)⟩)) rfl
      (ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, fl, true, vo, am, _, _, _, .call fn args fty _, h₁, hg, h₂, h₃ => by
    -- With `vla`, of a named function only, through a type that may have
    -- variably modified parameters (`funTypeOkV`), its arguments at their
    -- views.
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hf, hft⟩, -⟩, hca⟩, hargs⟩, -⟩ := h₁
    refine GEN.node' rfl (.inr (.inl ⟨_, _, _, _, rfl, fun x hx => hc.target ▸ (argList_factsV hargs x hx).1,
      fun x hx => (argList_factsV hargs x hx).2.1,
      hc.target ▸ (Frontend.Slice.callType_ret fty args ▸ (funTypeV_noAbi hft).1),
      .inl (Frontend.Slice.callType_ret fty args ▸ (funTypeV_noAbi hft).2),
      fun x hx => hc.target ▸ (argList_factsV hargs x (List.mem_of_mem_drop hx)).2.2
        (callArity_notEnum hca x hx)⟩)) (fun e he => ?_)
      (by simp [seqRest])
    rcases List.mem_cons.1 he with rfl | he
    · exact ge_callee hc hf (refs_sub h₃).1
    · exact ge_argsAt hc fl _ vo am args _ hargs (by vla_guard) h₂.2 (refs_sub h₃).2 e he
  | bf, fl, false, vo, am, _, _, _, .call fn args fty _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hf, hft⟩, hrm⟩, hca⟩, hargs⟩, -⟩ := h₁
    have hgf : GEN L a bf fn := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
      rcases hf with hf | ⟨hf, -⟩
      · exact ge_callee hc hf (refs_sub h₃).1
      · exact ge_exprAt hc fl _ vo am fn hf (by vla_guard) h₂.1 (refs_sub h₃).1
    refine GEN.node' rfl (.inr (.inl ⟨_, _, _, _, rfl, fun x hx => hc.target ▸ (argList_noAbiAt hargs x hx).1,
      fun x hx => (argList_noAbiAt hargs x hx).2,
      hc.target ▸ (Frontend.Slice.callType_ret fty args ▸ (funType_noAbiAt hft).1),
      .inl (Frontend.Slice.callType_ret fty args ▸ (funType_noAbiAt hft).2),
      fun x hx => hc.target ▸ argList_vaTrail hargs hca x hx⟩)) (fun e he => ?_)
      (by simp [seqRest])
    rcases List.mem_cons.1 he with rfl | he
    · exact hgf
    · exact ge_argsAt hc fl _ vo am args _ hargs (by vla_guard) h₂.2 (refs_sub h₃).2 e he
  | bf, fl, vl, vo, am, _, _, _, .var _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .floatConst _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .stringLit _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .deref _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .member _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .bitField _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, ty, _, _, .builtin b ⟨[e]⟩ nm fe, h₁, hg, h₂, h₃ => by
    by_cases hva : b = .vaStart ∨ b = .vaEnd
    · -- `va_start` and `va_end` (varargs-defs PR 1b).
      simp only [scN, scArgs, scList, Bool.and_true] at h₂
      rcases hva with rfl | rfl <;>
      · simp only [Typed.node', Bool.and_eq_true] at h₁
        exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; rfl)) rfl
          (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂ (by simpa [nodeRefs, exprArrRefs, exprListRefs] using h₃))
    have hT : Typed.node' (ctxOf P a) ty (.builtin b ⟨[e]⟩ nm fe) fl vl vo am bf =
        (Typed.expr (ctxOf P a) e fl vl vo am bf && Typed.bitBuiltinOk b (Typed.tyOf P.enums e vo) (Slice.QualType.sliceAt? P.enums vo ty)) := by
      cases vl <;> cases vo <;> cases am <;> cases b <;> first | exact absurd (Or.inl rfl) hva | exact absurd (Or.inr rfl) hva | rfl
    rw [hT] at h₁
    simp only [Bool.and_eq_true] at h₁
    simp only [scN, scArgs, scList, Bool.and_true] at h₂
    have hk : kidsOf (.builtin b ⟨[e]⟩ nm fe) = some [e] := by
      cases b <;> simp_all [kidsOf, builtinKids, Typed.bitBuiltinOk, bitWidthOk]
    exact ge_one hk (.inl (bit_nodeInSlice h₁.2)) rfl
      (ge_exprAt hc fl _ vo am e h₁.1 (by vla_guard) h₂ (by simpa [nodeRefs, exprArrRefs, exprListRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .builtin b ⟨[]⟩ _ _, h₁, _, _, _ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    obtain ⟨hb, -⟩ := h₁
    cases b <;> try cases hb
    · exact GEN.node' rfl (.inl trivial) (by simp) (by simp [seqRest])
    · exact GEN.node' rfl (.inr (.inr (.inl ⟨_, _, rfl⟩))) (by simp) (by simp [seqRest])
  | bf, fl, vl, vo, am, _, _, _, .builtin bi ⟨[x, y, z]⟩ _ _, h₁, hg, h₂, h₃ => by
    cases bi
    case overflow o =>
      simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
      obtain ⟨hx, hy, hz, -, -, -, hok, -⟩ := h₁
      simp only [scN, scArgs, scList, Bool.and_eq_true, Bool.and_true] at h₂
      simp only [nodeRefs, exprArrRefs, exprListRefs] at h₃
      unfold Typed.ovfTargetOk at hok
      split at hok
      · rename_i k pq hov
        simp only [beq_iff_eq] at hok
        have hs := scalar_access (es := P.enums) (q := pq) (by change Slice.QualType.slice? P.enums pq = _ at hok; rw [hok]; rfl)
        refine GEN.node' rfl (.inl ⟨k, pq, hov, hs.1, by rw [hc.target, hc.enums]; exact hs.2⟩) (fun e he => ?_) (by simp [seqRest])
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with he | he | he <;> rw [he]
        · exact ge_exprAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1
        · exact ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2.1 (refs_sub (refs_sub h₃).2).1
        · exact ge_exprAt hc fl _ vo am z hz (by vla_guard) h₂.2.2 (by simpa using (refs_sub (refs_sub h₃).2).2)
      · cases hok
    case memcpy =>
      simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
      obtain ⟨hx, hy, hz, -⟩ := h₁
      simp only [scN, scArgs, scList, Bool.and_eq_true, Bool.and_true] at h₂
      simp only [nodeRefs, exprArrRefs, exprListRefs] at h₃
      refine GEN.node' rfl (.inl trivial) (fun e he => ?_) (by simp [seqRest])
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with he | he | he <;> rw [he]
      · exact ge_exprAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1
      · exact ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2.1 (refs_sub (refs_sub h₃).2).1
      · exact ge_exprAt hc fl _ vo am z hz (by vla_guard) h₂.2.2 (by simpa using (refs_sub (refs_sub h₃).2).2)
    all_goals simp [Typed.node'] at h₁
  | bf, fl, vl, vo, am, _, _, _, .builtin b ⟨[x, y]⟩ _ _, h₁, hg, h₂, h₃ => by
    cases b <;> (try (cases fl <;> cases vl <;> simp [Typed.node'] at h₁; done))
    -- `va_copy` (varargs-defs PR 3).
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, scArgs, scList, Bool.and_eq_true, Bool.and_true] at h₂
    simp only [nodeRefs, exprArrRefs, exprListRefs] at h₃
    exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target]; rfl))
      rfl (ge_exprAt hc fl _ vo am x h₁.1.1.1.1 (by vla_guard) h₂.1 (refs_sub h₃).1)
      (ge_exprAt hc fl _ vo am y h₁.1.1.2 (by vla_guard) h₂.2 (by simpa using (refs_sub h₃).2))
  | bf, fl, vl, vo, am, _, _, _, .builtin _ ⟨_ :: _ :: _ :: _ :: _⟩ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, ty, _, _, .vaArg ap, h₁, hg, h₂, h₃ => by
    -- `va_arg(ap, T)` at an integer, pointer or enumerated type (`Red.vaArgReg`, `Red.vaArgOvf`; `C.vaTy`).
    have h₁' : Typed.expr (ctxOf P a) ap fl vl vo am bf = true ∧ Slice.vaArgTyOk (ctxOf P a).P.enums ty.ty = true := by
      cases fl <;> simp only [Typed.node', Bool.and_eq_true] at h₁ <;> exact ⟨h₁.1.1.1, h₁.2⟩
    have hm : (Slice.vaArgTyMsgIn? (ctxOf P a).P.enums ty.ty).isNone = true := by
      have := h₁'.2; simp only [Slice.vaArgTyOk, Bool.and_eq_true] at this; exact this.1
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact vaArg_inSliceIn hm)) rfl
      (ge_exprAt hc fl _ vo am ap h₁'.1 (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .compoundLit _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .stmtExpr _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, true, vo, am, _, _, _, .conv .functionDecay _ _ _ _, h, _, _, _ => by simp [Typed.node', Typed.intConv] at h
  | bf, fl, false, vo, am, _, _, _, .conv .functionDecay e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_lvalueAt hc fl _ vo am e h₁.1.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, ty, _, _, .conv .toBool e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using Or.inl (sliceAt_isScalar (T := L.target) (es := P.enums) (vo := vo) h₁.1.2))) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, ty, _, _, .conv .pointerToInt e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    replace h₁ := h₁.1
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using ⟨ptrAt_ty (q := e.ty) h₁.1.2, intTyAt_ty h₁.2.1⟩)) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, ty, _, _, .conv .intToPointer e _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice, ConvInSlice] using ⟨intTyAt_ty (q := e.ty) h₁.1.2, ptrAt_ty h₁.2⟩)) rfl
      (ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂.2 (by simpa [nodeRefs] using h₃))
  | bf, fl, vl, vo, am, _, _, _, .conv .toTransparentUnion _ _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node', Typed.intConv] at h
  | bf, fl, vl, vo, am, _, _, _, .complexConst .., h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, false, vo, am, _, _, _, .vlaSizeof .., h, _, _, _ => by cases fl <;> simp [Typed.node'] at h
  | bf, fl, true, vo, am, _, _, _, .vlaSizeof _ e, h₁, hg, h₂, h₃ => by
    -- `sizeof` of a variable length array: its canonical size (`Red.vlaSizeof`).
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    exact GEN.vm rfl (.inl trivial)
      (by simpa using ge_exprAt hc fl _ vo am e h₁.1.1 (by vla_guard) h₂ (by simpa [nodeRefs] using h₃)) (by simp [seqRest])
      (fun _ h => by simp [vmStride] at h)
  | bf, fl, false, vo, am, _, _, _, .vmPtrAdd .., h, _, _, _ => by cases fl <;> simp [Typed.node'] at h
  | bf, fl, true, vo, am, _, _, _, .vmPtrAdd x y sz _, h₁, hg, h₂, h₃ => by
    -- Pointer arithmetic on a pointer to a variable length array (`Red.vmPtrAdd`).
    simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
    obtain ⟨hx, hy, hsz, -⟩ := h₁
    simp only [scN, Bool.and_eq_true, and_assoc] at h₂
    simp only [nodeRefs, List.append_assoc] at h₃
    exact GEN.vm rfl (.inl trivial)
      (by simpa using ⟨ge_exprAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1,
        ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2.1 (refs_sub (refs_sub h₃).2).1⟩)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am sz hsz (by vla_guard) h₂.2.2 (refs_sub (refs_sub h₃).2).2)
      (fun _ h => by
        cases h; have hg' := hg rfl
        simp only [Expr.hasVlaStore, excludedNode, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'
        exact hg'.1)
  | bf, fl, false, vo, am, _, _, _, .vmPtrDiff .., h, _, _, _ => by cases fl <;> simp [Typed.node'] at h
  | bf, fl, false, vo, am, _, _, _, .vlaBoundExpr .., h, _, _, _ => by cases fl <;> simp [Typed.node'] at h
  | bf, fl, true, vo, am, _, _, _, .vlaBoundExpr .., _, hg, _, _ => absurd (hg rfl) (by simp [Expr.hasVlaStore, excludedNode])
  | bf, fl, false, vo, am, _, _, _, .vmPtrCompoundAssign .., h, _, _, _ => by cases fl <;> simp [Typed.node'] at h
  | bf, fl, true, vo, am, _, _, _, .vmPtrCompoundAssign x y sz _, h₁, hg, h₂, h₃ => by
    -- `p += n` and `p -= n` on a pointer to a variable length array
    -- (`Red.vmPtrCompound`): the pointer object is not volatile (`vm_access`).
    simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
    obtain ⟨hx, hv, hy, -, hsz, -⟩ := h₁
    simp only [scN, Bool.and_eq_true, and_assoc] at h₂
    simp only [nodeRefs, List.append_assoc] at h₃
    exact GEN.vm rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact vm_access (isVPtr_vm hv)))
      (by simpa using ⟨ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1,
        ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2.1 (refs_sub (refs_sub h₃).2).1⟩)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am sz hsz (by vla_guard) h₂.2.2 (refs_sub (refs_sub h₃).2).2)
      (fun _ h => by
        cases h; have hg' := hg rfl
        simp only [Expr.hasVlaStore, excludedNode, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'
        exact hg'.1)
  | bf, fl, false, vo, am, _, _, _, .vmPtrIncDec .., h, _, _, _ => by cases fl <;> simp [Typed.node'] at h
  | bf, fl, true, vo, am, _, _, _, .vmPtrIncDec _ _ x sz, h₁, hg, h₂, h₃ => by
    -- `++` and `--` on a pointer to a variable length array (`Red.vmPtrIncDec`).
    simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
    obtain ⟨hx, hv, hsz, -⟩ := h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact GEN.vm rfl (.inl (by simp only [NodeInSlice, hc.target, hc.enums]; exact vm_access (isVPtr_vm hv)))
      (by simpa using ge_lvalueAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub (by simpa [nodeRefs] using h₃)).1)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am sz hsz (by vla_guard) h₂.2 (refs_sub (by simpa [nodeRefs] using h₃)).2)
      (fun _ h => by
        cases h; have hg' := hg rfl
        simp only [Expr.hasVlaStore, excludedNode, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'
        exact hg'.1)
  | bf, fl, true, vo, am, _, _, _, .vmPtrDiff x y sz, h₁, hg, h₂, h₃ => by
    -- The difference of pointers to variable length arrays (`Red.vmPtrDiff`).
    simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
    obtain ⟨hx, hy, hsz, -⟩ := h₁
    simp only [scN, Bool.and_eq_true, and_assoc] at h₂
    simp only [nodeRefs, List.append_assoc] at h₃
    exact GEN.vm rfl (.inl trivial)
      (by simpa using ⟨ge_exprAt hc fl _ vo am x hx (by vla_guard) h₂.1 (refs_sub h₃).1,
        ge_exprAt hc fl _ vo am y hy (by vla_guard) h₂.2.1 (refs_sub (refs_sub h₃).2).1⟩)
      (by simpa [seqRest] using ge_exprAt hc fl _ vo am sz hsz (by vla_guard) h₂.2.2 (refs_sub (refs_sub h₃).2).2)
      (fun _ h => by
        cases h; have hg' := hg rfl
        simp only [Expr.hasVlaStore, excludedNode, Bool.or_eq_false_iff, Bool.not_eq_false'] at hg'
        exact hg'.1)
  | bf, fl, vl, vo, am, _, _, _, .complexPart .., h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, am, _, _, _, .intPtrAddAssign .., h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, false, _, _, _, .atomicLoad .., h, _, _, _ | bf, fl, vl, vo, false, _, _, _, .atomicStore .., h, _, _, _
  | bf, fl, vl, vo, false, _, _, _, .atomicExchange .., h, _, _, _ | bf, fl, vl, vo, false, _, _, _, .atomicRMW .., h, _, _, _
  | bf, fl, vl, vo, false, _, _, _, .atomicFence .., h, _, _, _ | bf, fl, vl, vo, false, _, _, _, .atomicSignalFence .., h, _, _, _ =>
    by cases fl <;> cases vl <;> simp [Typed.node'] at h
  | bf, fl, vl, vo, _, _, _, _, .atomicCompareExchange .., h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.node'] at h
  -- At `atom := true` (A5-3), the value forms of the atomic operations
  -- (`AtomOK`): the object operand a designator, any value operand not one.
  | bf, fl, vl, vo, true, ty, c, l, .atomicLoad obj o abf, h₁, hg, h₂, h₃ => by
    cases abf
    · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
      simp only [scN] at h₂
      obtain ⟨hl, ha, -⟩ := h₁
      exact ge_one rfl (.inr (.inr (.inr (.inr (.inr (by
          simp only [AtomOK, hc.target, hc.enums]; exact atomTyOf_access ha)))))) rfl
        (ge_lvalueAt hc fl _ vo true obj hl (by vla_guard) h₂ (by simpa [nodeRefs] using h₃))
        (hat := fun _ => .src (lvSrc_of_lvalue obj hl))
    · cases fl <;> cases vl <;> simp [Typed.node'] at h₁
  | bf, fl, vl, vo, true, ty, c, l, .atomicStore obj val o abf, h₁, hg, h₂, h₃ => by
    cases abf
    · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
      simp only [scN, Bool.and_eq_true] at h₂
      simp only [nodeRefs] at h₃
      obtain ⟨hl, ha, -, hv, -⟩ := h₁
      exact ge_two rfl (.inr (.inr (.inr (.inr (.inr (by
          simp only [AtomOK, hc.target, hc.enums]; exact atomTyOf_access ha)))))) rfl
        (ge_lvalueAt hc fl _ vo true obj hl (by vla_guard) h₂.1 (refs_sub h₃).1)
        (ge_exprAt hc fl _ vo true val hv (by vla_guard) h₂.2 (refs_sub h₃).2)
        (hat := fun _ => ⟨.src (lvSrc_of_lvalue obj hl), notLv_of_exprAt hv (by vla_guard)⟩)
    · cases fl <;> cases vl <;> simp [Typed.node'] at h₁
  | bf, fl, vl, vo, true, ty, c, l, .atomicExchange obj val o abf, h₁, hg, h₂, h₃ => by
    cases abf
    · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
      simp only [scN, Bool.and_eq_true] at h₂
      simp only [nodeRefs] at h₃
      obtain ⟨hl, ha, hv, -⟩ := h₁
      exact ge_two rfl (.inr (.inr (.inr (.inr (.inr (by
          simp only [AtomOK, hc.target, hc.enums]; exact atomTyOf_access ha)))))) rfl
        (ge_lvalueAt hc fl _ vo true obj hl (by vla_guard) h₂.1 (refs_sub h₃).1)
        (ge_exprAt hc fl _ vo true val hv (by vla_guard) h₂.2 (refs_sub h₃).2)
        (hat := fun _ => ⟨.src (lvSrc_of_lvalue obj hl), notLv_of_exprAt hv (by vla_guard)⟩)
    · cases fl <;> cases vl <;> simp [Typed.node'] at h₁
  | bf, fl, vl, vo, true, ty, c, l, .atomicRMW op obj val old o, h₁, hg, h₂, h₃ => by
    rcases op with ⟨aop, k, ct, c₁, c₂, fe⟩ | _ | _ | _
    · cases fe
      · simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
        simp only [scN, Bool.and_eq_true] at h₂
        simp only [nodeRefs] at h₃
        obtain ⟨-, hl, ha, -, -, hk, -, -, -, hv, -⟩ := h₁
        exact ge_two rfl (.inr (.inr (.inr (.inr (.inr (by
            simp only [AtomOK, AtomicRMWOpIn, hc.target, hc.enums]
            exact ⟨atomTyOf_nv ha, .inl (arithOk_isSome hk)⟩)))))) rfl
          (ge_lvalueAt hc fl _ vo true obj hl (by vla_guard) h₂.1 (refs_sub h₃).1)
          (ge_exprAt hc fl _ vo true val hv (by vla_guard) h₂.2 (refs_sub h₃).2)
          (hat := fun _ => ⟨.src (lvSrc_of_lvalue obj hl), notLv_of_exprAt hv (by vla_guard)⟩)
      · cases fl <;> cases vl <;> simp [Typed.node'] at h₁
    all_goals cases fl <;> cases vl <;> simp [Typed.node'] at h₁
  | bf, fl, vl, vo, true, ty, c, l, .atomicFence o, h₁, _, _, _ =>
    GEN.node' rfl (.inr (.inr (.inr (.inr (.inr trivial))))) (by simp) (by simp [seqRest]) (hat := fun _ => trivial)
  | bf, fl, vl, vo, true, ty, c, l, .atomicSignalFence o, h₁, _, _, _ =>
    GEN.node' rfl (.inr (.inr (.inr (.inr (.inr trivial))))) (by simp) (by simp [seqRest]) (hat := fun _ => trivial)

theorem ge_lvalueAt (hc : SCtx L a P B) : ∀ {bf : Bool} (fl vl vo am : Bool) (e : Ast.Expr), IHLV L a P B fl vl vo am bf e
  | bf, fl, vl, vo, am, .mk (.var (.local x)) _ _ _, _, _, h₂, _ => .localVar (hc.bound x (by simpa [scE, scN] using h₂))
  | bf, fl, vl, vo, am, .mk (.var (.global s)) _ _ _, h₁, _, _, h₃ =>
    .globalVar (hc.resolve s (by simpa [Typed.lvalue, ctxOf] using h₁) (h₃ s (by simp [exprRefs, nodeRefs])))
  | bf, fl, vl, vo, am, .mk (.deref e _) _ _ _, h₁, hg, h₂, h₃ => by
    cases vl <;> simp only [Typed.lvalue, Bool.and_eq_true] at h₁ <;>
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_exprAt hc fl _ vo am e h₁.1 (by vla_guard) (by simpa [scE, scN] using h₂) (by simpa [exprRefs, nodeRefs] using h₃))
  | bf, fl, vl, vo, am, .mk (.member e _ _) _ _ _, h₁, hg, h₂, h₃ => by
    simp only [Typed.lvalue, Bool.and_eq_true, decide_eq_true_eq] at h₁
    exact ge_one rfl (.inl (by simpa [hc.enums, NodeInSlice] using h₁.1.2)) rfl
      (ge_lvalueAt hc fl _ vo am e h₁.1.1 (by vla_guard) (by simpa [scE, scN] using h₂) (by simpa [exprRefs, nodeRefs] using h₃))
  | bf, fl, vl, vo, am, .mk (.intConst _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.floatConst _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.stringLit s) _ _ _, h₁, _, _, _ => by
    simp only [Typed.lvalue, Bool.and_eq_true, ctxOf] at h₁
    exact .stringLit (hc.str s h₁.2)
  | bf, fl, vl, vo, am, .mk (.conv _ _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.unary _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.logNot _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.arith _ _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.cmp _ _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.ptrAdd _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.ptrDiff _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.logAnd _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.logOr _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.cond _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.comma _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.addrOf _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.bitField _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.assign _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.compoundAssign _ _ _ _ _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.ptrCompoundAssign _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.incDec _ _ _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.ptrIncDec _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.call _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.builtin _ _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.vaArg _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.compoundLit _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.stmtExpr _ _ _) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.complexConst ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.vlaSizeof ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.vmPtrAdd ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.vmPtrDiff ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.complexPart ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.intPtrAddAssign ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicLoad ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicStore ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicExchange ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicRMW ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicCompareExchange ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicFence ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.atomicSignalFence ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.sizeofType ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h
  | bf, fl, vl, vo, am, .mk (.alignofType ..) _ _ _, h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.lvalue] at h

theorem ge_argsAt (hc : SCtx L a P B) : ∀ {bf : Bool} (fl vl vo am : Bool) (args : Array Ast.Expr) (qs : List QualType),
    Typed.argList (ctxOf P a) args.toList qs fl vl vo am bf = true → (vl = true → Expr.argsVlaStore args = false) →
      scArgs P.enums B args = true → (∀ s ∈ exprArrRefs args, s ∈ usedSyms P) → ∀ e ∈ args.toList, GEN L a bf e
  | bf, fl, vl, vo, am, ⟨es⟩, qs, h₁, hg, h₂, h₃ => ge_listAt hc fl vl vo am es qs h₁ (fun h => by simpa [Expr.argsVlaStore] using hg h)
      (by simpa [scArgs] using h₂) (by simpa [exprArrRefs] using h₃)

theorem ge_listAt (hc : SCtx L a P B) : ∀ {bf : Bool} (fl vl vo am : Bool) (es : List Ast.Expr) (qs : List QualType),
    Typed.argList (ctxOf P a) es qs fl vl vo am bf = true → (vl = true → Expr.listVlaStore es = false) →
      scList P.enums B es = true → (∀ s ∈ exprListRefs es, s ∈ usedSyms P) → ∀ e ∈ es, GEN L a bf e
  | bf, _, _, _, am, [], _, _, _, _, _ => fun _ he => by cases he
  | bf, fl, vl, vo, am, e :: es, q :: qs, h₁, hg, h₂, h₃ => by
    have hh : Typed.expr (ctxOf P a) e fl vl vo am bf = true ∧ Typed.argList (ctxOf P a) es qs fl vl vo am bf = true := by
      cases fl <;> cases vl <;> simp only [Typed.argList, Bool.and_eq_true] at h₁ <;> exact ⟨h₁.1.1.1, h₁.2⟩
    simp only [scList, Bool.and_eq_true] at h₂
    simp only [exprListRefs] at h₃
    have ih := ge_listAt hc fl vl vo am es qs hh.2 (by vla_guard) h₂.2 (refs_sub h₃).2
    have he := ge_exprAt hc fl vl vo am e hh.1 (by vla_guard) h₂.1 (refs_sub h₃).1
    intro x hx
    rcases List.mem_cons.1 hx with h | hx
    · exact h ▸ he
    · exact ih x hx
  | bf, fl, vl, _, am, _ :: _, [], h, _, _, _ => by cases fl <;> cases vl <;> simp [Typed.argList] at h
end

/-! The flag `vla := false`: no guard. -/

theorem ge_expr (hc : SCtx L a P B) (fl vo : Bool) (e : Ast.Expr) : IHE L a P B fl vo e :=
  fun h₁ h₂ h₃ => (ge_exprAt hc fl false vo false e h₁ (fun h => absurd h Bool.false_ne_true) h₂ h₃).1

theorem ge_lvalue (hc : SCtx L a P B) (fl vo : Bool) (e : Ast.Expr) : IHL L a P B fl vo e :=
  fun h₁ h₂ h₃ => (ge_lvalueAt hc fl false vo false e h₁ (fun h => absurd h Bool.false_ne_true) h₂ h₃).1

theorem ge_node (hc : SCtx L a P B) (fl vo : Bool) (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode)
    (h₁ : Typed.node' (ctxOf P a) ty n fl false vo = true) : scN P.enums B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) →
      GE L a (.mk n ty c l) :=
  fun h₂ h₃ => (ge_nodeAt hc fl false vo false ty c l n h₁ (fun h => absurd h Bool.false_ne_true) h₂ h₃).1

theorem ge_args (hc : SCtx L a P B) (fl vo : Bool) (args : Array Ast.Expr) (qs : List QualType)
    (h₁ : Typed.argList (ctxOf P a) args.toList qs fl false vo = true) : scArgs P.enums B args = true →
      (∀ s ∈ exprArrRefs args, s ∈ usedSyms P) → ∀ e ∈ args.toList, GE L a e :=
  fun h₂ h₃ e he => (ge_argsAt hc fl false vo false args qs h₁ (fun h => absurd h Bool.false_ne_true) h₂ h₃ e he).1

theorem ge_nodeF (hc : SCtx L a P B) (vo : Bool) (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode)
    (h₁ : Typed.nodeF (ctxOf P a) ty n false vo = true) : scN P.enums B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) →
      GE L a (.mk n ty c l) :=
  fun h₂ h₃ => (ge_nodeFAt hc false vo false ty c l n h₁ (fun h => absurd h Bool.false_ne_true) h₂ h₃).1

theorem ge_list (hc : SCtx L a P B) (fl vo : Bool) (es : List Ast.Expr) (qs : List QualType)
    (h₁ : Typed.argList (ctxOf P a) es qs fl false vo = true) : scList P.enums B es = true →
      (∀ s ∈ exprListRefs es, s ∈ usedSyms P) → ∀ e ∈ es, GE L a e :=
  fun h₂ h₃ e he => (ge_listAt hc fl false vo false es qs h₁ (fun h => absurd h Bool.false_ne_true) h₂ h₃ e he).1

/-! The calls returned in memory at statement position (`Typed.memStmt`,
Quake Q5 PR C2-low-1b), typed at `vla := false` only. -/

/-- A result returned in memory is of a structure, so `noAbiTy` does
not exclude it. -/
theorem noAbi_of_retInMem {T T' : Target} {cs : Array Composite} {es : Array EnumInfo} {t : CType}
    (h : retInMem T cs es t = true) : noAbiTy T' t = false := by
  cases t <;> first | rfl | simp [retInMem] at h

/-- A call `Typed.memCallOk` types is good: its result is returned in
memory (`NodeOK`'s `retInMem` disjunct). -/
theorem ge_memCall (hc : SCtx L a P B) {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty rty : QualType} {c : ValueCat} {l : SrcPos} {fl vo am : Bool}
    (h : Typed.memCallOk (ctxOf P a) fn args fty rty fl vo am bf = true) (h₂ : scN P.enums B (.call fn args fty gen) = true)
    (h₃ : ∀ s ∈ nodeRefs (.call fn args fty gen), s ∈ usedSyms P) : GEN L a bf (.mk (.call fn args fty gen) ty c l) := by
  simp only [Typed.memCallOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hrm⟩, -⟩, hca⟩, hargs⟩, -⟩ := h
  simp only [scN, Bool.and_eq_true] at h₂
  simp only [nodeRefs] at h₃
  have hgf : GEN L a bf fn := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
    rcases hf with hf | ⟨hf, -⟩
    · exact ge_callee hc hf (refs_sub h₃).1
    · exact ge_exprAt hc fl false vo am fn hf (fun h => absurd h Bool.false_ne_true) h₂.1 (refs_sub h₃).1
  refine GEN.node' rfl (.inr (.inl ⟨_, _, _, _, rfl, fun x hx => hc.target ▸ (argList_noAbiAt hargs x hx).1,
    fun x hx => (argList_noAbiAt hargs x hx).2, noAbi_of_retInMem hrm,
    .inr (by rw [hc.target, hc.comps, hc.enums]; exact hrm),
    fun x hx => hc.target ▸ argList_vaTrail hargs hca x hx⟩)) (fun e he => ?_)
    (by simp [seqRest])
  rcases List.mem_cons.1 he with rfl | he
  · exact hgf
  · exact ge_argsAt hc fl false vo am args _ hargs (fun h => absurd h Bool.false_ne_true) h₂.2 (refs_sub h₃).2 e he

/-- A memory statement's expression (`Typed.memStmt`) is good, and not a
designator. -/
theorem ge_memStmt (hc : SCtx L a P B) {e : Ast.Expr} {fl vo am : Bool} (h : Typed.memStmt (ctxOf P a) e fl vo am bf = true)
    (h₂ : scE P.enums B e = true) (h₃ : ∀ s ∈ exprRefs e, s ∈ usedSyms P) : GEN L a bf e ∧ NotLv (.src e) := by
  unfold Typed.memStmt at h
  split at h
  · exact ⟨ge_memCall hc h (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃), by simp [NotLv]⟩
  · rename_i x fn args fty gen rty c' l' ty c lc
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, -⟩, hvl⟩, hmc⟩, -⟩, -⟩, hok⟩ := h
      simp only [scE, scN, Bool.and_eq_true] at h₂
      simp only [exprRefs, nodeRefs] at h₃
      have hok' : Slice.copyOk (L.comps a.unit) (L.enums a.unit) k = true := by rw [hc.comps, hc.enums]; exact hok
      obtain ⟨n, al, hn, -, -, -, hlo, -, hnv⟩ := copyOk_facts hok' hk hvl
      refine ⟨ge_two rfl (.inr (.inr (.inr (.inl (by
          simp only [AggOK, hc.target]; exact ⟨⟨k, hk⟩, by rw [hn]; rfl, hvl, hnv, hlo⟩))))) rfl
        (ge_lvalueAt hc fl false vo am x hx (fun h => absurd h Bool.false_ne_true) h₂.1 (refs_sub h₃).1)
        (ge_memCall hc hmc (by simpa [scN] using h₂.2) (by simpa [nodeRefs] using (refs_sub h₃).2))
        fun _ => ⟨.src (lvSrc_of_lvalue x hx), by simp [NotLv]⟩, by simp [NotLv]⟩
    · cases h
  · cases h

end VerifiedCC.Proof.Progress
