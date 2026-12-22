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

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

/-! ### Slice types -/

theorem slice_ty {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ qs.volatile = false ∧ Slice.CType.slice? t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.slice?] at h
  split at h
  · rename_i hq
    simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨t, qs, w, rfl, hq.1.1, h⟩
  · cases h

theorem ctype_slice {t : CType} {τ : Slice.Ty} (h : Slice.CType.slice? t = some τ) :
    (∃ k, Slice.intKindOk k = true ∧ t = .int k ∧ τ = .int k) ∨ ∃ q τ', t = .pointer q ∧ τ = .ptr τ' := by
  unfold Slice.CType.slice? at h
  split at h
  · rename_i k
    split at h
    · cases h; exact .inl ⟨k, by assumption, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · split at h
      · cases h; exact .inr ⟨_, _, rfl, rfl⟩
      · cases h
    · cases h
  · rename_i q _ _ _
    obtain ⟨σ, -, h⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨q, σ, rfl, h.symm⟩
  · cases h

/-! ### The shapes of `sliceV?` (volatile part (c), c-2a-iii)

`Slice.QualType.sliceV?` has the shapes `slice?` has: an integer kind of
the slice or a pointer (as `Lower.sliceV_ty` and `Lower.ctype_sliceV`,
which `Proof/Lower/SliceV.lean` states without this file's imports). -/

theorem sliceV_tyP {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.sliceV? q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ Slice.CType.sliceV? t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.sliceV?] at h
  split at h
  · exact ⟨t, qs, w, rfl, h⟩
  · cases h

theorem ctype_sliceVP {t : CType} {τ : Slice.Ty} (h : Slice.CType.sliceV? t = some τ) :
    (∃ k, Slice.intKindOk k = true ∧ t = .int k ∧ τ = .int k) ∨ ∃ q τ', t = .pointer q ∧ τ = .ptr τ' := by
  unfold Slice.CType.sliceV? at h
  split at h
  · rename_i k
    split at h
    · cases h; exact .inl ⟨k, by assumption, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · rcases ctype_slice h with ⟨_, -, h', -⟩ | ⟨_, τ', h', rfl⟩
    · cases h'
    · exact .inr ⟨_, τ', h', rfl⟩
  · obtain ⟨σ, -, h⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨_, σ, rfl, h.symm⟩
  · cases h

theorem scalar_access {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
    q.quals.volatile = false ∧ (accessOf Target.x86_64_linux q).isSome = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, hn, ht⟩ := slice_ty hτ
  refine ⟨?_, ?_⟩
  · exact hn
  · rcases ctype_slice ht with ⟨k, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
    · cases k <;> first | rfl | simp [Slice.intKindOk] at hk
    · obtain ⟨t', _, _⟩ := q'
      cases t' <;> rfl

/-- A slice type is a scalar type (`C.IsScalar`): an integer or a
pointer. -/
theorem slice_isScalar {T : Target} {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
    IsScalar T q.ty := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> trivial

/-- A slice type is not floating. -/
theorem slice_notFlt {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) : isFltTy q.ty = false := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> rfl

/-- The arguments of a typed call have slice types, none floating. -/
theorem argList_notFlt {X : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList X es qs = true → ∀ x ∈ es, isFltTy x.ty.ty = false
  | [], [], _, x, hx => by cases hx
  | e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · apply slice_notFlt; show (Typed.tyOf x).isSome = true; rw [h.1.1.2]; exact h.1.2
    · exact argList_notFlt h.2 x hx
  | [], _ :: _, h, _, _ => by simp [Typed.argList] at h
  | _ :: _, [], h, _, _ => by simp [Typed.argList] at h

/-- A slice type is no structure or union. -/
theorem slice_notComp {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) : ∀ c, q.ty ≠ .composite c := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro c hc <;> cases hc

/-- Nor is a slice type at the flag `vo` (`Slice.QualType.sliceV?` at
`true`, which admits `volatile`). -/
theorem sliceAt_notComp {vo : Bool} {q : QualType}
    (h : ((match vo with | false => Slice.QualType.slice? q | true => Slice.QualType.sliceV? q)).isSome = true) :
    ∀ c, q.ty ≠ .composite c := by
  cases vo
  · exact slice_notComp h
  · obtain ⟨t, qs, w⟩ := q
    intro c hc
    change t = .composite c at hc
    subst hc
    simp [Slice.QualType.sliceV?, Slice.CType.sliceV?] at h

/-- Nor of enumerated type. -/
theorem slice_notEnum {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
    ∀ e, q.ty.nonAtomic ≠ .enum e := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro e he <;> cases he

/-- Nor floating, atomic or not. -/
theorem slice_notFltKind {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
    ∀ fk, q.ty.nonAtomic ≠ .float fk := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro fk he <;> cases he

/-- Nor of atomic complex type. -/
theorem slice_notAtomicCplx {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
    ∀ fk sz al, q.ty ≠ .atomic (.complex fk) sz al := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> intro fk sz al he <;> cases he

/-- Nor are the arguments of a typed call. -/
theorem argList_notComp {X : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs : List QualType}, Typed.argList X es qs = true → ∀ x ∈ es, ∀ c, x.ty.ty ≠ .composite c
  | [], [], _, x, hx => by cases hx
  | e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · apply slice_notComp; show (Typed.tyOf x).isSome = true; rw [h.1.1.2]; exact h.1.2
    · exact argList_notComp h.2 x hx
  | [], _ :: _, h, _, _ => by simp [Typed.argList] at h
  | _ :: _, [], h, _, _ => by simp [Typed.argList] at h

/-- The result type of a well-formed function type is a slice type or
`void`, not floating. -/
theorem funType_notFlt {f : FunType} (hf : Typed.funTypeOk f = true) : isFltTy f.ret.ty = false := by
  simp only [Typed.funTypeOk, Bool.and_eq_true, Bool.or_eq_true] at hf
  rcases hf.2 with h | h
  · exact slice_notFlt (Typed.sigTyOk_slice h)
  · generalize f.ret = q at h ⊢
    obtain ⟨t, _, _⟩ := q
    cases t <;> first | rfl | simp [Slice.isVoidTy] at h

/-- Nor a structure or union. -/
theorem funType_notComp {f : FunType} (hf : Typed.funTypeOk f = true) : ∀ c, f.ret.ty ≠ .composite c := by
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
theorem flt_access {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    (accessOf Target.x86_64_linux q).isSome = true := by
  obtain ⟨ht, hk, -⟩ := flt?_inv h
  unfold accessOf; rw [ht]; rcases hk with rfl | rfl <;> rfl

theorem flt_isFlt {k : FloatKind} (hk : k = .float ∨ k = .double) : IsFlt Target.x86_64_linux (.float k) := by
  rcases hk with rfl | rfl <;> rfl

/-- An integer type of the slice has at most 64 bits on x86-64. -/
theorem sliceInt_inv {q : QualType} {k : IntKind} (h : Slice.QualType.slice? q = some (.int k)) :
    q.ty = .int k ∧ IsInt64 Target.x86_64_linux q.ty := by
  obtain ⟨t, qs, w, rfl, -, hs⟩ := slice_ty h
  rcases ctype_slice hs with ⟨k', hk, rfl, he⟩ | ⟨q', τ', -, he⟩
  · cases he
    refine ⟨rfl, ?_⟩
    simp only [QualType.ty, IsInt64]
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

theorem srcInt_int64 {q : QualType}
    (h : (match Slice.QualType.slice? q with | some (.int _) => true | _ => false) = true) :
    IsInt64 Target.x86_64_linux q.ty := by
  cases hq : Slice.QualType.slice? q with
  | none => rw [hq] at h; cases h
  | some τ =>
    cases τ with
    | int k => exact (sliceInt_inv hq).2
    | _ => rw [hq] at h; cases h

theorem dstInt_int64 {q : QualType}
    (h : (match Slice.QualType.slice? q with | some (.int kd) => kd != .bool | _ => false) = true) :
    IsInt64 Target.x86_64_linux q.ty ∧ q.ty ≠ .int .bool := by
  cases hq : Slice.QualType.slice? q with
  | none => rw [hq] at h; cases h
  | some τ =>
    cases τ with
    | int k =>
      rw [hq] at h
      obtain ⟨ht, h64⟩ := sliceInt_inv hq
      refine ⟨h64, ?_⟩
      rw [ht]; intro he; cases he; exact absurd h (by decide)
    | _ => rw [hq] at h; cases h

/-- The conversions of the floats slice are the semantics'. -/
theorem fltConvOk_inSlice {k : ConvKind} {src dst : QualType} (h : Slice.fltConvOk k src dst = true) :
    ConvInSlice Target.x86_64_linux k src.ty dst.ty := by
  have hb : ∀ a b : ConvKind, (a == b) = true ↔ a = b := by intro a b; cases a <;> cases b <;> decide
  unfold Slice.fltConvOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, hb] at h
  rcases h with (h | h) | h
  · have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have a := srcInt_int64 h₁; have b := fltQ_isFlt h₂
    rcases h₃ with (rfl | rfl) | rfl <;> exact .inr (.inl ⟨by simp, a, b⟩)
  · have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have a := fltQ_isFlt h₁; have b := dstInt_int64 h₂
    rcases h₃ with rfl | rfl <;> exact .inr (.inr (.inl ⟨by simp, a, b.1, b.2⟩))
  · have ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have a := fltQ_isFlt h₁; have b := fltQ_isFlt h₂
    rcases h₃ with ((rfl | rfl) | rfl) | rfl <;> exact .inr (.inr (.inr (.inl ⟨by simp, a, b⟩)))

theorem optFk_beq : ∀ a b : Option FloatKind, (a == b) = true ↔ a = b := by
  intro a b; rcases a with _ | ⟨_ | _ | _⟩ <;> rcases b with _ | ⟨_ | _ | _⟩ <;> decide

theorem slice_noAbi {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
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
theorem slice_va {q : QualType} (h : (Slice.QualType.slice? q).isSome = true) :
    (vaClass Target.x86_64_linux q.ty).isSome = true ∧ (chunkOf Target.x86_64_linux q.ty).isSome = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, hk, rfl, -⟩ | ⟨q', τ', rfl, -⟩
  · cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨rfl, rfl⟩
  · obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> exact ⟨rfl, rfl⟩

/-- So does a floating type of the slice (`float`, `double`). -/
theorem fltQ_va {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    (vaClass Target.x86_64_linux q.ty).isSome = true ∧ (chunkOf Target.x86_64_linux q.ty).isSome = true := by
  obtain ⟨ht, hk, -⟩ := flt?_inv h; rw [ht]; rcases hk with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The arguments of a typed call, at either flag, have a `va_list`
class and a chunk: their types are of the slice, or floating at `true`. -/
theorem argList_vaAt {X : Typed.Ctx} : ∀ {fl : Bool} {es : List Ast.Expr} {qs : List QualType},
    Typed.argList X es qs fl = true → ∀ x ∈ es,
      (vaClass Target.x86_64_linux x.ty.ty).isSome = true ∧ (chunkOf Target.x86_64_linux x.ty.ty).isSome = true
  | _, [], [], _, x, hx => by cases hx
  | false, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · have hs : (Slice.QualType.slice? x.ty).isSome = true := by
        show (Typed.tyOf x).isSome = true; rw [h.1.1.2]; exact h.1.2
      exact slice_va hs
    · exact argList_vaAt h.2 x hx
  | true, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨⟨-, hsv⟩, hq⟩, -⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq, optFk_beq] at hsv
      rcases hq with hq | hq
      · have hs : (Slice.QualType.slice? x.ty).isSome = true := by rw [hsv.1]; exact hq
        exact slice_va hs
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hk' : Slice.QualType.flt? x.ty = some k := by rw [hsv.2]; exact hk
        exact fltQ_va hk'
    · exact argList_vaAt h.2 x hx
  | fl, [], _ :: _, h, _, _ => by cases fl <;> simp [Typed.argList] at h
  | fl, _ :: _, [], h, _, _ => by cases fl <;> simp [Typed.argList] at h

/-- The arguments of a typed call, at either flag, have types `noAbiTy`
does not exclude, and none is a structure or union. -/
theorem argList_noAbiAt {X : Typed.Ctx} : ∀ {fl : Bool} {es : List Ast.Expr} {qs : List QualType},
    Typed.argList X es qs fl = true → ∀ x ∈ es, noAbiTy Target.x86_64_linux x.ty.ty = false ∧ ∀ c, x.ty.ty ≠ .composite c
  | _, [], [], _, x, hx => by cases hx
  | false, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · have hs : (Slice.QualType.slice? x.ty).isSome = true := by
        show (Typed.tyOf x).isSome = true; rw [h.1.1.2]; exact h.1.2
      exact ⟨slice_noAbi hs, slice_notComp hs⟩
    · exact argList_noAbiAt h.2 x hx
  | true, e :: es, q :: qs, h, x, hx => by
    simp only [Typed.argList, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨⟨-, hsv⟩, hq⟩, -⟩ := h
      simp only [Typed.sameVal, Bool.and_eq_true, beq_iff_eq, optFk_beq] at hsv
      rcases hq with hq | hq
      · have hs : (Slice.QualType.slice? x.ty).isSome = true := by rw [hsv.1]; exact hq
        exact ⟨slice_noAbi hs, slice_notComp hs⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
        have hk' : Slice.QualType.flt? x.ty = some k := by rw [hsv.2]; exact hk
        exact ⟨fltQ_noAbi hk', fltQ_notComp hk'⟩
    · exact argList_noAbiAt h.2 x hx
  | fl, [], _ :: _, h, _, _ => by cases fl <;> simp [Typed.argList] at h
  | fl, _ :: _, [], h, _, _ => by cases fl <;> simp [Typed.argList] at h

/-! ### Slice types at the flag `vo` of volatile lvalues

`Slice.QualType.sliceAt? vo`: `slice?`, or at `true`, `sliceV?`, which
admits `volatile` at every level; both are integer kinds of the slice
or pointers (`sliceAt_tyCases`). -/

theorem sliceAt_tyCases {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    (∃ k, Slice.intKindOk k = true ∧ q.ty = .int k) ∨ ∃ q', q.ty = .pointer q' := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  cases vo
  · obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨k, hk, rfl, -⟩ | ⟨q', τ', rfl, -⟩
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inr ⟨q', rfl⟩
  · obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_tyP hτ
    rcases ctype_sliceVP ht with ⟨k, hk, rfl, -⟩ | ⟨q', τ', rfl, -⟩
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inr ⟨q', rfl⟩

theorem sliceAt_notFlt {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    isFltTy q.ty = false := by
  rcases sliceAt_tyCases h with ⟨k, -, ht⟩ | ⟨q', ht⟩ <;> rw [ht] <;> rfl

theorem sliceAt_noAbi {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    noAbiTy Target.x86_64_linux q.ty = false :=
  noAbiTy_false (sliceAt_notFlt h)

theorem sliceAt_notCompNA {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    ∀ c, q.ty.nonAtomic ≠ .composite c := by
  rcases sliceAt_tyCases h with ⟨k, -, ht⟩ | ⟨q', ht⟩ <;> rw [ht] <;> intro c hc <;> cases hc

theorem sliceAt_notEnum {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    ∀ e, q.ty.nonAtomic ≠ .enum e := by
  rcases sliceAt_tyCases h with ⟨k, -, ht⟩ | ⟨q', ht⟩ <;> rw [ht] <;> intro e he <;> cases he

theorem sliceAt_notAtomicCplx {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    ∀ fk sz al, q.ty ≠ .atomic (.complex fk) sz al := by
  rcases sliceAt_tyCases h with ⟨k, -, ht⟩ | ⟨q', ht⟩ <;> rw [ht] <;> intro fk sz al he <;> cases he

/-- A slice type at the flag `vo` has an access (`accessOf`). -/
theorem sliceAt_access {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    (accessOf Target.x86_64_linux q).isSome = true := by
  obtain ⟨t, qs, w⟩ := q
  rcases sliceAt_tyCases h with ⟨k, hk, ht⟩ | ⟨q', ht⟩ <;> simp only [QualType.ty] at ht <;> subst ht
  · cases k <;> first | rfl | simp [Slice.intKindOk] at hk
  · obtain ⟨t', _, _⟩ := q'
    cases t' <;> rfl

/-- A slice type at the flag `vo` has a `va_list` class and a chunk, as
`slice_va`. -/
theorem sliceAt_va {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? vo q).isSome = true) :
    (vaClass Target.x86_64_linux q.ty).isSome = true ∧ (chunkOf Target.x86_64_linux q.ty).isSome = true := by
  rcases sliceAt_tyCases h with ⟨k, hk, ht⟩ | ⟨q', ht⟩ <;> rw [ht]
  · cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨rfl, rfl⟩
  · obtain ⟨t', qs', w'⟩ := q'
    cases t' <;> exact ⟨rfl, rfl⟩

/-- The result type of a well-formed function type, at the flags `fl`
and `vo`: a slice type at `vo`, floating (at `fl := true`) or `void`. -/
theorem funType_ret {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk f fl vo = true) :
    (Slice.QualType.sliceAt? vo f.ret).isSome = true ∨ (Slice.QualType.flt? f.ret).isSome = true ∨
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
theorem funType_noAbiAt {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk f fl vo = true) :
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
theorem funType_retNotCompNA {f : FunType} {fl vo : Bool} (hf : Typed.funTypeOk f fl vo = true) :
    ∀ c, f.ret.ty.nonAtomic ≠ .composite c := by
  intro c hc
  rcases funType_ret hf with h | h | h
  · exact sliceAt_notCompNA h c hc
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    rw [(flt?_inv hk).1] at hc; cases hc
  · generalize f.ret = q at h hc
    obtain ⟨t, _, _⟩ := q
    cases t <;> simp_all [Slice.isVoidTy, QualType.ty, CType.nonAtomic]

theorem int_ty {q : QualType} (h : Typed.qIsInt q = true) : ∃ k, q.ty = .int k := by
  simp only [Typed.qIsInt, beq_iff_eq] at h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl, -⟩ | ⟨q', τ', rfl, h'⟩
  · exact ⟨_, rfl⟩
  · cases h'

theorem intTy_ty {q : QualType} (h : Typed.qIsIntTy q = true) : ∃ k, q.ty = .int k := by
  unfold Typed.qIsIntTy at h
  split at h
  · rename_i τ hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl, -⟩ | ⟨q', τ', rfl, h'⟩
    · exact ⟨_, rfl⟩
    · cases h'
  · cases h

theorem isIntTy_scalar {e : Ast.Expr} (h : Typed.isIntTy e = true) : (Slice.QualType.slice? e.ty).isSome = true := by
  unfold Typed.isIntTy Typed.qIsIntTy at h
  split at h
  · rename_i h'; simp [h']
  · cases h

theorem isIntTy_q {e : Ast.Expr} (h : Typed.isIntTy e = true) : Typed.qIsIntTy e.ty = true := h

theorem ptrTy_ty {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.slice? q = some (.ptr τ)) :
    ∃ p, q.ty = .pointer p := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl, h'⟩ | ⟨q', τ', rfl, -⟩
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

theorem ptr_ty {q : QualType} (h : Typed.qIsPtr q = true) : ∃ q', q.ty = .pointer q' := by
  unfold Typed.qIsPtr at h
  split at h
  · cases h
  · rename_i τ hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl, h'⟩ | ⟨q', τ', rfl, -⟩
    · cases h'
    · exact ⟨_, rfl⟩
  · cases h

theorem fnPtr_ty {q : QualType} (h : Typed.qIsFnPtr q = true) : ∃ q', q.ty = .pointer q' := by
  unfold Typed.qIsFnPtr at h
  cases hq : Slice.QualType.slice? q with
  | none => rw [hq] at h; cases h
  | some τ =>
    rw [hq] at h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hq
    rcases ctype_slice ht with ⟨_, -, rfl, rfl⟩ | ⟨q', τ', rfl, -⟩
    · simp [Slice.Ty.isFnPtr] at h
    · exact ⟨_, rfl⟩

theorem voidPtr_ty {q : QualType} (h : Typed.qIsVoidPtr q = true) : ∃ q', q.ty = .pointer q' := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | pointer q' => exact ⟨q', rfl⟩
  | _ => simp [Typed.qIsVoidPtr, fromVoidPtr, QualType.ty] at h

/-- The type of a pointer conversion `Typed` admits is a pointer. -/
theorem ptrConv_ty {q : QualType} (h : (Typed.qIsPtr q || Typed.qIsVoidPtr q) = true) :
    ∃ q', q.ty = .pointer q' := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact ptr_ty h
  · exact voidPtr_ty h

theorem isInt_scalar {e : Ast.Expr} (h : Typed.isInt e = true) : (Slice.QualType.slice? e.ty).isSome = true := by
  simp only [Typed.isInt, Typed.tyOf, beq_iff_eq] at h; simp [h]

theorem isPtr_scalar {e : Ast.Expr} (h : Typed.isPtr e = true) : (Slice.QualType.slice? e.ty).isSome = true := by
  unfold Typed.isPtr Typed.tyOf at h
  split at h
  · cases h
  · rename_i h'; simp [h']
  · cases h

theorem isPtr_q {e : Ast.Expr} (h : Typed.isPtr e = true) : Typed.qIsPtr e.ty = true := h

theorem isInt_q {e : Ast.Expr} (h : Typed.isInt e = true) : Typed.qIsInt e.ty = true := h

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

-- vol := false: generalised by c-2a-iii-2b-1
abbrev IHE (L : Linked) (a : Act) (P : Program) (B : List String) (fl : Bool) (e : Ast.Expr) : Prop :=
  Typed.expr (ctxOf P a) e fl = true → scE B e = true → (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GE L a e

-- vol := false: generalised by c-2a-iii-2b-1
abbrev IHL (L : Linked) (a : Act) (P : Program) (B : List String) (fl : Bool) (e : Ast.Expr) : Prop :=
  Typed.lvalue (ctxOf P a) e fl = true → scE B e = true → (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GE L a e

theorem refs_sub {xs ys : List String} {P : Program} (h : ∀ s ∈ xs ++ ys, s ∈ usedSyms P) :
    (∀ s ∈ xs, s ∈ usedSyms P) ∧ ∀ s ∈ ys, s ∈ usedSyms P :=
  ⟨fun s hs => h s (List.mem_append_left _ hs), fun s hs => h s (List.mem_append_right _ hs)⟩

/-- A byte swap or bit count the typing accepts is a node of the slice. -/
theorem bit_nodeInSlice {nm : String} {fe : Bool} {T : Target} {b : Builtin} {args : Array Ast.Expr} {ty : QualType} {arg res}
    (h : Typed.bitBuiltinOk b arg res = true) : NodeInSlice T (.builtin b args nm fe) ty := by
  cases b <;> simp_all [Typed.bitBuiltinOk, NodeInSlice, bitWidthOk]

/-- A designator `Typed.lvalue` accepts evaluates only to a designator
(`LvSrc`), at every flag: the operand shape of a volatile access
(`VolKids`) comes from the typing. -/
theorem lvSrc_of_lvalue {X : Typed.Ctx} {fl vl vo : Bool} : ∀ (e : Ast.Expr), Typed.lvalue X e fl vl vo = true → LvSrc e
  | ⟨n, ty, c, l⟩, h => by
    cases n with
    | var v => exact .var
    | stringLit s => exact .stringLit
    | deref e sb => exact .deref
    | member e ci i =>
      simp only [Typed.lvalue, Bool.and_eq_true] at h
      exact .member (lvSrc_of_lvalue e h.1.1)
    | _ => cases vl <;> simp [Typed.lvalue] at h

/-- An expression `Typed` types as a value is not a designator. -/
theorem notLv_of_expr {X : Typed.Ctx} {e : Ast.Expr} {fl vo : Bool} (h : Typed.expr X e fl false vo = true) :
    NotLv (.src e) := by
  obtain ⟨n, ty, c, l⟩ := e
  cases fl <;> cases vo <;> cases n <;> simp_all [NotLv, Typed.expr, Typed.node', Typed.fltNode, Typed.nodeF]

theorem ge_one {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {e : Ast.Expr}
    (hk : kidsOf n = some [e]) (hn : NodeOK L.target (L.comps a.unit) n ty) (hs : seqRest n = []) (he : GE L a e)
    (hv : VolOK L.target n ty → VolKids n [.src e] := by intro hv; simp [VolOK] at hv) :
    GE L a (.mk n ty c l) :=
  GE.node' hk hn (by simpa using he) (by simp [hs]) (by simpa using hv)

theorem ge_two {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {x y : Ast.Expr}
    (hk : kidsOf n = some [x, y]) (hn : NodeOK L.target (L.comps a.unit) n ty) (hs : seqRest n = []) (hx : GE L a x)
    (hy : GE L a y) (hv : VolOK L.target n ty → VolKids n [.src x, .src y] := by intro hv; simp [VolOK] at hv) :
    GE L a (.mk n ty c l) :=
  GE.node' hk hn (by simp [hx, hy]) (by simp [hs]) (by simpa using hv)

theorem ge_callee (hc : SCtx L a P B) {fn : Ast.Expr} (h : Typed.callee (ctxOf P a) fn = true)
    (hr : ∀ s ∈ exprRefs fn, s ∈ usedSyms P) : GE L a fn := by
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
-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_convInt {fl cf fe : Bool} {rp} {k : ConvKind} {e : Ast.Expr} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (ih : IHE L a P B fl e) (hk : Typed.intConv k = true)
    (h₁ : Typed.node' (ctxOf P a) ty (.conv k e cf fe rp) fl = true) (h₂ : scN B (.conv k e cf fe rp) = true)
    (h₃ : ∀ s ∈ nodeRefs (.conv k e cf fe rp), s ∈ usedSyms P) : GE L a (.mk (.conv k e cf fe rp) ty c l) := by
  have hn : Typed.intConv k = true ∧ Typed.expr (ctxOf P a) e fl = true ∧
      ((Typed.isIntTy e = true ∧ Typed.qIsIntTy ty = true ∧ Typed.qIsBool ty = false) ∨
        Slice.identityPtrCast k e.ty ty = true) := by
    cases k <;> simp_all [Typed.node', Typed.intConv]
  simp only [scN, Bool.and_eq_true] at h₂
  have hn' : NodeInSlice L.target (.conv k e cf fe rp) ty := by
    rcases hn.2.2 with hc' | hid
    · have hint : (∃ k₁, e.ty.ty = .int k₁) ∧ ∃ k₂, ty.ty = .int k₂ :=
        ⟨intTy_ty (isIntTy_q hc'.1), intTy_ty hc'.2.1⟩
      cases k <;> simp only [Typed.intConv] at hk <;> first | exact Or.inl hint | cases hk
    · obtain ⟨rfl, ⟨τ, hτ⟩, -, hcomp⟩ := identityPtrCast_spec hid
      obtain ⟨p, hp⟩ := ptrTy_ty hτ
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨p, hp, hcomp⟩⟩))))))
  exact ge_one rfl (.inl hn') rfl (ih hn.2.1 h₂.2 (by simpa [nodeRefs] using h₃))
    fun hv => by cases k <;> simp [VolOK, Typed.intConv] at hv hk

mutual
-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_expr (hc : SCtx L a P B) : ∀ (fl : Bool) (e : Ast.Expr), IHE L a P B fl e
  | false, .mk n ty c l, h₁, h₂, h₃ => ge_node hc false ty c l n (by simpa [Typed.expr] using h₁)
      (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃)
  | true, .mk n ty c l, h₁, h₂, h₃ => by
    simp only [Typed.expr] at h₁
    split at h₁
    · exact ge_nodeF hc ty c l n h₁ (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃)
    · exact ge_node hc true ty c l n h₁ (by simpa [scE] using h₂) (by simpa [exprRefs] using h₃)

/-- The nodes of the floats slice (`Typed.nodeF`) have rules. -/
-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_nodeF (hc : SCtx L a P B) : ∀ (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode),
    Typed.nodeF (ctxOf P a) ty n = true → scN B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) →
      GE L a (.mk n ty c l)
  | ty, _, _, .floatConst v, h₁, _, _ => by
    simp only [Typed.nodeF] at h₁
    cases v with
    | binary32 b =>
      simp only [Typed.fltConstOk, optFk_beq] at h₁
      exact .floatConst (flt?_inv h₁).1 (by rw [hc.target]; rfl) rfl
    | binary64 b =>
      simp only [Typed.fltConstOk, optFk_beq] at h₁
      exact .floatConst (flt?_inv h₁).1 (by rw [hc.target]; rfl) rfl
    | _ => simp [Typed.fltConstOk] at h₁
  | ty, _, _, .conv k e cf fe _, h₁, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    have hr : ∀ s ∈ exprRefs e, s ∈ usedSyms P := by simpa [nodeRefs] using h₃
    cases k with
    | lvalue =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      obtain ⟨⟨hl, hf⟩, -⟩ := h₁
      obtain ⟨fk, hfk, -, -, hv⟩ := isFlt_inv hf
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; exact ⟨hv, flt_access hfk⟩)) rfl
        (ge_lvalue hc true e hl h₂.2 hr) fun _ => .src (lvSrc_of_lvalue e hl)
    | toBool =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      obtain ⟨⟨he, hf⟩, -⟩ := h₁
      obtain ⟨fk, -, ht, hk, -⟩ := isFlt_inv hf
      exact ge_one rfl (.inl (by
          simp only [NodeInSlice, ConvInSlice, hc.target, ht]
          exact .inl (by rcases hk with rfl | rfl <;> rfl))) rfl
        (ge_expr hc true e he h₂.2 hr)
    | arrayDecay | functionDecay =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_expr hc true e h₁.1 h₂.2 hr)
    | intPromotion | usualArith | nullToPointer | pointerToInt | intToPointer | pointerToPointer | toVoid
    | defaultArgPromotion | assign | cast | toTransparentUnion =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      have hs := fltConvOk_inSlice h₁.2
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; exact hs)) rfl (ge_expr hc true e h₁.1 h₂.2 hr)
  | _, _, _, .unary o k e, h₁, h₂, h₃ => by
    cases o
    case neg =>
      simp only [Typed.nodeF, Bool.and_eq_true] at h₁
      obtain ⟨⟨⟨he, -⟩, hk⟩, -⟩ := h₁
      obtain ⟨-, f, -, -, hf⟩ := fltArithOk_some hk
      exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target, hf]; exact .inr (.inl (by simp)))) rfl
        (ge_expr hc true e he (by simpa [scN] using h₂) (by simpa [nodeRefs] using h₃))
    all_goals simp [Typed.nodeF] at h₁
  | _, _, _, .logNot e, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_expr hc true e h₁.1.1 (by simpa [scN] using h₂) (by simpa [nodeRefs] using h₃))
  | _, _, _, .arith _ k x y _, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨hop, hk⟩, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    obtain ⟨-, f, -, -, hf⟩ := fltArithOk_some hk
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target, hf]; exact .inr (.inl ⟨fltOp_some hop, rfl⟩))) rfl
      (ge_expr hc true x hx h₂.1 (refs_sub h₃).1) (ge_expr hc true y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .cmp _ k x y _, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hk, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target]; exact .inr (.inr (.inl (fltCmpOk_some hk))))) rfl
      (ge_expr hc true x hx h₂.1 (refs_sub h₃).1) (ge_expr hc true y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .logAnd x y, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc true x h₁.1.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc true y h₁.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .logOr x y, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc true x h₁.1.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc true y h₁.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .comma x y, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc true x h₁.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc true y h₁.1.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .cond x y z, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have r₁ := refs_sub h₃
    have r₂ := refs_sub r₁.1
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc true x h₁.1.1.1.1 h₂.1.1 r₂.1)
      (by simpa [seqRest] using ⟨ge_expr hc true y h₁.1.1.2 h₂.1.2 r₂.2, ge_expr hc true z h₁.1.2 h₂.2 r₁.2⟩)
  | _, _, _, .assign x y, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨hx, hf⟩, hy⟩, -⟩, -⟩ := h₁
    obtain ⟨fk, hfk, -, -, hv⟩ := isFlt_inv hf
    exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target]; exact ⟨hv, flt_access hfk⟩)) rfl
      (ge_lvalue hc true x hx h₂.1 (refs_sub h₃).1) (ge_expr hc true y hy h₂.2 (refs_sub h₃).2)
      fun _ => ⟨.src (lvSrc_of_lvalue x hx), notLv_of_expr hy⟩
  | _, _, _, .compoundAssign _ k x y ct c₁ c₂ _, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hop, hk⟩, hx⟩, hlt⟩, hy⟩, -⟩, -⟩, hc₁⟩, hc₂⟩ := h₁
    have hcb : ∀ a b : ConvKind, (a == b) = true ↔ a = b := by intro a b; cases a <;> cases b <;> decide
    rw [hcb] at hc₁ hc₂; subst hc₁ hc₂
    obtain ⟨fk, f, hct, hfmt, hf⟩ := fltArithOk_some hk
    obtain ⟨hct', hfk, -⟩ := flt?_inv hct
    have hctF : IsFlt Target.x86_64_linux ct.ty := by rw [hct']; exact flt_isFlt hfk
    have hlv : x.ty.quals.volatile = false ∧ (accessOf Target.x86_64_linux x.ty).isSome = true ∧
        ConvInSlice Target.x86_64_linux .usualArith x.ty.ty ct.ty ∧
        ConvInSlice Target.x86_64_linux (fltBack .assign x.ty.ty) ct.ty x.ty.ty := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hlt
      rcases hlt with ⟨hix, hnb⟩ | hfx
      · have ha := scalar_access (isIntTy_scalar hix)
        have hint : IsInt64 Target.x86_64_linux x.ty.ty ∧ x.ty.ty ≠ .int .bool := by
          unfold Typed.isIntTy Typed.qIsIntTy at hix
          split at hix
          · rename_i kx hq
            obtain ⟨ht, h64⟩ := sliceInt_inv hq
            refine ⟨h64, ?_⟩
            rw [ht]; intro he; cases he
            simp [Typed.qIsBool, hq] at hnb
          · cases hix
        have hback : fltBack .assign x.ty.ty = .assign := by
          unfold fltBack; split
          · rename_i he; exact absurd he hint.2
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
        simp only [NodeInSlice, hc.target]
        exact ⟨hlv.1, hlv.2.1, .inr ⟨fltOp_some hop, ⟨fk, f, hct', hfmt, hf⟩, hlv.2.2.1, hlv.2.2.2⟩⟩)) rfl
      (ge_lvalue hc true x hx h₂.1 (refs_sub h₃).1) (ge_expr hc true y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .incDec _ _ x k ct _, h₁, h₂, h₃ => by
    simp only [Typed.nodeF, Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨⟨hx, hf⟩, hct⟩, hk⟩, -⟩ := h₁
    obtain ⟨fx, hfx, htx, hkx, hvx⟩ := isFlt_inv hf
    simp only [Typed.fltOf, hfx, optFk_beq] at hct hk
    obtain ⟨fk, f, he, hfmt, harith⟩ := fltArithOk_some hk
    cases he
    have hctt := (flt?_inv hct).1
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice, hc.target]
        exact ⟨hvx, flt_access hfx, .inr ⟨fx, f, htx, by rw [hctt, htx], hfmt, harith⟩⟩)) rfl
      (ge_lvalue hc true x hx h₂ (by simpa [nodeRefs] using h₃))
  | _, _, _, .intConst _, h, _, _ | _, _, _, .sizeofType .., h, _, _ | _, _, _, .alignofType .., h, _, _
  | _, _, _, .var _, h, _, _ | _, _, _, .stringLit _, h, _, _ | _, _, _, .ptrAdd .., h, _, _
  | _, _, _, .ptrDiff .., h, _, _ | _, _, _, .deref .., h, _, _ | _, _, _, .member .., h, _, _
  | _, _, _, .bitField .., h, _, _ | _, _, _, .addrOf _, h, _, _ | _, _, _, .ptrCompoundAssign .., h, _, _
  | _, _, _, .ptrIncDec .., h, _, _ | _, _, _, .call .., h, _, _ | _, _, _, .builtin .., h, _, _
  | _, _, _, .vaArg _, h, _, _ | _, _, _, .compoundLit .., h, _, _ | _, _, _, .stmtExpr .., h, _, _
  | _, _, _, .complexConst .., h, _, _ | _, _, _, .vlaSizeof .., h, _, _ | _, _, _, .vmPtrAdd .., h, _, _
  | _, _, _, .vmPtrDiff .., h, _, _ | _, _, _, .complexPart .., h, _, _ | _, _, _, .intPtrAddAssign .., h, _, _
  | _, _, _, .atomicLoad .., h, _, _ | _, _, _, .atomicStore .., h, _, _ | _, _, _, .atomicExchange .., h, _, _
  | _, _, _, .atomicRMW .., h, _, _ | _, _, _, .atomicCompareExchange .., h, _, _
  | _, _, _, .atomicFence .., h, _, _ | _, _, _, .atomicSignalFence .., h, _, _ => by simp [Typed.nodeF] at h

-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_node (hc : SCtx L a P B) : ∀ (fl : Bool) (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode),
    Typed.node' (ctxOf P a) ty n fl = true → scN B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) →
      GE L a (.mk n ty c l)
  | fl, _, _, _, .intConst _, _, _, _ => .intConst
  | fl, _, _, _, .sizeofType .., _, _, _ => .sizeofType
  | fl, _, _, _, .alignofType .., _, _, _ => .alignofType
  | fl, _, _, _, .conv .lvalue e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    have := scalar_access h₁.1.2
    exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc fl e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃)) fun _ => .src (lvSrc_of_lvalue e h₁.1.1)
  | fl, _, _, _, .conv .arrayDecay e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_lvalue hc fl e h₁.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .conv .toVoid e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice, ConvInSlice])) rfl
      (ge_expr hc fl e h₁.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, ty, _, _, .conv .nullToPointer e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using Or.inl ((Bool.or_eq_true_iff.1 h₁.2).elim ptr_ty fnPtr_ty))) rfl
      (ge_expr hc fl e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, ty, _, _, .conv .pointerToPointer e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    have hpp : (∃ q, e.ty.ty = .pointer q) ∧ ∃ q', ty.ty = .pointer q' := by
      rcases Bool.or_eq_true_iff.1 h₁.2 with h | h <;> simp only [Bool.and_eq_true] at h
      · exact ⟨ptr_ty (isPtr_q h.1), ptrConv_ty h.2⟩
      · -- Between two pointers to functions (fn-ptr F3b-i).
        exact ⟨fnPtr_ty (q := e.ty) h.1, fnPtr_ty h.2⟩
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using hpp)) rfl
      (ge_expr hc fl e h₁.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, ty, _, _, .conv .intPromotion e _ _ _, h₁, h₂, h₃ => ge_convInt (ge_expr hc fl e) rfl h₁ h₂ h₃
  | fl, ty, _, _, .conv .usualArith e _ _ _, h₁, h₂, h₃ => ge_convInt (ge_expr hc fl e) rfl h₁ h₂ h₃
  | fl, ty, _, _, .conv .defaultArgPromotion e _ _ _, h₁, h₂, h₃ => ge_convInt (ge_expr hc fl e) rfl h₁ h₂ h₃
  | fl, ty, _, _, .conv .assign e _ _ _, h₁, h₂, h₃ => ge_convInt (ge_expr hc fl e) rfl h₁ h₂ h₃
  | fl, ty, _, _, .conv .cast e _ _ _, h₁, h₂, h₃ => ge_convInt (ge_expr hc fl e) rfl h₁ h₂ h₃
  | fl, _, _, _, .unary _ k e, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨hk, he⟩, -⟩, -⟩ := h₁
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice]; exact .inl (arithOk_isSome hk))) rfl
      (ge_expr hc fl e he h₂ (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .logNot e, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_expr hc fl e h₁.1.1 h₂ (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .arith _ k x y _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hk, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice]; exact .inl (arithOk_isSome hk))) rfl
      (ge_expr hc fl x hx h₂.1 (refs_sub h₃).1) (ge_expr hc fl y hy h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .cmp _ k x y _, h₁, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have : Typed.expr (ctxOf P a) x fl = true ∧ Typed.expr (ctxOf P a) y fl = true ∧ (cmpIsInt k ∨ k = .pointer) := by
      cases k with
      | pointer => simp only [Typed.node', Bool.and_eq_true] at h₁; exact ⟨h₁.1.1.1, h₁.1.1.2, .inr rfl⟩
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
      (ge_expr hc fl x this.1 h₂.1 (refs_sub h₃).1) (ge_expr hc fl y this.2.1 h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .ptrAdd x y _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact ge_two rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_expr hc fl x h₁.1.1.1.1.1 h₂.1 (refs_sub h₃).1) (ge_expr hc fl y h₁.1.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .ptrDiff x y _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_expr hc fl x hx h₂.1 (refs_sub h₃).1) (ge_expr hc fl y hy h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .logAnd x y, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc fl x h₁.1.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc fl y h₁.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .logOr x y, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc fl x h₁.1.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc fl y h₁.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .comma x y, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc fl x h₁.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc fl y h₁.1.2 h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .cond x y z, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have r₁ := refs_sub h₃
    have r₂ := refs_sub r₁.1
    exact GE.node' rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc fl x h₁.1.1.1.1 h₂.1.1 r₂.1)
      (by simpa [seqRest] using ⟨ge_expr hc fl y h₁.1.1.2 h₂.1.2 r₂.2, ge_expr hc fl z h₁.1.2 h₂.2 r₁.2⟩)
  | fl, _, _, _, .addrOf e, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_lvalue hc fl e h₁.1 h₂ (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .assign x y, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨hx, h₁ | h₁⟩ := h₁
    · obtain ⟨⟨⟨hsx, hy⟩, -⟩, -⟩ := h₁
      have := scalar_access hsx
      exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
        (ge_lvalue hc fl x hx h₂.1 (refs_sub h₃).1) (ge_expr hc fl y hy h₂.2 (refs_sub h₃).2)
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
      have hok' : Slice.copyOk (L.comps a.unit) k = true := by rw [hc.comps]; exact hok
      obtain ⟨n, al, hn, -, -, -, hlo, -, hnv⟩ := copyOk_facts hok' hk hvl
      obtain ⟨n', al', hn', -, -, -, -, -, hnv'⟩ := copyOk_facts hok' hek hve
      have hge : GE L a e := ge_lvalue hc fl e he (by simp only [scE, scN, Bool.and_eq_true] at h₂; exact h₂.2.2)
        (by simpa [exprRefs, nodeRefs] using (refs_sub h₃).2)
      exact ge_two rfl (.inr (.inr (.inr (.inl (by
          simp only [AggOK, hc.target]; exact ⟨⟨k, hk⟩, by rw [hn]; rfl, hvl, hnv, hlo⟩))))) rfl
        (ge_lvalue hc fl x hx h₂.1 (refs_sub h₃).1)
        (GE.node' rfl (.inr (.inr (.inr (.inl (by
          simp only [AggOK, hc.target]; exact ⟨hve, hnv', ⟨k, hek⟩, by rw [hn']; rfl⟩))))) (by simpa using hge)
          (by simp [seqRest]) fun _ => by simpa [VolKids] using IsLv.src (lvSrc_of_lvalue e he))
        fun _ => ⟨.src (lvSrc_of_lvalue x hx), by simp [NotLv]⟩
  | fl, _, _, _, .compoundAssign _ k x y ct _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, hx⟩, hix⟩, hy⟩, -⟩, hct⟩, -⟩, -, -⟩, -⟩ := h₁
    have := scalar_access (isIntTy_scalar hix)
    have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target]
        exact ⟨this.1, this.2, .inl ⟨hk', intTy_ty (isIntTy_q hix), intTy_ty hct⟩⟩)) rfl
      (ge_lvalue hc fl x hx h₂.1 (refs_sub h₃).1) (ge_expr hc fl y hy h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .ptrCompoundAssign x y _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨hx, hpx⟩, hy⟩, -⟩, -⟩, -⟩, -⟩ := h₁
    have := scalar_access (isPtr_scalar hpx)
    exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc fl x hx h₂.1 (refs_sub h₃).1) (ge_expr hc fl y hy h₂.2 (refs_sub h₃).2)
  | fl, _, _, _, .incDec _ _ x k ct _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨⟨⟨hk, hx⟩, hix⟩, hct⟩, -, -⟩, -⟩ := h₁
    have := scalar_access (isIntTy_scalar hix)
    have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice, hc.target]
        exact ⟨this.1, this.2, .inl ⟨hk', intTy_ty (isIntTy_q hix), intTy_ty hct⟩⟩)) rfl
      (ge_lvalue hc fl x hx h₂ (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .ptrIncDec _ _ x _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨hx, hpx⟩, -⟩, -⟩ := h₁
    have := scalar_access (isPtr_scalar hpx)
    exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc fl x hx h₂ (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .call fn args fty _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hf, hft⟩, hrm⟩, -⟩, hargs⟩, -⟩ := h₁
    have hgf : GE L a fn := by
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hf
      rcases hf with hf | ⟨hf, -⟩
      · exact ge_callee hc hf (refs_sub h₃).1
      · exact ge_expr hc fl fn hf h₂.1 (refs_sub h₃).1
    refine GE.node' rfl (.inr (.inl ⟨_, _, _, _, rfl, fun x hx => hc.target ▸ (argList_noAbiAt hargs x hx).1,
      fun x hx => (argList_noAbiAt hargs x hx).2,
      hc.target ▸ (Frontend.Slice.callType_ret fty args ▸ (funType_noAbiAt hft).1),
      fun x hx => hc.target ▸ argList_vaAt hargs x hx⟩)) (fun e he => ?_)
      (by simp [seqRest])
    rcases List.mem_cons.1 he with rfl | he
    · exact hgf
    · exact ge_args hc fl args _ hargs h₂.2 (refs_sub h₃).2 e he
  | fl, _, _, _, .var _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .floatConst _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .stringLit _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .deref _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .member _ _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .bitField _ _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .builtin b ⟨[e]⟩ nm fe, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, scArgs, scList, Bool.and_true] at h₂
    have hk : kidsOf (.builtin b ⟨[e]⟩ nm fe) = some [e] := by
      cases b <;> simp_all [kidsOf, builtinKids, Typed.bitBuiltinOk, bitWidthOk]
    exact ge_one hk (.inl (bit_nodeInSlice h₁.2)) rfl
      (ge_expr hc fl e h₁.1 h₂ (by simpa [nodeRefs, exprArrRefs, exprListRefs] using h₃))
  | fl, _, _, _, .builtin b ⟨[]⟩ _ _, h₁, _, _ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    obtain ⟨hb, -⟩ := h₁
    cases b <;> try cases hb
    · exact GE.node' rfl (.inl trivial) (by simp) (by simp [seqRest])
    · exact GE.node' rfl (.inr (.inr (.inl ⟨_, _, rfl⟩))) (by simp) (by simp [seqRest])
  | fl, _, _, _, .builtin bi ⟨[x, y, z]⟩ _ _, h₁, h₂, h₃ => by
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
        have hs := scalar_access (q := pq) (by rw [hok]; rfl)
        refine GE.node' rfl (.inl ⟨k, pq, hov, hs.1, by rw [hc.target]; exact hs.2⟩) (fun e he => ?_) (by simp [seqRest])
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with he | he | he <;> rw [he]
        · exact ge_expr hc fl x hx h₂.1 (refs_sub h₃).1
        · exact ge_expr hc fl y hy h₂.2.1 (refs_sub (refs_sub h₃).2).1
        · exact ge_expr hc fl z hz h₂.2.2 (by simpa using (refs_sub (refs_sub h₃).2).2)
      · cases hok
    case memcpy =>
      simp only [Typed.node', Bool.and_eq_true, and_assoc] at h₁
      obtain ⟨hx, hy, hz, -⟩ := h₁
      simp only [scN, scArgs, scList, Bool.and_eq_true, Bool.and_true] at h₂
      simp only [nodeRefs, exprArrRefs, exprListRefs] at h₃
      refine GE.node' rfl (.inl trivial) (fun e he => ?_) (by simp [seqRest])
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with he | he | he <;> rw [he]
      · exact ge_expr hc fl x hx h₂.1 (refs_sub h₃).1
      · exact ge_expr hc fl y hy h₂.2.1 (refs_sub (refs_sub h₃).2).1
      · exact ge_expr hc fl z hz h₂.2.2 (by simpa using (refs_sub (refs_sub h₃).2).2)
    all_goals simp [Typed.node'] at h₁
  | fl, _, _, _, .builtin _ ⟨[_, _]⟩ _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .builtin _ ⟨_ :: _ :: _ :: _ :: _⟩ _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .vaArg _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .compoundLit _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .stmtExpr _ _ _, h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .conv .functionDecay e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice, ConvInSlice])) rfl
      (ge_lvalue hc fl e h₁.1.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, ty, _, _, .conv .toBool e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using Or.inl (slice_isScalar (T := L.target) h₁.1.2))) rfl
      (ge_expr hc fl e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, ty, _, _, .conv .pointerToInt e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using ⟨ptr_ty (isPtr_q h₁.1.2), intTy_ty h₁.2.1⟩)) rfl
      (ge_expr hc fl e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, ty, _, _, .conv .intToPointer e _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using ⟨intTy_ty h₁.1.2, ptr_ty h₁.2⟩)) rfl
      (ge_expr hc fl e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | fl, _, _, _, .conv .toTransparentUnion _ _ _ _, h, _, _ => by cases fl <;> simp [Typed.node', Typed.intConv] at h
  | fl, _, _, _, .complexConst .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .vlaSizeof .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .vmPtrAdd .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .vmPtrDiff .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .complexPart .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .intPtrAddAssign .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicLoad .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicStore .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicExchange .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicRMW .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicCompareExchange .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicFence .., h, _, _ => by cases fl <;> simp [Typed.node'] at h
  | fl, _, _, _, .atomicSignalFence .., h, _, _ => by cases fl <;> simp [Typed.node'] at h

-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_lvalue (hc : SCtx L a P B) : ∀ (fl : Bool) (e : Ast.Expr), IHL L a P B fl e
  | fl, .mk (.var (.local x)) _ _ _, _, h₂, _ => .localVar (hc.bound x (by simpa [scE, scN] using h₂))
  | fl, .mk (.var (.global s)) _ _ _, h₁, _, h₃ =>
    .globalVar (hc.resolve s (by simpa [Typed.lvalue, ctxOf] using h₁) (h₃ s (by simp [exprRefs, nodeRefs])))
  | fl, .mk (.deref e _) _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.lvalue, Bool.and_eq_true] at h₁
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_expr hc fl e h₁.1 (by simpa [scE, scN] using h₂) (by simpa [exprRefs, nodeRefs] using h₃))
  | fl, .mk (.member e _ _) _ _ _, h₁, h₂, h₃ => by
    simp only [Typed.lvalue, Bool.and_eq_true, decide_eq_true_eq] at h₁
    exact ge_one rfl (.inl (by simpa [NodeInSlice] using h₁.1.2)) rfl
      (ge_lvalue hc fl e h₁.1.1 (by simpa [scE, scN] using h₂) (by simpa [exprRefs, nodeRefs] using h₃))
  | fl, .mk (.intConst _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.floatConst _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.stringLit s) _ _ _, h₁, _, _ => by
    simp only [Typed.lvalue, Bool.and_eq_true, ctxOf] at h₁
    exact .stringLit (hc.str s h₁.2)
  | fl, .mk (.conv _ _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.unary _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.logNot _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.arith _ _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.cmp _ _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.ptrAdd _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.ptrDiff _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.logAnd _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.logOr _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.cond _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.comma _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.addrOf _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.bitField _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.assign _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.compoundAssign _ _ _ _ _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.ptrCompoundAssign _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.incDec _ _ _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.ptrIncDec _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.call _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.builtin _ _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.vaArg _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.compoundLit _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.stmtExpr _ _ _) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.complexConst ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.vlaSizeof ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.vmPtrAdd ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.vmPtrDiff ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.complexPart ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.intPtrAddAssign ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicLoad ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicStore ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicExchange ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicRMW ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicCompareExchange ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicFence ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.atomicSignalFence ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.sizeofType ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h
  | fl, .mk (.alignofType ..) _ _ _, h, _, _ => by cases fl <;> simp [Typed.lvalue] at h

-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_args (hc : SCtx L a P B) : ∀ (fl : Bool) (args : Array Ast.Expr) (qs : List QualType),
    Typed.argList (ctxOf P a) args.toList qs fl = true → scArgs B args = true →
      (∀ s ∈ exprArrRefs args, s ∈ usedSyms P) → ∀ e ∈ args.toList, GE L a e
  | fl, ⟨es⟩, qs, h₁, h₂, h₃ => ge_list hc fl es qs h₁ (by simpa [scArgs] using h₂) (by simpa [exprArrRefs] using h₃)

-- vol := false: generalised by c-2a-iii-2b-1
theorem ge_list (hc : SCtx L a P B) : ∀ (fl : Bool) (es : List Ast.Expr) (qs : List QualType),
    Typed.argList (ctxOf P a) es qs fl = true → scList B es = true → (∀ s ∈ exprListRefs es, s ∈ usedSyms P) →
      ∀ e ∈ es, GE L a e
  | _, [], _, _, _, _ => fun _ he => by cases he
  | fl, e :: es, q :: qs, h₁, h₂, h₃ => by
    have hh : Typed.expr (ctxOf P a) e fl = true ∧ Typed.argList (ctxOf P a) es qs fl = true := by
      cases fl <;> simp only [Typed.argList, Bool.and_eq_true] at h₁ <;> exact ⟨h₁.1.1.1, h₁.2⟩
    simp only [scList, Bool.and_eq_true] at h₂
    simp only [exprListRefs] at h₃
    have ih := ge_list hc fl es qs hh.2 h₂.2 (refs_sub h₃).2
    have he := ge_expr hc fl e hh.1 h₂.1 (refs_sub h₃).1
    intro x hx
    rcases List.mem_cons.1 hx with h | hx
    · exact h ▸ he
    · exact ih x hx
  | fl, _ :: _, [], h, _, _ => by cases fl <;> simp [Typed.argList] at h
end

end VerifiedCC.Proof.Progress
