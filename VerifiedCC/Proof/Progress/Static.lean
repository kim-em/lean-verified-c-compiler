/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr

/-!
# From the source predicates to the expression invariant

An expression with the typing facts of `Typed1`, whose locals are in
scope (`scE`) and bound, and whose globals the unit uses, is `GE`
(`ge_expr`): every node of it has a rule. An expression `Typed1` types
as a value is not a designator (`notLv_of_expr`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open CFrontend CFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

/-! ### Slice types -/

theorem slice_ty {q : QualType} {τ : Slice1.Ty} (h : Slice1.QualType.slice? q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ qs.isNone = true ∧ Slice1.CType.slice? t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice1.QualType.slice?] at h
  split at h
  · exact ⟨t, qs, w, rfl, by assumption, h⟩
  · cases h

theorem ctype_slice {t : CType} {τ : Slice1.Ty} (h : Slice1.CType.slice? t = some τ) :
    (∃ k, Slice1.intKindOk k = true ∧ t = .int k ∧ τ = .int k) ∨ ∃ q τ', t = .pointer q ∧ τ = .ptr τ' := by
  unfold Slice1.CType.slice? at h
  split at h
  · rename_i k
    split at h
    · cases h; exact .inl ⟨k, by assumption, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · rename_i q _
    cases h' : Slice1.QualType.slice? q <;> simp [h'] at h
    exact .inr ⟨q, _, rfl, h.symm⟩
  · cases h

theorem scalar_access {q : QualType} (h : (Slice1.QualType.slice? q).isSome = true) :
    q.quals.volatile = false ∧ (accessOf Target.x86_64_linux q).isSome = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, hn, ht⟩ := slice_ty hτ
  refine ⟨?_, ?_⟩
  · simp only [Quals.isNone, Bool.and_eq_true, Bool.not_eq_true'] at hn
    exact hn.1.2
  · rcases ctype_slice ht with ⟨k, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
    · cases k <;> first | rfl | simp [Slice1.intKindOk] at hk
    · obtain ⟨t', _, _⟩ := q'
      cases t' <;> rfl

/-- A slice type is a scalar type (`C.IsScalar`): an integer or a
pointer. -/
theorem slice_isScalar {q : QualType} (h : (Slice1.QualType.slice? q).isSome = true) : IsScalar q.ty := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
  rcases ctype_slice ht with ⟨k, -, rfl, -⟩ | ⟨q', τ', rfl, -⟩ <;> trivial

theorem int_ty {q : QualType} (h : Typed1.qIsInt q = true) : ∃ k, q.ty = .int k := by
  simp only [Typed1.qIsInt, beq_iff_eq] at h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨_, -, rfl, -⟩ | ⟨q', τ', rfl, h'⟩
  · exact ⟨_, rfl⟩
  · cases h'

theorem intTy_ty {q : QualType} (h : Typed1.qIsIntTy q = true) : ∃ k, q.ty = .int k := by
  unfold Typed1.qIsIntTy at h
  split at h
  · rename_i τ hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl, -⟩ | ⟨q', τ', rfl, h'⟩
    · exact ⟨_, rfl⟩
    · cases h'
  · cases h

theorem isIntTy_scalar {e : Ast.Expr} (h : Typed1.isIntTy e = true) : (Slice1.QualType.slice? e.ty).isSome = true := by
  unfold Typed1.isIntTy Typed1.qIsIntTy at h
  split at h
  · rename_i h'; simp [h']
  · cases h

theorem isIntTy_q {e : Ast.Expr} (h : Typed1.isIntTy e = true) : Typed1.qIsIntTy e.ty = true := h

theorem arithOk_isSome {k : ArithKind} {τ : Option Slice1.Ty} (h : Typed1.arithOk k τ = true) :
    (arithIntOf k).isSome = true := by
  unfold Typed1.arithOk at h
  split at h
  · rename_i ik
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2]
    unfold Typed1.kindOf; split <;> rfl
  · cases h

theorem cmpOk_int {k : CmpKind} {τ : Option Slice1.Ty} (h : Typed1.cmpOk k τ = true) : cmpIsInt k = true := by
  unfold Typed1.cmpOk at h
  split at h
  · rename_i ik
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.2]
    split <;> rfl
  · cases h

theorem ptr_ty {q : QualType} (h : Typed1.qIsPtr q = true) : ∃ q', q.ty = .pointer q' := by
  unfold Typed1.qIsPtr at h
  split at h
  · rename_i τ hτ
    obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty hτ
    rcases ctype_slice ht with ⟨_, -, rfl, h'⟩ | ⟨q', τ', rfl, -⟩
    · cases h'
    · exact ⟨_, rfl⟩
  · cases h

theorem isInt_scalar {e : Ast.Expr} (h : Typed1.isInt e = true) : (Slice1.QualType.slice? e.ty).isSome = true := by
  simp only [Typed1.isInt, Typed1.tyOf, beq_iff_eq] at h; simp [h]

theorem isPtr_scalar {e : Ast.Expr} (h : Typed1.isPtr e = true) : (Slice1.QualType.slice? e.ty).isSome = true := by
  unfold Typed1.isPtr Typed1.tyOf at h
  split at h
  · rename_i h'; simp [h']
  · cases h

theorem isPtr_q {e : Ast.Expr} (h : Typed1.isPtr e = true) : Typed1.qIsPtr e.ty = true := h

theorem isInt_q {e : Ast.Expr} (h : Typed1.isInt e = true) : Typed1.qIsInt e.ty = true := h

/-! ### Expressions -/

variable {L : Linked} {a : Act} {P : Program} {B : List String}

/-- What the induction needs of the context: the target, the names in
scope bound, and the globals the unit uses resolved. -/
structure SCtx (L : Linked) (a : Act) (P : Program) (B : List String) : Prop where
  target : L.target = Target.x86_64_linux
  bound : ∀ x ∈ B, (a.locals x).isSome
  resolve : ∀ s, (declLinkage P s).isSome → s ∈ usedSyms P → (L.resolve a.unit s).isSome

abbrev IHE (L : Linked) (a : Act) (P : Program) (B : List String) (e : Ast.Expr) : Prop :=
  Typed1.expr (ctxOf P a) e = true → scE B e = true → (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GE L a e

abbrev IHL (L : Linked) (a : Act) (P : Program) (B : List String) (e : Ast.Expr) : Prop :=
  Typed1.lvalue (ctxOf P a) e = true → scE B e = true → (∀ s ∈ exprRefs e, s ∈ usedSyms P) → GE L a e

theorem refs_sub {xs ys : List String} {P : Program} (h : ∀ s ∈ xs ++ ys, s ∈ usedSyms P) :
    (∀ s ∈ xs, s ∈ usedSyms P) ∧ ∀ s ∈ ys, s ∈ usedSyms P :=
  ⟨fun s hs => h s (List.mem_append_left _ hs), fun s hs => h s (List.mem_append_right _ hs)⟩

/-- A byte swap or bit count the typing accepts is a node of the slice. -/
theorem bit_nodeInSlice {T : Target} {b : Builtin} {args : Array Ast.Expr} {ty : QualType} {arg res}
    (h : Typed1.bitBuiltinOk b arg res = true) : NodeInSlice T (.builtin b args) ty := by
  cases b <;> simp_all [Typed1.bitBuiltinOk, NodeInSlice, bitWidthOk]

theorem ge_one {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {e : Ast.Expr}
    (hk : kidsOf n = some [e]) (hn : NodeOK L.target n ty) (hs : seqRest n = []) (he : GE L a e) :
    GE L a (.mk n ty c l) :=
  .node hk hn (by simpa using he) (by simp [hs])

theorem ge_two {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {x y : Ast.Expr}
    (hk : kidsOf n = some [x, y]) (hn : NodeOK L.target n ty) (hs : seqRest n = []) (hx : GE L a x)
    (hy : GE L a y) : GE L a (.mk n ty c l) :=
  .node hk hn (by simp [hx, hy]) (by simp [hs])

theorem ge_callee (hc : SCtx L a P B) {fn : Ast.Expr} (h : Typed1.callee (ctxOf P a) fn = true)
    (hr : ∀ s ∈ exprRefs fn, s ∈ usedSyms P) : GE L a fn := by
  unfold Typed1.callee at h
  split at h
  · rename_i f _ _ _ _ _ _
    have hf : f ∈ usedSyms P := hr f (by simp [exprRefs, nodeRefs])
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (.globalVar (hc.resolve f h hf))
  · cases h

/-- An integer conversion kind, which `Scoped1` admits on integers only. -/
theorem ge_convInt {k : ConvKind} {e : Ast.Expr} {ty : QualType} {c : ValueCat} {l : SrcPos}
    (ih : IHE L a P B e) (hk : Typed1.intConv k = true)
    (hs : ConvInSlice k e.ty.ty ty.ty = ((∃ k₁, e.ty.ty = .int k₁) ∧ ∃ k₂, ty.ty = .int k₂))
    (h₁ : Typed1.node' (ctxOf P a) ty (.conv k e) = true) (h₂ : scN B (.conv k e) = true)
    (h₃ : ∀ s ∈ nodeRefs (.conv k e), s ∈ usedSyms P) : GE L a (.mk (.conv k e) ty c l) := by
  have hn : Typed1.intConv k = true ∧ Typed1.expr (ctxOf P a) e = true ∧
      ((Typed1.isIntTy e = true ∧ Typed1.qIsIntTy ty = true) ∨
        ((Typed1.isPtr e = true ∧ Typed1.qIsPtr ty = true) ∧ Slice1.QualType.slice? ty = Typed1.tyOf e)) := by
    cases k <;> simp_all [Typed1.node', Typed1.intConv]
  simp only [scN, Bool.and_eq_true] at h₂
  have hc' : Typed1.isIntTy e = true ∧ Typed1.qIsIntTy ty = true := by
    rcases hn.2.2 with h | ⟨⟨hp, -⟩, -⟩
    · exact h
    · simp [convOk, hk, hp] at h₂
  have hsl : ConvInSlice k e.ty.ty ty.ty := hs ▸ ⟨intTy_ty (isIntTy_q hc'.1), intTy_ty hc'.2⟩
  have hn' : NodeInSlice L.target (.conv k e) ty := by
    cases k <;> simp_all [Typed1.intConv, NodeInSlice]
  exact ge_one rfl (.inl hn') rfl (ih hn.2.1 h₂.2 (by simpa [nodeRefs] using h₃))

mutual
theorem ge_expr (hc : SCtx L a P B) : ∀ e : Ast.Expr, IHE L a P B e
  | .mk n ty c l, h₁, h₂, h₃ => ge_node hc ty c l n (by simpa [Typed1.expr] using h₁) (by simpa [scE] using h₂)
      (by simpa [exprRefs] using h₃)

theorem ge_node (hc : SCtx L a P B) : ∀ (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode),
    Typed1.node' (ctxOf P a) ty n = true → scN B n = true → (∀ s ∈ nodeRefs n, s ∈ usedSyms P) →
      GE L a (.mk n ty c l)
  | _, _, _, .intConst _, _, _, _ => .intConst
  | _, _, _, .conv .lvalue e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    have := scalar_access h₁.1.2
    exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | _, _, _, .conv .arrayDecay e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_lvalue hc e h₁.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | _, _, _, .conv .toVoid e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice, ConvInSlice])) rfl
      (ge_expr hc e h₁.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | ty, _, _, .conv .nullToPointer e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using ptr_ty h₁.2)) rfl
      (ge_expr hc e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | ty, _, _, .conv .pointerToPointer e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using ⟨ptr_ty (isPtr_q h₁.1.2), ptr_ty h₁.2⟩)) rfl
      (ge_expr hc e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | ty, _, _, .conv .intPromotion e, h₁, h₂, h₃ => ge_convInt (ge_expr hc e) rfl rfl h₁ h₂ h₃
  | ty, _, _, .conv .usualArith e, h₁, h₂, h₃ => ge_convInt (ge_expr hc e) rfl rfl h₁ h₂ h₃
  | ty, _, _, .conv .defaultArgPromotion e, h₁, h₂, h₃ => ge_convInt (ge_expr hc e) rfl rfl h₁ h₂ h₃
  | ty, _, _, .conv .assign e, h₁, h₂, h₃ => ge_convInt (ge_expr hc e) rfl rfl h₁ h₂ h₃
  | ty, _, _, .conv .cast e, h₁, h₂, h₃ => ge_convInt (ge_expr hc e) rfl rfl h₁ h₂ h₃
  | _, _, _, .unary _ k e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨hk, he⟩, -⟩, -⟩ := h₁
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice]; exact arithOk_isSome hk)) rfl
      (ge_expr hc e he h₂ (by simpa [nodeRefs] using h₃))
  | _, _, _, .logNot e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_expr hc e h₁.1.1 h₂ (by simpa [nodeRefs] using h₃))
  | _, _, _, .arith _ k x y, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hk, hx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice]; exact arithOk_isSome hk)) rfl
      (ge_expr hc x hx h₂.1 (refs_sub h₃).1) (ge_expr hc y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .cmp _ k x y, h₁, h₂, h₃ => by
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have : Typed1.expr (ctxOf P a) x = true ∧ Typed1.expr (ctxOf P a) y = true ∧ (cmpIsInt k ∨ k = .pointer) := by
      cases k with
      | pointer => simp only [Typed1.node', Bool.and_eq_true] at h₁; exact ⟨h₁.1.1.1.1, h₁.1.1.1.2, .inr rfl⟩
      | signed w =>
        simp only [Typed1.node', Bool.and_eq_true] at h₁; exact ⟨h₁.1.1.1.1.2, h₁.1.1.1.2, .inl rfl⟩
      | unsigned w =>
        simp only [Typed1.node', Bool.and_eq_true] at h₁; exact ⟨h₁.1.1.1.1.2, h₁.1.1.1.2, .inl rfl⟩
      | float =>
        simp only [Typed1.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
      | double =>
        simp only [Typed1.node', Bool.and_eq_true] at h₁; exact absurd (cmpOk_int h₁.1.1.1.1.1) (by simp [cmpIsInt])
    exact ge_two rfl (.inl (by simpa [NodeInSlice] using this.2.2)) rfl
      (ge_expr hc x this.1 h₂.1 (refs_sub h₃).1) (ge_expr hc y this.2.1 h₂.2 (refs_sub h₃).2)
  | _, _, _, .ptrAdd x y _ _, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact ge_two rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_expr hc x h₁.1.1.1.1.1 h₂.1 (refs_sub h₃).1) (ge_expr hc y h₁.1.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .logAnd x y, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact .node rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc x h₁.1.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc y h₁.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .logOr x y, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact .node rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc x h₁.1.1.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc y h₁.1.1.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .comma x y, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    exact .node rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc x h₁.1.1 h₂.1 (refs_sub h₃).1)
      (by simpa [seqRest] using ge_expr hc y h₁.1.2 h₂.2 (refs_sub h₃).2)
  | _, _, _, .cond x y z, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    have r₁ := refs_sub h₃
    have r₂ := refs_sub r₁.1
    exact .node rfl (.inl (by simp [NodeInSlice])) (by simpa using ge_expr hc x h₁.1.1.1.1 h₂.1.1 r₂.1)
      (by simpa [seqRest] using ⟨ge_expr hc y h₁.1.1.2 h₂.1.2 r₂.2, ge_expr hc z h₁.1.2 h₂.2 r₁.2⟩)
  | _, _, _, .addrOf e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl (ge_lvalue hc e h₁.1 h₂ (by simpa [nodeRefs] using h₃))
  | _, _, _, .assign x y, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨hx, hsx⟩, hy⟩, -⟩, -⟩ := h₁
    have := scalar_access hsx
    exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc x hx h₂.1 (refs_sub h₃).1) (ge_expr hc y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .compoundAssign _ k x y ct _ _, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨⟨⟨hk, hx⟩, hix⟩, hy⟩, -⟩, hct⟩, -⟩, -, -⟩ := h₁
    have := scalar_access (isIntTy_scalar hix)
    have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
    exact ge_two rfl (.inl (by
        simp only [NodeInSlice, hc.target]
        exact ⟨this.1, this.2, hk', intTy_ty (isIntTy_q hix), intTy_ty hct⟩)) rfl
      (ge_lvalue hc x hx h₂.1 (refs_sub h₃).1) (ge_expr hc y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .ptrCompoundAssign x y _ _, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hx, hpx⟩, hy⟩, -⟩, -⟩, -⟩ := h₁
    have := scalar_access (isPtr_scalar hpx)
    exact ge_two rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc x hx h₂.1 (refs_sub h₃).1) (ge_expr hc y hy h₂.2 (refs_sub h₃).2)
  | _, _, _, .incDec _ _ x k ct, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨⟨⟨hk, hx⟩, hix⟩, hct⟩, -, -⟩ := h₁
    have := scalar_access (isIntTy_scalar hix)
    have hk' : (arithIntOf k).isSome = true := arithOk_isSome hk
    exact ge_one rfl (.inl (by
        simp only [NodeInSlice, hc.target]
        exact ⟨this.1, this.2, hk', intTy_ty (isIntTy_q hix), intTy_ty hct⟩)) rfl
      (ge_lvalue hc x hx h₂ (by simpa [nodeRefs] using h₃))
  | _, _, _, .ptrIncDec _ _ x _, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN] at h₂
    obtain ⟨⟨hx, hpx⟩, -⟩ := h₁
    have := scalar_access (isPtr_scalar hpx)
    exact ge_one rfl (.inl (by simp only [NodeInSlice, hc.target]; exact this)) rfl
      (ge_lvalue hc x hx h₂ (by simpa [nodeRefs] using h₃))
  | _, _, _, .call fn args fty, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    simp only [nodeRefs] at h₃
    obtain ⟨⟨⟨⟨⟨hf, -⟩, -⟩, -⟩, hargs⟩, -⟩ := h₁
    refine .node rfl (.inr (.inl ⟨_, _, _, rfl⟩)) (fun e he => ?_) (by simp [seqRest])
    rcases List.mem_cons.1 he with rfl | he
    · exact ge_callee hc hf (refs_sub h₃).1
    · exact ge_args hc args fty.params hargs h₂.2 (refs_sub h₃).2 e he
  | _, _, _, .var _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .floatConst _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .stringLit _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .ptrDiff _ _ _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .deref _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .member _ _ _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .bitField _ _ _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .builtin b ⟨[e]⟩, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, scArgs, scList, Bool.and_true] at h₂
    have hk : kidsOf (.builtin b ⟨[e]⟩) = some [e] := by
      cases b <;> simp_all [kidsOf, builtinKids, Typed1.bitBuiltinOk, bitWidthOk]
    exact ge_one hk (.inl (bit_nodeInSlice h₁.2)) rfl
      (ge_expr hc e h₁.1 h₂ (by simpa [nodeRefs, exprArrRefs, exprListRefs] using h₃))
  | _, _, _, .builtin b ⟨[]⟩, h₁, _, _ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    obtain ⟨hb, -⟩ := h₁
    cases b <;> try cases hb
    · exact .node rfl (.inl trivial) (by simp) (by simp [seqRest])
    · exact .node rfl (.inr (.inr rfl)) (by simp) (by simp [seqRest])
  | _, _, _, .builtin _ ⟨_ :: _ :: _⟩, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .vaArg _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .compoundLit _ _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .stmtExpr _ _ _, h, _, _ => by simp [Typed1.node'] at h
  | _, _, _, .conv .functionDecay _, h, _, _ => by simp [Typed1.node', Typed1.intConv] at h
  | ty, _, _, .conv .toBool e, h₁, h₂, h₃ => by
    simp only [Typed1.node', Bool.and_eq_true] at h₁
    simp only [scN, Bool.and_eq_true] at h₂
    exact ge_one rfl (.inl (by simpa [NodeInSlice, ConvInSlice] using slice_isScalar h₁.1.2)) rfl
      (ge_expr hc e h₁.1.1 h₂.2 (by simpa [nodeRefs] using h₃))
  | _, _, _, .conv .pointerToInt _, h, _, _ => by simp [Typed1.node', Typed1.intConv] at h
  | _, _, _, .conv .intToPointer _, h, _, _ => by simp [Typed1.node', Typed1.intConv] at h

theorem ge_lvalue (hc : SCtx L a P B) : ∀ e : Ast.Expr, IHL L a P B e
  | .mk (.var (.local x)) _ _ _, _, h₂, _ => .localVar (hc.bound x (by simpa [scE, scN] using h₂))
  | .mk (.var (.global s)) _ _ _, h₁, _, h₃ =>
    .globalVar (hc.resolve s (by simpa [Typed1.lvalue, ctxOf] using h₁) (h₃ s (by simp [exprRefs, nodeRefs])))
  | .mk (.deref e) _ _ _, h₁, h₂, h₃ => by
    simp only [Typed1.lvalue, Bool.and_eq_true] at h₁
    exact ge_one rfl (.inl (by simp [NodeInSlice])) rfl
      (ge_expr hc e h₁.1 (by simpa [scE, scN] using h₂) (by simpa [exprRefs, nodeRefs] using h₃))
  | .mk (.member e _ _) _ _ _, h₁, h₂, h₃ => by
    simp only [Typed1.lvalue, Bool.and_eq_true, decide_eq_true_eq] at h₁
    exact ge_one rfl (.inl (by simpa [NodeInSlice] using h₁.1.2)) rfl
      (ge_lvalue hc e h₁.1.1 (by simpa [scE, scN] using h₂) (by simpa [exprRefs, nodeRefs] using h₃))
  | .mk (.intConst _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.floatConst _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.stringLit _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.conv _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.unary _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.logNot _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.arith _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.cmp _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.ptrAdd _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.ptrDiff _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.logAnd _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.logOr _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.cond _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.comma _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.addrOf _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.bitField _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.assign _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.compoundAssign _ _ _ _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.ptrCompoundAssign _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.incDec _ _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.ptrIncDec _ _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.call _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.builtin _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.vaArg _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.compoundLit _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h
  | .mk (.stmtExpr _ _ _) _ _ _, h, _, _ => by simp [Typed1.lvalue] at h

theorem ge_args (hc : SCtx L a P B) : ∀ (args : Array Ast.Expr) (qs : List QualType),
    Typed1.argList (ctxOf P a) args.toList qs = true → scArgs B args = true →
      (∀ s ∈ exprArrRefs args, s ∈ usedSyms P) → ∀ e ∈ args.toList, GE L a e
  | ⟨es⟩, qs, h₁, h₂, h₃ => ge_list hc es qs h₁ (by simpa [scArgs] using h₂) (by simpa [exprArrRefs] using h₃)

theorem ge_list (hc : SCtx L a P B) : ∀ (es : List Ast.Expr) (qs : List QualType),
    Typed1.argList (ctxOf P a) es qs = true → scList B es = true → (∀ s ∈ exprListRefs es, s ∈ usedSyms P) →
      ∀ e ∈ es, GE L a e
  | [], _, _, _, _ => fun _ he => by cases he
  | e :: es, q :: qs, h₁, h₂, h₃ => by
    simp only [Typed1.argList, Bool.and_eq_true] at h₁
    simp only [scList, Bool.and_eq_true] at h₂
    simp only [exprListRefs] at h₃
    have ih := ge_list hc es qs h₁.2 h₂.2 (refs_sub h₃).2
    have he := ge_expr hc e h₁.1.1.1 h₂.1 (refs_sub h₃).1
    intro x hx
    rcases List.mem_cons.1 hx with h | hx
    · exact h ▸ he
    · exact ih x hx
  | _ :: _, [], h, _, _ => by simp [Typed1.argList] at h
end

/-- An expression `Typed1` types as a value is not a designator. -/
theorem notLv_of_expr {X : Typed1.Ctx} {e : Ast.Expr} (h : Typed1.expr X e = true) : NotLv (.src e) := by
  obtain ⟨n, ty, c, l⟩ := e
  cases n <;> simp_all [NotLv, Typed1.expr, Typed1.node']

end VerifiedCC.Proof.Progress
